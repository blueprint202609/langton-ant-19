#!/usr/bin/env python3
"""Compile every module in this folder and replay it with leanchecker (Linux, Python 3.8 or later).

    python3 build.py [MEMORY_GB] [PROCESSES] [MODULE ...]

`lean` and `leanchecker` of Lean 4.33.0 must be on the PATH.  A module is started only while the expected memory use of
the running ones stays below MEMORY_GB (default 12.5), with at most PROCESSES at a time (default 3).  With MODULE names,
only these modules and what they import are done.  Output goes to build/ and logs/, the summary to build/results.csv.
"""
import csv, glob, hashlib, os, re, resource, subprocess, sys, time

ROOT = os.path.dirname(os.path.abspath(__file__))
os.chdir(ROOT)
if len(sys.argv) > 1 and sys.argv[1] == '--one':          # child: run one command and report its cost
    log, cmd = sys.argv[2], sys.argv[3:]
    resource.setrlimit(resource.RLIMIT_STACK, (resource.getrlimit(resource.RLIMIT_STACK)[1],) * 2)
    t = time.time()
    with open(log, 'wb') as f:
        rc = subprocess.call(cmd, stdout=f, stderr=f, env=dict(os.environ, LEAN_PATH='build'))
    u = resource.getrusage(resource.RUSAGE_CHILDREN)
    with open(log + '.cost', 'w') as f:
        f.write(f'{rc} {time.time() - t:.1f} {u.ru_maxrss // 1024}')
    sys.exit(rc)

cap = float(sys.argv[1]) if len(sys.argv) > 1 else 12.5
procs = int(sys.argv[2]) if len(sys.argv) > 2 else 3
if 'version 4.33.0' not in subprocess.run(['lean', '--version'], capture_output=True, text=True).stdout:
    sys.exit('Lean 4.33.0 is needed')
src = {f[:-5].replace('/', '.'): f for f in glob.glob('**/*.lean', recursive=True) if not f.startswith('build')}
dep = {m: [x for x in re.findall(r'^import (\S+)', open(f, encoding='utf-8').read(), re.M) if x in src] for m, f in src.items()}
bad = [f for f in src.values() if re.search(r'\b(sorry|native_decide|skipKernelTC)\b|^\s*axiom\b', open(f, encoding='utf-8').read(), re.M)]
if bad:
    sys.exit('sorry, native_decide or axiom in ' + ', '.join(bad))
want, stack = set(), sys.argv[3:] or list(src)
while stack:
    m = stack.pop()
    if m not in want:
        want.add(m)
        stack += dep[m]
peak = {}                                                  # expected memory (GB), from an earlier run
if os.path.exists('results.csv'):
    for r in csv.DictReader(open('results.csv')):
        peak[r['module'], 'lean'] = int(r['lean_MiB']) / 1024
        peak[r['module'], 'leanchecker'] = int(r['leanchecker_MiB']) / 1024
jobs = {(m, k) for m in want for k in ('lean', 'leanchecker')}
cost, running, failed, start = {}, {}, [], time.time()
while (jobs and not failed) or running:
    for j in [j for j, p in running.items() if p.poll() is not None]:
        del running[j]
        cost[j] = open(f'logs/{j[0]}.{j[1]}.log.cost').read().split()
        print(f'{len(cost)}/{2 * len(want)}', j[1], j[0], 'exit', *cost[j][:2], 's', cost[j][2], 'MiB', flush=True)
        if cost[j][0] != '0':
            failed.append(j)
    used = sum(peak.get(j, 2) + .3 for j in running)
    for j in sorted(jobs, key=lambda j: (-peak.get(j, 2), j)):
        m, kind = j
        need = [(d, 'lean') for d in dep[m]] + ([(m, 'lean')] if kind == 'leanchecker' else [])
        if failed or len(running) >= procs or any(n not in cost for n in need) or (running and used + peak.get(j, 2) + .3 > cap):
            continue
        out = 'build/' + src[m][:-5] + '.olean'
        os.makedirs(os.path.dirname(out), exist_ok=True)
        os.makedirs('logs', exist_ok=True)
        cmd = ['lean', '--trust=0', '-j1', '-o', out, src[m]] if kind == 'lean' else ['leanchecker', m]
        running[j] = subprocess.Popen([sys.executable, __file__ if os.path.isabs(__file__) else os.path.join(ROOT, os.path.basename(__file__)),
                                       '--one', f'logs/{m}.{kind}.log', *cmd])
        jobs.remove(j)
        used += peak.get(j, 2) + .3
    time.sleep(.05)
if failed:
    sys.exit('FAILED: ' + ', '.join(f'{k} {m} (see logs/{m}.{k}.log)' for m, k in failed))
with open('build/results.csv', 'w', newline='') as f:
    w = csv.writer(f, lineterminator='\n')
    w.writerow(['module', 'sha256', 'lean_seconds', 'lean_MiB', 'leanchecker_seconds', 'leanchecker_MiB'])
    for m in sorted(want):
        a, b = cost[m, 'lean'], cost[m, 'leanchecker']
        w.writerow([m, hashlib.sha256(open(src[m], 'rb').read()).hexdigest(), a[1], a[2], b[1], b[2]])
for m in ('All', 'NoMiddle'):                              # the axioms of every main theorem
    if m in want:
        print(open(f'logs/{m}.lean.log', encoding='utf-8').read(), end='')
print(f'all {len(want)} modules passed lean --trust=0 and leanchecker, {time.time() - start:.0f} s')
