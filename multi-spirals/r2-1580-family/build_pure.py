#!/usr/bin/env python3
"""Build exactly the transitive project sources of the pure final theorem."""
import concurrent.futures as cf, os, re, subprocess, sys, time
from pathlib import Path
os.chdir(Path(__file__).resolve().parent/'lean')
os.environ['LEAN_PATH']='.'
jobs=int(os.getenv('LEAN_JOBS','8'))
lean=os.getenv('LEAN','lean')
target=sys.argv[1] if len(sys.argv)>1 else 'FullKernelFamily'
modules={}
def collect(m):
 if m in modules or not Path(m+'.lean').is_file():return
 s=Path(m+'.lean').read_text()
 I=[p for l in re.findall(r'^import\s+([^\n]+)',s,re.M) for p in l.split() if Path(p+'.lean').is_file()]
 modules[m]=I
 for p in I:collect(p)
collect(target)
# Build from trusted source only; no unsafe declarations or native_decide.
for m in modules:
 s=Path(m+'.lean').read_text()
 assert not re.search(r'\b(?:native_decide|sorry|admit)\b|^axiom\s',s,re.M),m
print('MODULES',len(modules),'JOBS',jobs,flush=True)
def build(m):
 t=time.monotonic()
 with open(m+'.log','w') as log:
  p=subprocess.run([lean,'--trust=0','-o',m+'.olean',m+'.lean'],stdout=log,stderr=subprocess.STDOUT)
 Path(m+'.status').write_text(str(p.returncode)+'\n')
 return m,p.returncode,time.monotonic()-t
done=set();active={};start=time.monotonic()
with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
 while len(done)<len(modules):
  ready=[m for m,I in modules.items() if m not in done and m not in active and all(x in done for x in I)]
  # prioritize short dependencies, the large replay/data work will run in parallel.
  for m in ready[:jobs-len(active)]:active[m]=ex.submit(build,m)
  if not active:raise RuntimeError('dependency cycle')
  finished,_=cf.wait(active.values(),return_when=cf.FIRST_COMPLETED)
  for f in finished:
   m,rc,t=f.result();del active[m]
   print('BUILT',m,'rc',rc,'seconds',round(t,2),'done',len(done)+1,'/',len(modules),flush=True)
   if rc:
    print(Path(m+'.log').read_text()[-6000:],flush=True);sys.exit(1)
   done.add(m)
print('TOTAL',round(time.monotonic()-start,2),'seconds',flush=True)
print(Path(target+'.log').read_text(),flush=True)
