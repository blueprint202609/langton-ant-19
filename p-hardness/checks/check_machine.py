"""Runs the machine of Eval.lean (rule table written by DumpMachine.lean) and compares it with a separate reading of
the word as a circuit.  A calculation, not a proof.   python3 checks/check_machine.py records/rules.txt"""
import sys, random
rule={}
for l in open(sys.argv[1]):
    p=l.rstrip('\n').split('|')
    if len(p)==5: rule[p[0],p[1]]=(p[2],p[3],{'Dir.left':-1,'Dir.stay':0,'Dir.right':1}[p[4]])
def value(w):
    b=lambda i: 0<=i<len(w) and w[i]==1
    m=0
    while b(m): m+=1
    k=0
    while b(m+1+k): k+=1
    g=k+1; N=m+g; v=[b(N+1+i) for i in range(m)]
    for q in range(g): v.append(not all(v[i] for i in range(m+q) if b(N+1+m+q*N+i)))
    return v[-1]
def machine(w):
    tape={i:('Sym.one' if x else 'Sym.zero') for i,x in enumerate(w)}
    q,h,t='St.startA',0,0
    while True:
        r=rule.get((q,tape.get(h,'Sym.blank')))
        if r is None: return q=='St.done true' or q=='St.done (true)',t
        q,tape[h],d=r; h+=d; t+=1
        assert t<=(len(w)+2)**8
random.seed(1); n=0; yes=0; worst=0
def test(w):
    global n,yes,worst
    a,t=machine(w); assert a==value(w),w
    n+=1; yes+=a; worst=max(worst,t/(len(w)+2)**3)
for L in range(11):
    for x in range(2**L): test([x>>i&1 for i in range(L)])
for _ in range(1500):
    m=random.randrange(5); g=random.randrange(1,7); N=m+g
    body=[int(random.random()<.45) for _ in range(random.choice([m+g*N,random.randrange(m+g*N+1)]))]
    test([1]*m+[0]+[1]*(g-1)+[0]+body)
print(len(rule),'rules;',n,'words agree;',yes,'with value true; steps at most %.2f*(length+2)^3'%worst)
