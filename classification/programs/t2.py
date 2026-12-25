from ant import *
from collections import Counter,defaultdict
from multiprocessing import Pool
B=json.load(open('boards.json'))
def f(b):
    for T in (150000,600000,2500000):
        t,fin=run([tuple(c) for c in b['cells']],T,tuple(b['start']))
        if highway(t): return b['name'],'H',None
        a=check(t)
        if a: 
            a['gain']=sum(1 if c=='R' else -1 for e in a['cl'] for c in e['word'])*2//a.get('laps',1); a.pop('r_',None)
            return b['name'],'S',a
    return b['name'],'U',None
if __name__=='__main__':
    with Pool(4) as p: R=p.map(f,B,chunksize=4)
    import pickle; pickle.dump(R,open('res.pkl','wb'))
    print(Counter(r[1] for r in R)); print([r[0] for r in R if r[1]!='S'])
    print('laps',Counter(r[2]['laps'] for r in R if r[2])); print('bad',[r[0] for r in R if r[2] and 'bad' in r[2]])
    viol=[]
    for n,_,a in R:
        if not a: continue
        l=a['laps']; c=[e for e in a['cl'] if e['turn']]
        ok=len(c)==4*l and all(e['turn']==1 for e in c) and all(e['shift'][0]==2*l for e in a['cl']) and all(e['speed']==1 for e in c)
        if not ok: viol.append(n)
    print('violations of 4-cluster law',viol)
    print('gain',sorted(Counter(r[2]['gain'] for r in R if r[2]).items()))
    print('joint cluster speeds',Counter(e['speed'] for r in R if r[2] for e in r[2]['cl'] if not e['turn']))
    print('right-turn atoms per lap',Counter(r[2]['atoms'].count(-1)/r[2]['laps'] for r in R if r[2]))
