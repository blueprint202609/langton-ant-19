from bad import *
import subprocess
def dump(n,cells,start,meta):
    json.dump(dict(ant=list(start[:2]),heading=start[2],black=sorted(map(list,cells))),open('../examples/%s.json'%n,'w')); print(n,'black',len(cells),meta,flush=True)
def best(kind,want,rng,cond=lambda s:True):
    with Pool(4) as p: R=[(r,s) for s,r in zip(rng,p.map(jobw,[(s,kind) for s in rng],chunksize=4)) if r[2]==want and cond(r[0])]
    return min(R,key=lambda q:len(q[0][4]))[0]
dump('a-blank',[],(0,0,0),'')
r=best('side','H',range(1000,1300),lambda s:len(s)<=7); dump('c-order',r[4],(0,0,1),(' '.join(r[0]),'planned laps',r[1]))
r=best('notch','H',range(1000,1300),lambda s:len(s)<=9); dump('d-joint-at-inward-corner',r[4],(0,0,1),(' '.join(r[0]),'planned laps',r[1]))
r=best('RR','H',range(1000,1300)); dump('e-two-inward',r[4],(0,0,1),(' '.join(r[0]),'planned laps',r[1]))
r=best('RR','S',range(1000,1400)); dump('s-two-inward-rebuilt',r[4],(0,0,1),(' '.join(r[0]),'planned laps',r[1],[[len(z) if isinstance(z,str) else -z for z in e['items']] for e in r[3]['cl']]))
r=best('notch','S',range(1000,1400)); dump('s-notch-rebuilt',r[4],(0,0,1),(' '.join(r[0]),'planned laps',r[1],[[len(z) if isinstance(z,str) else -z for z in e['items']] for e in r[3]['cl']]))
with Pool(4) as p: R=[r for r in p.map(offs,[(s,0) for s in range(300)],chunksize=4) if r[2]=='H' and r[1]!=(1,-1)]
r=min(R,key=lambda r:len(r[4])); dump('b-offset',r[4],r[5],(' '.join(r[0]),'offset error',r[1]))
