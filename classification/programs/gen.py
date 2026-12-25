"""general rings: any cyclic list of pieces (left corners, inward corners, joints)"""
import random,pickle
import rings as RG, classify as K
from ant import *
R=pickle.load(open('res.pkl','rb')); G={}
for n,_,a in R:
    if a:
        for c,g,w in a['r']['runs']: G.setdefault(len(w),set()).add(w)
# the inward corners I27 and I57 were found by Aether-254 (github.com/Aether-254/langtonsant); those boards are not copied here
for w in ('LLLLRRRRLRLLLLRLRRRRLLLLRLR','LRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR'): G.setdefault(len(w),set()).add(w)
one=lambda n: next(iter(G[n]))
P=dict(K.PIECES)
P.update({'C0':(one(303),)*2,'C1':(one(333),)*2,'C2':(one(363),)*2,'I49':(one(49),)*2,'I27':(one(27),)*2,'I57':(one(57),)*2,
 'E1':(one(399),one(471)),'E2':(one(547),one(619))})
def table():
    T={}
    for n,(a,b) in P.items():
        r=RG.repeats(a,b) or __import__("big").repeats(a,b)
        if len(r)!=1: print('piece',n,'repeats',r)
        if r: 
            s=r[0]; vi=(s[0][0][1]+s[1][0][1])/4; vo=(s[0][1][1]+s[1][1][1])/4
            T[n]=dict(w=(a,b),sh=s,turn=norm(disp(a)[2]),vin=vi,vout=vo,d=tuple(z%4 for z in disp(a)[:2]),gain=sum(w.count('R')-w.count('L') for w in (a,b)))
    return T
if __name__=='__main__':
    T=table(); pickle.dump(T,open('table.pkl','wb'))
    for n,t in T.items(): print(n,[len(w) for w in t['w']],'turn',t['turn'],'d',t['d'],'vin',t['vin'],'vout',t['vout'],'gain/2laps',t['gain'])
