import pickle,classify as K
from ant import disp,norm,V
T=pickle.load(open('table.pkl','rb')); W={w:n for n,t in T.items() for w in t['w']}
def name(w):
    if w in W: return W[w]
    p=K.parse(w)
    return "".join(z[0] for z in p if z[0]!='V') if p else None
def law(x):
    "general law on a found spiral x: returns list of violations"
    l=x['laps'];bad=[]
    c=[e for e in x['cl'] if e['turn']]
    if len(c)!=4*l or any(e['turn']!=1 for e in c): bad.append('corners')
    if any(e['shift'][0]!=2*l for e in x['cl']): bad.append('out')
    if any(e['speed']!=1 for e in c): bad.append('corner speed')
    if any(abs(e['speed'])>1 for e in x['cl']): bad.append('joint speed')
    # closing sum of displacements mod 4 over every lap
    X=Y=r=0
    from ant import rot
    for e in x['cl']: a,b=rot(e['dx'],e['dy'],r); X+=a;Y+=b;r+=e['turn']
    if ((X-2*l)%4,(Y-2*l)%4)!=(0,0): bad.append('sum')
    # order along each growing side
    sp=[(e['speed'],e['turn']) for e in x['cl']]; 
    for i,(v,t) in enumerate(sp):
        pv,pt=sp[i-1]; pv=-1 if pt else pv
        if v<pv: bad.append('order')
    return bad
def unknown(x): 
    return {w for _,_,w in x['r']['runs'] if name(w) is None}
