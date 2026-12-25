import re
rows=[l.split() for f in('s0.out','s1.out') for l in open(f)]
ok=[r for r in rows if 'OUT' not in r]; print(len(rows),len(ok),[r[0] for r in rows if 'OUT' in r])
def col(k): return sorted((float(next(x for x in r if x.startswith(k+'=')).split('=')[1]),r[0]) for r in ok)
for k in('V','fill','Vfill','maxvisit','lag','min4','slack'):
    c=col(k); print(k,c[0],c[len(c)//2],c[-1])
