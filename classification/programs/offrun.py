from bad import *
import known
with Pool(3) as p: R=p.map(offs,[(s,0) for s in range(1000,1900)],chunksize=2)
print(sorted(Counter((r[1],r[2]) for r in R).items())); print('law violations',[known.law(r[3]) for r in R if r[2]=='S' and known.law(r[3])])
