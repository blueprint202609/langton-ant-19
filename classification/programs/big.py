import rings as RG
def stack(w,s,laps=22,wall=40,first=12): return RG.stack(w,s,laps,wall,first)
def repeats(a,b): return [(p,q) for p in RG.shifts(a,b) for q in RG.shifts(b,a) if stack((a,b),(p[0],q[0]))]
