import sys
def rd(fn):
    L=open(fn).read().split(); a,z,K=map(int,L[:3]); p=3; T=[]
    for i in range(K):
        n=int(L[p]); p+=1; T.append([tuple(map(int,L[p+4*j:p+4*j+4])) for j in range(n)]); p+=4*n
    return a,z,K,T
def merge(T):
    K=len(T); cur={frozenset(range(len(T[0]))):0}; N=[]; 
    for i in range(K):
        nx={}; rows=[None]*len(cur)
        for s,j in cur.items():
            r=[]
            for c in range(4):
                q=frozenset(T[i][d][c] for d in s if T[i][d][c]>=0); r.append(-1 if not q else nx.setdefault(q,len(nx)))
            rows[j]=r
        N.append(rows); cur=nx
    nl=len(cur); ok=[0]*nl   # all final nodes accept -> one class
    cls=ok
    for i in range(K-1,-1,-1):
        sig={}; nc=[]
        for r in N[i]:
            t=tuple(-1 if x<0 else cls[x] for x in r); nc.append(sig.setdefault(t,len(sig)))
        R=[None]*len(sig)
        for t,c in sig.items(): R[c]=t
        N[i]=R; cls=nc
    return N
def count(N):
    c=[1]*(1+max(max(r) for r in N[-1]))
    for R in reversed(N): c=[sum(c[x] for x in r if x>=0) for r in R]
    return c
if __name__=='__main__':
    a,z,K,T=rd(sys.argv[1]); N=merge(T); print('roots',len(T[0]),'->',len(N[0]),'width',max(map(len,T)),'->',max(map(len,N)),'trails',count(N))
    with open(sys.argv[2],'w') as f:
        f.write(f'{a} {z} {K}\n')
        for R in N: f.write(f'{len(R)}\n'+''.join(' '.join(map(str,r))+'\n' for r in R))
