import numpy as np, itertools, sys
def sign(a,b):
    # sign of theta_a * theta_b (bitmasks), a,b disjoint
    s=0; a2=a
    while a2:
        i=(a2&-a2).bit_length()-1
        s+=bin(b & ((1<<i)-1)).count('1')
        a2&=a2-1
    return -1 if s%2 else 1
def make(n):
    D=1<<n
    T=np.zeros((D,D,D))
    for a in range(D):
        for b in range(D):
            if a&b==0: T[a,b,a|b]=sign(a,b)
    return T
def mul(T,x,y): return np.einsum('a,b,abc->c',x,y,T)
def span(vs,tol=1e-9):
    if len(vs)==0: return np.zeros((0,0))
    M=np.array(vs); u,s,vt=np.linalg.svd(M,full_matrices=False)
    r=(s>tol*max(1,s[0])).sum(); return vt[:r]
def prodspace(T,A,B):
    vs=[mul(T,a,b) for a in A for b in B]
    return span(vs) if vs else np.zeros((0,A.shape[1]))
def deg(m): return bin(m).count('1')
for n in range(2,8):
    D=1<<n; T=make(n); r=(n+1)//2; N=r+1
    lin=[1<<0] if n%2==0 else [1<<0,1<<1]
    basis=[]
    for m in range(D):
        if m in lin or deg(m)>=2:
            v=np.zeros(D); v[m]=1; basis.append(v)
    S=np.array(basis)
    # P_j
    P=[None,S]
    for j in range(2,N+2):
        P.append(prodspace(T,S,P[-1]) if P[-1].shape[0] else np.zeros((0,D)))
    dims=[p.shape[0] for p in P[1:]]
    # x0
    if n%2==0:
        x0=np.zeros(D)
        for j in range(r): x0[(1<<2*j)|(1<<2*j+1)]=1
    else:
        x0=np.zeros(D); x0[1]=1
        for j in range(r-1): x0[(1<<(2*j+1))|(1<<(2*j+2))]=1
    ok=True; pw=x0.copy()
    for k in range(1,N):
        # S^{(k+1)} = sum_{j>=k+1} P_j
        Sk=span([v for j in range(k+1,N+1) for v in P[j]]) if any(P[j].shape[0] for j in range(k+1,N+1)) else np.zeros((0,D))
        if Sk.shape[0]:
            res=pw-Sk.T@(Sk@pw)
        else: res=pw
        if np.linalg.norm(res)<1e-8: ok=False
        pw=mul(T,pw,x0)
    print(f"n={n} dimS={S.shape[0]} formula={2**n-n+(n%2)} paperbound={2**n-1-n//2} dims P_j={dims} P_N==0:{P[N].shape[0]==0} x0^k notin S^(k+1):{ok}")
