# modular test: det_m(mu,kappa) = C_m * kappa^e_m, independent of mu ?
import sys, random
from flint import nmod_mat, nmod
from math import comb
p=(1<<61)-1
fact=[1]*400
for i in range(1,400): fact[i]=fact[i-1]*i%p
inv=lambda x:pow(x,p-2,p)
def table(N,mu,ka):
    # phi[a][b], a>=1, a+b<=N
    tau=(1+mu)%p; g=(mu+ka)%p
    phi=[[0]*(N+1) for _ in range(N+1)]
    for a in range(1,N+1):
        for b in range(0,N-a+1):
            j=a+b
            r=0
            for i in range(b//2+1):
                r+=fact[j]*inv(fact[i]*fact[a+i]%p*fact[b-2*i]%p)%p*pow(tau,b-2*i,p)%p*pow(g,i,p)
            for i in range(b):
                r-=comb(j,b-i)*comb(j,i)%p*phi[a][i]
            phi[a][b]=r%p*inv(comb(j,b))%p
    return phi
def run(m,mu,ka):
    phi=table(2*m+1,mu,ka)
    B=[(l,d-l) for d in range(m+1) for l in range(d+1)]
    M=nmod_mat(len(B),len(B),[phi[1+x[0]+y[0]][x[1]+y[1]] for x in B for y in B],p)
    return int(M.det()),M.rank(),len(B)
for m in range(1,13):
    mu0,ka0=random.randrange(p),random.randrange(1,p)
    d0,r0,L=run(m,mu0,ka0)
    d1,r1,_=run(m,random.randrange(p),ka0)
    # exponent: det(mu,2k)/det(mu,k)=2^e
    d2,r2,_=run(m,mu0,2*ka0%p)
    e=None
    if d0:
        q=d2*inv(d0)%p
        x=1
        for k in range(0,61):   # 2 has order 61 mod p
            if x==q: e=k;break
            x=x*2%p
        d3,_,_=run(m,mu0,3*ka0%p); q3=d3*inv(d0)%p
        e3=next((k for k in range(0,3000) if pow(3,k,p)==q3),None)
    else: e3=None
    print(m,'dim',L,'rank_val',r0,'det!=0',d0!=0,'indep of mu',d0==d1,'exp mod 61:',e,'exp:',e3,flush=True)
