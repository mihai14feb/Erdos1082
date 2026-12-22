"""Exact (integer) tests for the bounds of the three-class structure in the triangular lattice Z[omega].
Point (x,y) = x + y*omega, norm N = x^2 - x*y + y^2. The classes: modulo the largest common power of sqrt(-3), plus one.
Checks on every set: separation of the distances, (A) n k >= e2 - n W/2, (B) 2k >= n-1-3W, theorem B: 4 n D >= n(n-1) + 2 e2,
T7: a k >= a t - t(t-1), and the final bound 8 D >= 3 (n-1).   usage: three_classes_test.py R iter seed n1 n2 ..."""
import sys, random, itertools, math
from collections import Counter
def v3(m):
    k=0
    while m%3==0: m//=3; k+=1
    return k
N=lambda p,q:(p[0]-q[0])**2-(p[0]-q[0])*(p[1]-q[1])+(p[1]-q[1])**2
col=lambda a,b,c:(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])==0
def verify_case(S):
    n=len(S); pr=list(itertools.combinations(range(n),2)); val={e:v3(N(S[e[0]],S[e[1]])) for e in pr}; m=min(val.values())
    par=list(range(n))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for (i,j),v in val.items():
        if v>m: par[f(i)]=f(j)
    cls=Counter(f(i) for i in range(n)); sizes=sorted(cls.values(),reverse=True)
    assert 2<=len(sizes)<=3, sizes
    assert all((f(i)==f(j))==(v>m) for (i,j),v in val.items()), "the classes are not cliques"
    Win={N(S[i],S[j]) for i,j in pr if f(i)==f(j)}; Cr={N(S[i],S[j]) for i,j in pr if f(i)!=f(j)}
    assert not (Win&Cr), "a distance both within a class and between classes"
    W,k=len(Win),len(Cr); D=W+k; e2=(n*n-sum(s*s for s in sizes))//2; a=sizes[0]; t=n-a
    r=dict(A=2*n*k-(2*e2-n*W), B=2*k-(n-1-3*W), TB=4*n*D-(n*(n-1)+2*e2), T7=a*k-(a*t-t*(t-1)), FIN=8*D-3*(n-1))
    # T7 with the largest class as viewpoints: direct check of the hypothesis (the points of A see only crossing distances)
    return r,sizes,D
R=int(sys.argv[1]); iters=int(sys.argv[2]); rng=random.Random(int(sys.argv[3])); pool=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1)]
glob={}
for n in map(int,sys.argv[4:]):
    best={}
    for rest in range(4):
        S=[]
        while len(S)<n:
            p=rng.choice(pool)
            if p not in S and not any(col(u,w,p) for u,w in itertools.combinations(S,2)): S.append(p)
        r,sz,D=verify_case(S); cur=r["FIN"]; T=3.0
        for it in range(iters):
            i=rng.randrange(n); p=rng.choice(pool); S2=S[:i]+S[i+1:]
            if p in S2 or any(col(u,w,p) for u,w in itertools.combinations(S2,2)): continue
            S2.append(p); r2,sz2,D2=verify_case(S2)
            for key,x in r2.items():
                assert x>=0, (key,x,S2)
                if key not in best or x<best[key][0]: best[key]=(x,sz2,D2)
            if r2["FIN"]<=cur or rng.random()<math.exp((cur-r2["FIN"])/T): S,cur=S2,r2["FIN"]
            T=max(0.3,T*0.998)
    print(f"n={n:2d}: minimum slacks (all must be >= 0): "+", ".join(f"{k_}={v[0]}" for k_,v in sorted(best.items()))+f" | smallest 8D-3(n-1): classes {best['FIN'][1]}, D={best['FIN'][2]}",flush=True)
