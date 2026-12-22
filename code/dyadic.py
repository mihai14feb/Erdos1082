"""2-adic structure of configurations. Exact arithmetic (integers).
Part 1: known sets -> n, D, sum of distances over the points, witnesses, bipartitions respecting the distances.
Part 2: search for the minimum of (sum v_p)/n^2 in coordinate fields Q(sqrt m) and in lattices x^2+d*y^2.
usage: dyadic.py known_sets | dyadic.py field_mode m R n iter seed | dyadic.py lattice_mode d R n iter seed"""
import sys, math, random, itertools
from collections import Counter

def analyze(K, name_str):
    n=len(K); dist=sorted({K[i][j] for i in range(n) for j in range(i)},key=repr); D=len(dist); idx={d:t for t,d in enumerate(dist)}
    vp=[len({K[p][q] for q in range(n) if q!=p}) for p in range(n)]
    witness_counts={(q,r):sum(K[p][q]==K[p][r] for p in range(n) if p!=q and p!=r) for q in range(n) for r in range(q)}
    N=Counter(witness_counts.values())
    par=list(range(n))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for (q,r),m in witness_counts.items():
        if m: par[f(q)]=f(r)
    comp=len({f(x) for x in range(n)})
    return dict(name_str=name_str,n=n,D=D,total_sum=sum(vp),ratio=sum(vp)/n**2,N0=N[0],N1=N[1],N2=N[2],witness_components=comp,bip=bipartitions(K),block_types=block_types(K))

def bipartitions(K):
    """dimension of the space of non-constant solutions of the system x_i+x_j=y_d over F_2"""
    n=len(K); dist={}; rows=[]
    for i in range(n):
        for j in range(i):
            t=dist.setdefault(K[i][j],len(dist)); rows.append((1<<i)|(1<<j)|(1<<(n+t)))
    piv={}; 
    for r in rows:
        while r:
            h=r.bit_length()-1
            if h in piv: r^=piv[h]
            else: piv[h]=r; break
    return n+len(dist)-len(piv)-1

def block_types(K):
    """the minimal (non-trivial) equivalence relations in which no distance occurs both inside a block and between blocks"""
    n=len(K); results_list=set()
    for d0 in {K[i][j] for i in range(n) for j in range(i)}:
        S={d0}
        while True:
            par=list(range(n))
            def f(x):
                while par[x]!=x: par[x]=par[par[x]]; x=par[x]
                return x
            for i in range(n):
                for j in range(i):
                    if K[i][j] in S: par[f(i)]=f(j)
            S2={K[i][j] for i in range(n) for j in range(i) if f(i)==f(j)}
            if S2==S: break
            S=S2
        results_list.add(tuple(sorted(Counter(f(x) for x in range(n)).values(),reverse=True)))
    return sorted(r for r in results_list if len(r)>1)

# ---------- arithmetic in Z[sqrt m] ----------
def mk(m):
    add=lambda x,y:(x[0]+y[0],x[1]+y[1]); sub=lambda x,y:(x[0]-y[0],x[1]-y[1]); mul=lambda x,y:(x[0]*y[0]+m*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    d2=lambda p,q:add(mul(sub(p[0],q[0]),sub(p[0],q[0])),mul(sub(p[1],q[1]),sub(p[1],q[1])))
    cr=lambda a,b,c:sub(mul(sub(b[0],a[0]),sub(c[1],a[1])),mul(sub(b[1],a[1]),sub(c[0],a[0])))
    return d2,cr

def dist_matrix(P,d2): return [[d2(p,q) for q in P] for p in P]

def known_sets():
    d2,cr=mk(3); out=[]
    H=[((2,1),(1,0)),((-1,0),(2,1)),((-2,-1),(-1,0)),((1,0),(-2,-1)),((1,0),(0,1)),((0,-1),(1,0)),((-1,0),(0,-1)),((0,1),(-1,0))]
    out.append(analyze(dist_matrix(H,d2),"Harborth 8"))
    S3=math.sqrt(3); R=range(-6,7); T={}
    for a,b,c,d in itertools.product(R,repeat=4): T.setdefault((round(((2*a+c)+b*S3)/2,6)+0.0,round(((b+2*d)+c*S3)/2,6)+0.0),((2*a+c,b),(b+2*d,c)))
    for f in ("rec12","rec24"):
        P=[tuple(map(float,l.split()[2:])) for l in open(f"results/isosceles/{f}.txt") if l.startswith("P ")]
        Q=[T[(round(x,6)+0.0,round(y,6)+0.0)] for x,y in P]; assert len(set(Q))==len(Q)
        out.append(analyze(dist_matrix(Q,d2),f))
    def polygon(N,has_centre=False,scos=0):
        V=list(range(N-scos))+(["O"] if has_centre else [])
        k=lambda a,b:("R" if "O" in (a,b) else min((a-b)%N,(b-a)%N))
        return [[k(a,b) for b in V] for a in V]
    for N,c,s,name_str in ((11,False,0,"polygon 11"),(11,True,0,"polygon 11 + centre"),(13,False,1,"polygon 13 minus one vertex"),(12,False,0,"polygon 12"),(15,False,0,"polygon 15"),(16,False,0,"polygon 16")):
        out.append(analyze(polygon(N,c,s),name_str))
    for r in out: print("{name_str:26s} n={n:2d} D={D:2d} total_sum={total_sum:4d} total_sum/n^2={ratio:.3f} pairs with 0/1/2 witnesses={N0}/{N1}/{N2} witness_component_count={witness_components} bipartition_dim={bip} block_types={block_types}".format(**r))

def search(mod,par,R,n,iters,seed):
    rng=random.Random(seed)
    if mod=="field_mode":
        d2,cr=mk(par); vals=[(a,b) for a in range(-R,R+1) for b in range(-R,R+1)]; pool=[(x,y) for x in vals for y in vals]
        col=lambda a,b,c:cr(a,b,c)==(0,0)
    else:
        d2=lambda p,q:(p[0]-q[0])**2+par*(p[1]-q[1])**2; pool=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1)]
        col=lambda a,b,c:(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])==0
    def ok(S,p): return p not in S and not any(col(a,b,p) for a,b in itertools.combinations(S,2))
    def score_val(S): return sum(len({d2(p,q) for q in S if q!=p}) for p in S)
    best=None
    for rest in range(6):
        S=[]
        while len(S)<n:
            p=rng.choice(pool)
            if ok(S,p): S.append(p)
        s=score_val(S); T=1.5
        for it in range(iters):
            i=rng.randrange(n); p=rng.choice(pool); S2=S[:i]+S[i+1:]
            if not ok(S2,p): continue
            S2.append(p); s2=score_val(S2)
            if s2<=s or rng.random()<math.exp((s-s2)/T): S,s=S2,s2
            T=max(0.05,T*0.999)
            if best is None or s<best[0]: best=(s,list(S))
    s,S=best; K=dist_matrix(S,d2); D=len({K[i][j] for i in range(n) for j in range(i)})
    # hereditary: each part of a bipartition must split again
    def hereditary(idx):
        if len(idx)<2: return True
        Ks=[[K[i][j] for j in idx] for i in idx]
        return bipartitions(Ks)>=1
    sub_ok=all(hereditary(list(c)) for r in range(2,n+1) for c in itertools.islice(itertools.combinations(range(n),r),400))
    print(f"{mod} {par:3d} R={R} n={n:2d}: min sum v_p={s:4d}  n^2/2={n*n/2:6.1f}  ratio={s/n**2:.3f}  D={D} (n/2={n/2})  bipartition={bipartitions(K)>=1} subsets_with_bipartition={sub_ok}",flush=True)

if __name__=="__main__":
    if sys.argv[1]=="known_sets": known_sets()
    else: search(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]))
