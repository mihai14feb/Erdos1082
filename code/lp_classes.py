"""Counting LP for lattices with two reductions (Eisenstein: mod sqrt(-3) -> 3 classes, mod 2 -> 4 classes; 12 common classes).
Model (asymptotic, everything divided by n):
  - classes c=(a,alpha), masses b_c; the type of a pair of classes = (a different?, alpha different?); the type is determined by the distance;
  - a point p sees the targets of a given type grouped by distance; a group = set of points at the same distance from p;
  - witness: the pair {q,r} from a group of p has p on its perpendicular bisector; each pair has at most 2 witnesses;
  - k_tau = number of distances of type tau; D >= sum k_tau.
Variables: x[c,S] = average number of groups with composition S (multiset of target classes) per point of class c.
usage: lp_classes.py test | lp_classes.py sweep rec_coef seq_no seed"""
import sys, itertools, math, random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

CL=[(a,al) for a in range(3) for al in range(4)]
def kind_tag(c,e): return (int(c[0]!=e[0]),int(c[1]!=e[1]))
PAIR_TYPES=[(0,0),(1,0),(0,1),(1,1)]

def lp(b, J=4, rec_coef=0.0, details=False):
    act=[c for c in CL if b.get(c,0)>1e-12]; nv=0; var=[]   # (pin, type, composition)
    for c in act:
        for t in PAIR_TYPES:
            T=[e for e in act if kind_tag(c,e)==t]
            for j in range(1,J+1):
                for S in itertools.combinations_with_replacement(range(len(T)),j):
                    var.append((c,t,tuple(T[i] for i in S)))
    nx=len(var); nk=len(PAIR_TYPES); N=nx+nk
    # equalities: covering
    er,ec,ev,eb=[],[],[],[]; row={}
    for c in act:
        for e in act: row[(c,e)]=len(row); eb.append(b[e])
    for i,(c,t,S) in enumerate(var):
        for e in set(S): er.append(row[(c,e)]); ec.append(i); ev.append(S.count(e))
    Aeq=coo_matrix((ev,(er,ec)),shape=(len(row),N)); 
    ir,ic,iv,ib=[],[],[],[]; r=0
    # number of groups per type <= k_type
    cnt={}
    for c in act:
        for ti,t in enumerate(PAIR_TYPES): cnt[(c,t)]=r; ir.append(r); ic.append(nx+ti); iv.append(-1.0); ib.append(0.0); r+=1
    for i,(c,t,S) in enumerate(var): ir.append(cnt[(c,t)]); ic.append(i); iv.append(1.0)
    # witness budget on pairs of classes
    pair_budget={}
    for i1,e1 in enumerate(act):
        for e2 in act[i1:]:
            pair_budget[(e1,e2)]=r; ib.append(b[e1]*b[e2]*(1.0 if e1==e2 else 2.0)); r+=1
    for i,(c,t,S) in enumerate(var):
        cs={e:S.count(e) for e in set(S)}; ks=sorted(cs)
        for u1,e1 in enumerate(ks):
            if cs[e1]>=2: ir.append(pair_budget[(e1,e1)]); ic.append(i); iv.append(b[c]*cs[e1]*(cs[e1]-1)/2)
            for e2 in ks[u1+1:]:
                key=(e1,e2) if (e1,e2) in pair_budget else (e2,e1); ir.append(pair_budget[key]); ic.append(i); iv.append(b[c]*cs[e1]*cs[e2])
    # recursion: k_00 >= rec_coef * mass of the largest class
    ir.append(r); ic.append(nx); iv.append(-1.0); ib.append(-rec_coef*max(b[c] for c in act)); r+=1
    Aub=coo_matrix((iv,(ir,ic)),shape=(r,N)); cost=np.zeros(N); cost[nx:]=1
    res=linprog(cost,A_ub=Aub,b_ub=ib,A_eq=Aeq,b_eq=eb,bounds=(0,None),method="highs")
    if res.status!=0: return None
    if details: return res.fun,dict(zip(PAIR_TYPES,res.x[nx:]))
    return res.fun

def unif(S): return {c:1.0/len(S) for c in S}

if sys.argv[1]=="test":
    case_tally=[("a single class (Szemeredi, expected 1/3)",[(0,0)]),
            ("2 classes, different alpha (bipartition, expected 1/2)",[(0,0),(0,1)]),
            ("3 classes mod sqrt(-3) (expected 5/12=0.4167)",[(0,0),(1,0),(2,0)]),
            ("4 classes mod 2 (expected 1/3)",[(0,0),(0,1),(0,2),(0,3)]),
            ("3 classes mod 2",[(0,0),(0,1),(0,2)]),
            ("3x3 = 9 classes",[(a,al) for a in range(3) for al in range(3)]),
            ("3x4 = 12 equal classes",CL)]
    for name_str,S in case_tally:
        for J in (3,4,5):
            v,k=lp(unif(S),J=J,details=True); print(f"{name_str:52s} J={J}: D/n >= {v:.4f}   k={ {t:round(x,4) for t,x in k.items()} }",flush=True)
elif sys.argv[1]=="sweep":
    rec_coef=float(sys.argv[2]); seq_no=int(sys.argv[3]); rng=random.Random(int(sys.argv[4])); best=(9,None)
    for it in range(seq_no):
        m3=rng.choice([2,3,3]); m2=rng.choice([2,3,3,4,4])
        S=[(a,al) for a in range(m3) for al in range(m2) if rng.random()<0.85] 
        if len({c[0] for c in S})<2 or len({c[1] for c in S})<2: continue
        conc=rng.choice([0.3,1,3]); w=[rng.gammavariate(conc,1) for _ in S]; s=sum(w); b={c:x/s for c,x in zip(S,w)}
        v=lp(b,J=4,rec_coef=rec_coef)
        if v is not None and v<best[0]: best=(v,b); print(f"  [{it}] new minimum: {v:.4f} with {len(S)} classes, maximum mass {max(b.values()):.3f}",flush=True)
    v,b=best; print(f"rec_coef={rec_coef}: smallest D/n found = {v:.4f}"); print("   masses:",{c:round(x,3) for c,x in sorted(b.items())})

def find_min(rec_coef, seq_no, seed, min_classes):
    """searches for the mass distribution with the smallest LP value; min_classes = minimum number of occupied classes in each reduction"""
    rng=random.Random(seed); best=(9,None); 
    def ok(b): return len({c[0] for c in b})>=min_classes and len({c[1] for c in b})>=min_classes
    def norm(b):
        b={c:x for c,x in b.items() if x>1e-4}; s=sum(b.values()); return {c:x/s for c,x in b.items()}
    def try_point(b,label):
        nonlocal best
        b=norm(b)
        if not ok(b): return None
        v=lp(b,J=4,rec_coef=rec_coef)
        if v is not None and v<best[0]-1e-9: best=(v,b)
        return v
    for it in range(seq_no):
        mod=rng.randrange(4)
        if mod==0:
            conc=rng.choice([0.1,0.3,1,3,10]); b={c:rng.gammavariate(conc,1) for c in CL if rng.random()<0.9}
        elif mod==1:
            eps=rng.choice([0.01,0.03,0.1,0.2,0.3,0.5]); S=[c for c in CL if rng.random()<0.8]
            if not S: continue
            big=rng.choice(S); b={c:eps*rng.random() for c in S}; s=sum(b.values()) or 1; b={c:eps*x/s for c,x in b.items()}; b[big]=1-eps
        elif mod==2:
            p=[rng.gammavariate(rng.choice([0.3,1,5]),1) for _ in range(3)]; q=[rng.gammavariate(rng.choice([0.3,1,5]),1) for _ in range(4)]
            b={(a,al):p[a]*q[al] for a,al in CL}
        else:
            A=rng.sample(range(3),rng.choice([2,3])); B=rng.sample(range(4),rng.choice([2,3,4])); b={(a,al):1.0 for a in A for al in B}
        if not b or sum(b.values())<=0: continue
        try_point(b,mod)
    # local descent
    for it in range(seq_no//2):
        v,b=best; b2={c:x*math.exp(rng.gauss(0,0.25)) for c,x in b.items()}
        if rng.random()<0.15:
            c=rng.choice(CL); b2[c]=b2.get(c,0)+rng.choice([0.002,0.01,0.05])
        try_point(b2,"loc_list")
    v,b=best; val,k=lp(b,J=4,rec_coef=rec_coef,details=True)
    print(f"rec_coef={rec_coef:.4f} min_class_count={min_classes}: smallest D/n found = {v:.4f}  (k: {', '.join(f'{t}:{x:.3f}' for t,x in k.items())})")
    print("   masses:",{c:round(x,3) for c,x in sorted(b.items())},flush=True)

if sys.argv[1]=="find_min": find_min(float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]))
