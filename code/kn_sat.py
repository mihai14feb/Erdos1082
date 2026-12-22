"""Searches for counterexamples to the kn conjecture: no three collinear, the largest k distances occur at most k*n times in total.
On a finite pool: max (edges with distance >= threshold) - k*n, where there are at most k distances >= threshold. >0 = violation."""
import sys, time, itertools, numpy as np
from ortools.sat.python import cp_model
def pool(name_str):
    if name_str.startswith("hex"):
        R=float(name_str[3:]); P=[(a+b/2,b*3**.5/2) for a in range(-9,10) for b in range(-9,10)]; P=[p for p in P if p[0]**2+p[1]**2<=R+1e-9]
    elif name_str.startswith("z"):   # z<m>_<radius2>: sums of at most 3 roots of unity of order m
        m,R=name_str[1:].split("_"); m=int(m); w=np.exp(2j*np.pi*np.arange(m)/m); S={0j}
        for _ in range(3): S|={complex(round((a+b).real,9),round((a+b).imag,9)) for a in S for b in w}
        U=[]; 
        for a in sorted(S,key=lambda z:(abs(z),z.real,z.imag)):
            if abs(a)**2<=float(R)+1e-9 and all(abs(a-b)>1e-6 for b in U): U.append(a)
        P=[(a.real,a.imag) for a in U]
    else:
        h=open(f"results/quaternions/{name_str}.txt"); n,nd,nl=map(int,h.readline().split()); L=h.read().split("\n"); P=[tuple(map(float,l.split())) for l in L[n+nl:n+nl+n]]
    return np.array(P)
T=float(sys.argv[1])
for a in sys.argv[2:]:
    name_str,k=a.split(":"); k=int(k); q=pool(name_str); n=len(q); d=((q[:,None]-q[None])**2).sum(-1); v=np.sort(d[np.triu_indices(n,1)]); val=[v[0]]
    for t in v:
        if t-val[-1]>1e-7: val.append(t)
    val=np.array(val); c=np.abs(d[:,:,None]-val).argmin(-1); K=len(val)
    M=cp_model.CpModel(); x=[M.NewBoolVar("") for _ in range(n)]; z=[M.NewBoolVar("") for _ in range(K)]; y=[M.NewBoolVar("") for _ in range(K)]
    for i in range(K-1): M.AddImplication(z[i],z[i+1])
    W=[]
    for i,j in itertools.combinations(range(n),2):
        e=c[i,j]; w=M.NewBoolVar(""); W.append(w); M.AddImplication(w,x[i]); M.AddImplication(w,x[j]); M.AddImplication(w,z[e]); M.AddBoolOr([y[e],x[i].Not(),x[j].Not(),z[e].Not()])
    M.Add(sum(y)<=k)
    nl=0
    for i,j,l in itertools.combinations(range(n),3):
        if abs((q[j]-q[i])[0]*(q[l]-q[i])[1]-(q[j]-q[i])[1]*(q[l]-q[i])[0])<1e-8: M.AddBoolOr([x[i].Not(),x[j].Not(),x[l].Not()]); nl+=1
    M.Add(sum(x)>=2*k+2); M.Maximize(sum(W)-k*sum(x))
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=T; S.parameters.num_workers=3; t0=time.time(); st=S.Solve(M)
    ok=st in (cp_model.OPTIMAL,cp_model.FEASIBLE); N=sum(S.Value(t) for t in x) if ok else 0
    print(f"{name_str:9s} point_list={n:3d} dist={K:3d} k={k} {S.StatusName(st):10s} max(edges-k*n)={int(S.ObjectiveValue()) if ok else None} upper<={S.BestObjectiveBound():.0f} n={N} [{time.time()-t0:.1f}s] {'*** VIOLATION ***' if ok and S.ObjectiveValue()>0 else ''}",flush=True)
