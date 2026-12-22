"""Max n-2D over the subsets of a pool with no three collinear points (CP-SAT). Counterexample <=> value >= 2.
usage: quaternions_sat.py seconds file:s ...   (s = required rotational symmetry; 1 = no restriction)"""
import sys, time, numpy as np
from ortools.sat.python import cp_model
def read_record(p):
    h=open(p); n,nd,nl=map(int,h.readline().split()); c=np.array([h.readline().split() for _ in range(n)],int); L=np.array([h.readline().split() for _ in range(nl)],int).reshape(-1,3); q=np.array([h.readline().split() for _ in range(n)],float); return n,nd,c,L,q
for a in sys.argv[2:]:
    name_str,s=a.rsplit(':',1); s=int(s); n,nd,c,L,q=read_record(f"results/quaternions/{name_str}.txt"); t=2*np.pi/s
    R=q@np.array([[np.cos(t),np.sin(t)],[-np.sin(t),np.cos(t)]]); dd=((R[:,None]-q[None])**2).sum(-1); im=dd.argmin(1)
    if dd.min(1).max()>1e-10: print(name_str,s,"does not have the symmetry"); continue
    orb=-np.ones(n,int); k=0
    for i in range(n):
        if orb[i]<0:
            j=i
            while orb[j]<0: orb[j]=k; j=im[j]
            k+=1
    w=np.bincount(orb); M=cp_model.CpModel(); x=[M.NewBoolVar(f"x{i}") for i in range(k)]; y={}
    cl=set()
    for i in range(n):
        for j in range(i): cl.add((min(orb[i],orb[j]),max(orb[i],orb[j]),c[i,j]))
    for i,j,d in cl:
        d=int(d); y.setdefault(d,M.NewBoolVar(f"y{d}")); M.AddBoolOr([y[d],x[i].Not()]+([x[j].Not()] if i!=j else []))
    T={tuple(sorted(set(orb[list(l)]))) for l in L}
    for l in T: M.AddBoolOr([x[i].Not() for i in l])
    M.Maximize(sum(int(w[i])*x[i] for i in range(k))-2*sum(y.values())); M.Add(sum(int(w[i])*x[i] for i in range(k))>=8)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=float(sys.argv[1]); S.parameters.num_workers=3; S.parameters.random_seed=1
    t0=time.time(); st=S.Solve(M); ok=st in (cp_model.OPTIMAL,cp_model.FEASIBLE)
    if ok:
        I=[i for i in range(n) if S.Value(x[orb[i]])]; D=len({c[i,j] for i in I for j in I if i<j}); rr=sorted({round(float(np.hypot(*q[i])),4) for i in I})
        inf=f"n={len(I)} D={D} radius_set={rr}"
    else: inf="no subset with n>=8"
    print(f"{name_str:10s} C_{s:<2d} orbit_count={k:3d} {S.StatusName(st):10s} max(n-2D)={S.ObjectiveValue() if ok else None} upper<={S.BestObjectiveBound():.0f} {inf} [{time.time()-t0:.1f}s] {'*** CANDIDATE ***' if ok and S.ObjectiveValue()>=2 else ''}",flush=True)
