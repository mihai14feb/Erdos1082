"""Odd equality configurations: 2D+1 points, at most D distances, no three collinear, in a pool from Z[zeta_m].
For each solution: is it on a circle? how many perfect points (each distance seen exactly twice)?
Numeric screen (distances rounded to 1e-7); an unusual solution must be confirmed exactly, separately.
usage: equality_odd.py m coef norm_in_t sec D1 D2 ..."""
import sys, math, itertools, time
import numpy as np
from ortools.sat.python import cp_model
def phi(m): return sum(math.gcd(i,m)==1 for i in range(1,m+1))
m=int(sys.argv[1]); co=int(sys.argv[2]); R=float(sys.argv[3]); sec=float(sys.argv[4]); g=phi(m)
z=[]
for a in itertools.product(range(-co,co+1),repeat=g):
    w=sum(a[i]*complex(math.cos(2*math.pi*i/m),math.sin(2*math.pi*i/m)) for i in range(g))
    if abs(w)**2<=R+1e-9: z.append(w)
z=np.array(sorted(set(complex(round(w.real,9),round(w.imag,9)) for w in z),key=lambda w:(w.real,w.imag))); M=len(z)
d2=np.round(np.abs(z[:,None]-z[None,:])**2,7); cls={}; 
for i in range(M):
    for j in range(i): cls.setdefault(d2[i,j],len(cls))
line_set=set()
for i in range(M):
    for j in range(i):
        cr=((z[j]-z[i]).conjugate()*(z-z[i])).imag; on=np.nonzero(np.abs(cr)<1e-8)[0]
        if len(on)>=3: line_set.add(tuple(on))
print(f"m={m} point_pool={M} points, {len(cls)} distances, {len(line_set)} lines with at least 3 points",flush=True)
class CB(cp_model.CpSolverSolutionCallback):
    def __init__(s,x,D): super().__init__(); s.x=x; s.D=D; s.sol=[]; s.t0=time.time()
    def on_solution_callback(s):
        S=[i for i in range(M) if s.Value(s.x[i])]; s.sol.append(S)
        s.StopSearch()
for D in map(int,sys.argv[5:]):
    n=2*D+1; mod=cp_model.CpModel(); x=[mod.NewBoolVar(f"x{i}") for i in range(M)]; y=[mod.NewBoolVar(f"y{k}") for k in range(len(cls))]
    for i in range(M):
        for j in range(i): mod.AddBoolOr([x[i].Not(),x[j].Not(),y[cls[d2[i,j]]]])
    for L in line_set: mod.Add(sum(x[i] for i in L)<=2)
    mod.Add(sum(x)==n); mod.Add(sum(y)<=D)
    sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=sec; sv.parameters.num_workers=2
    cb=CB(x,D); st=sv.Solve(mod,cb); name_str=sv.StatusName(st); on_circle_count=0; others=[]
    for S in cb.sol:
        P=z[S]; A=np.c_[2*P.real,2*P.imag,np.ones(n)]; b=np.abs(P)**2; c,res,rk,_=np.linalg.lstsq(A,b,rcond=None)
        conc=np.abs(A@c-b).max()<1e-6
        perf=sum(max(np.unique(d2[p][[q for q in S if q!=p]],return_counts=True)[1])<=2 for p in S)
        if conc: on_circle_count+=1
        else: others.append((perf,S))
    msg=f"  D={D} n={n}: {name_str}, {len(cb.sol)} solutions found, {on_circle_count} on a circle, {len(others)} others"
    if others:
        perf,S=min(others); msg+=f"; smallest number of perfect points = {perf}; example: "+" ".join(f"({z[i].real:.6f},{z[i].imag:.6f})" for i in S)
    print(msg,flush=True)
