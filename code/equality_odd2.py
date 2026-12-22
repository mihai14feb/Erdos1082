"""DIRECTLY searches for an odd equality configuration contradicting the three perfect points hypothesis:
2D+1 points of a pool Z[zeta_m], at most D distances, no three collinear, and at least n-2 points
that have 3 chosen points at the same distance (hence at most two perfect points).
The symmetries of the pool (rotations by 2pi/m and the reflection) are broken with leader-type inequalities.
INFEASIBLE = there is no such configuration in the pool. Numeric screen (distances rounded to 1e-7).
usage: equality_odd2.py m coef norm_in_t sec workers D1 D2 ..."""
import sys, math, itertools, time
import numpy as np
from ortools.sat.python import cp_model
def phi(m): return sum(math.gcd(i,m)==1 for i in range(1,m+1))
m=int(sys.argv[1]); co=int(sys.argv[2]); R=float(sys.argv[3]); sec=float(sys.argv[4]); wk=int(sys.argv[5]); g=phi(m)
z=[]
for a in itertools.product(range(-co,co+1),repeat=g):
    w=sum(a[i]*complex(math.cos(2*math.pi*i/m),math.sin(2*math.pi*i/m)) for i in range(g))
    if abs(w)**2<=R+1e-9: z.append(w)
z=np.array(sorted(set(complex(round(w.real,9),round(w.imag,9)) for w in z),key=lambda w:(w.real,w.imag))); M=len(z)
d2=np.round(np.abs(z[:,None]-z[None,:])**2,7); cls={}
for i in range(M):
    for j in range(i): cls.setdefault(d2[i,j],len(cls))
line_set=set()
for i in range(M):
    for j in range(i):
        cr=((z[j]-z[i]).conjugate()*(z-z[i])).imag; on=np.nonzero(np.abs(cr)<1e-8)[0]
        if len(on)>=3: line_set.add(tuple(on))
# the symmetries of the pool
def perm(f):
    w=f(z); dd=np.abs(w[:,None]-z[None,:]); im=dd.argmin(1)
    return im if dd.min(1).max()<1e-7 and len(set(im))==M else None
sim=[]
for k in range(m):
    for refl in (0,1):
        if k==0 and refl==0: continue
        rot=complex(math.cos(2*math.pi*k/m),math.sin(2*math.pi*k/m))
        p=perm((lambda w,rot=rot,refl=refl: rot*(w.conjugate() if refl else w)))
        if p is not None: sim.append(p)
print(f"m={m} point_pool={M} points, {len(cls)} distances, {len(line_set)} lines, {len(sim)} symmetries broken",flush=True)
for D in map(int,sys.argv[6:]):
    n=2*D+1; mod=cp_model.CpModel(); x=[mod.NewBoolVar(f"x{i}") for i in range(M)]; y=[mod.NewBoolVar(f"y{k}") for k in range(len(cls))]
    for i in range(M):
        for j in range(i): mod.AddBoolOr([x[i].Not(),x[j].Not(),y[cls[d2[i,j]]]])
    for L in line_set: mod.Add(sum(x[i] for i in L)<=2)
    mod.Add(sum(x)==n); mod.Add(sum(y)<=D)
    npf=[]
    for i in range(M):
        gr={}
        for j in range(M):
            if j!=i: gr.setdefault(cls[d2[i,j]],[]).append(j)
        rs=[]
        for k_,js in gr.items():
            if len(js)>=3:
                r=mod.NewBoolVar(f"r{i}_{k_}"); mod.Add(sum(x[j] for j in js)>=3*r); mod.AddImplication(r,y[k_]); rs.append(r)
        b=mod.NewBoolVar(f"np{i}"); mod.AddImplication(b,x[i])
        if rs: mod.AddBoolOr(rs+[b.Not()])
        else: mod.Add(b==0)
        npf.append(b)
    mod.Add(sum(npf)>=n-2)
    for p in sim:   # the orbit representative maximizes the weighted sum
        mod.Add(sum((i-int(np.nonzero(p==i)[0][0]))*x[i] for i in range(M))>=0)
    sv=cp_model.CpSolver(); sv.parameters.max_time_in_seconds=sec; sv.parameters.num_workers=wk
    t0=time.time(); st=sv.Solve(mod); name_str=sv.StatusName(st); msg=f"  D={D} n={n}: {name_str} [{time.time()-t0:.0f}s]"
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        S=[i for i in range(M) if sv.Value(x[i])]
        perf=sum(max(np.unique(d2[p][[q for q in S if q!=p]],return_counts=True)[1])<=2 for p in S)
        msg+=f"  FOUND, point_list perfect_pts={perf}: "+" ".join(f"({z[i].real:.7f},{z[i].imag:.7f})" for i in S)
    print(msg,flush=True)
