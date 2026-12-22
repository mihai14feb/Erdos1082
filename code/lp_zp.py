"""Counting LP for the Z/p structure: classes = residues mod p, the distance determines +-(difference of the classes).
The witnesses of a pair from the classes e, e' (distinct) lie only in the class (e+e')/2; groups of any size up to G.
(p = 3: the triangular lattice modulo sqrt(-3).)  Everything divided by n.
usage: lp_zp.py equal_mode G p1 p2 ... | lp_zp.py grid3 G step_size gamma | lp_zp.py random_mode p G gamma seq_no seed"""
import sys, itertools, math, random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def lp(p, b, G, gamma=0.0, details=False):
    act=[c for c in range(p) if b[c]>1e-12]; H=(p-1)//2
    var=[]   # (pin, type h, e1, i, e2, j)
    for c in act:
        for s in range(1,G+1): var.append((c,0,c,s,c,0))
        for h in range(1,H+1):
            e1,e2=(c+h)%p,(c-h)%p; m1=G if b[e1]>1e-12 else 0; m2=G if b[e2]>1e-12 else 0
            for i in range(m1+1):
                for j in range(m2+1):
                    if i+j>0: var.append((c,h,e1,i,e2,j))
    nx=len(var); N=nx+H+1
    er,ec,ev,eb=[],[],[],[]; row={}
    for c in act:
        for e in act: row[(c,e)]=len(row); eb.append(b[e])
    ir,ic,iv,ib=[],[],[],[]; r=0; cnt={}; pair_budget={}
    for c in act:
        for h in range(H+1): cnt[(c,h)]=r; ir.append(r); ic.append(nx+h); iv.append(-1.0); ib.append(0.0); r+=1
    for u,e1 in enumerate(act):
        for e2 in act[u:]: pair_budget[(e1,e2)]=r; ib.append(b[e1]*b[e2]*(1.0 if e1==e2 else 2.0)); r+=1
    for x,(c,h,e1,i,e2,j) in enumerate(var):
        if i: er.append(row[(c,e1)]); ec.append(x); ev.append(i)
        if j: er.append(row[(c,e2)]); ec.append(x); ev.append(j)
        ir.append(cnt[(c,h)]); ic.append(x); iv.append(1.0)
        if i>=2: ir.append(pair_budget[(e1,e1)]); ic.append(x); iv.append(b[c]*i*(i-1)/2)
        if j>=2: ir.append(pair_budget[(e2,e2)]); ic.append(x); iv.append(b[c]*j*(j-1)/2)
        if i and j: ir.append(pair_budget[(min(e1,e2),max(e1,e2))]); ic.append(x); iv.append(b[c]*i*j)
    ir.append(r); ic.append(nx); iv.append(-1.0); ib.append(-gamma*max(b)); r+=1
    cost=np.zeros(N); cost[nx:]=1
    res=linprog(cost,A_ub=coo_matrix((iv,(ir,ic)),shape=(r,N)),b_ub=ib,A_eq=coo_matrix((ev,(er,ec)),shape=(len(row),N)),b_eq=eb,bounds=(0,None),method="highs")
    if res.status!=0: return None
    return (res.fun,list(res.x[nx:])) if details else res.fun

if sys.argv[1]=="equal_mode":
    G=int(sys.argv[2])
    for p in map(int,sys.argv[3:]):
        v,k=lp(p,[1.0/p]*p,G,details=True); print(f"p={p:2d} equal classes, G={G}: D/n >= {v:.4f}   k per type = {[round(x,4) for x in k]}",flush=True)
elif sys.argv[1]=="grid3":
    G=int(sys.argv[2]); step_size=float(sys.argv[3]); gamma=float(sys.argv[4]); best=(9,None); m=round(1/step_size); seq_no=0
    for ia in range(m+1):
        for ib_ in range(ia+1):
            ic_=m-ia-ib_
            if ic_<0 or ic_>ib_: continue
            b=[ia/m,ib_/m,ic_/m]
            if b[1]<=0: continue
            v=lp(3,b,G,gamma); seq_no+=1
            if v is not None and v<best[0]-1e-9: best=(v,b)
    print(f"p=3, G={G}, step_size={step_size}, gamma={gamma:.4f}: {seq_no} distributions; minimum = {best[0]:.4f} at masses {best[1]}",flush=True)
elif sys.argv[1]=="random_mode":
    p=int(sys.argv[2]); G=int(sys.argv[3]); gamma=float(sys.argv[4]); seq_no=int(sys.argv[5]); rng=random.Random(int(sys.argv[6])); best=(9,None)
    for it in range(seq_no):
        conc=rng.choice([0.2,0.5,1,3,10]); w=[rng.gammavariate(conc,1) if rng.random()<0.9 else 0.0 for _ in range(p)]
        if sum(x>0 for x in w)<2: continue
        s=sum(w); b=[x/s for x in w]; v=lp(p,b,G,gamma)
        if v is not None and v<best[0]-1e-9: best=(v,b)
    for it in range(seq_no//2):
        v0,b0=best; w=[x*math.exp(rng.gauss(0,0.2)) for x in b0]; s=sum(w); b=[x/s for x in w]; v=lp(p,b,G,gamma)
        if v is not None and v<best[0]-1e-9: best=(v,b)
    print(f"p={p}, G={G}, gamma={gamma:.4f}: minimum found = {best[0]:.4f} at masses {[round(x,3) for x in best[1]]}",flush=True)
