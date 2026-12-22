"""Reduced LP for three classes (a>=b>=c, fractions): variables W, k, U_X (pairs inside X used by the points of X),
w[Z,X] (pairs inside X used by the points of class Z), v_Z (crossing pairs used by Z). Group inequalities (tangents), all checkable by hand:
  own, j:            1 >= c_j (j s - C(s,2)),             c_j = 2/(j(j+1))
  exterior total j:  1 >= c_j (j (i1+i2) - C(i1+i2,2))
  exterior (j1,j2):  1 >= c_j1 (j1 i1 - C(i1,2))/2 + c_j2 (j2 i2 - C(i2,2))/2
Budgets: U_X + sum w[Z,X] <= x^2 ; v_Z <= 2 x y. Recursion: W >= gamma * a. Alternative: T4 = b + gamma (a-b).
usage: gamma_reduced.py m [gamma...]"""
import sys, itertools
import numpy as np
from scipy.optimize import linprog
JO=range(1,7); JT=range(1,7); JP=[(p,q) for p in range(1,5) for q in range(1,5)]
cj=lambda j:2.0/(j*(j+1))
def val(m3,g):
    a,b,c=m3; X=[a,b,c]; act=[i for i in range(3) if X[i]>1e-12]
    # variables: W,k, U0..2, w[z][x] (6), v0..2
    idx={"W":0,"k":1}; n=2
    for i in range(3): idx[("U",i)]=n; n+=1
    for z in range(3):
        for x in range(3):
            if x!=z: idx[("w",z,x)]=n; n+=1
    for z in range(3): idx[("v",z)]=n; n+=1
    A=[];B=[]
    def add(co,rhs):
        r=np.zeros(n)
        for kx,vx in co.items(): r[idx[kx]]+=vx
        A.append(r);B.append(rhs)
    for x in act:
        for j in JO:   # x*W >= c_j (j x^2 - U_x)   ->  -x W - c_j U_x <= -c_j j x^2
            add({"W":-X[x],("U",x):-cj(j)},-cj(j)*j*X[x]**2)
        co={("U",x):1.0}
        for z in act:
            if z!=x: co[("w",z,x)]=1.0
        add(co,X[x]**2)
    for z in act:
        o=[x for x in range(3) if x!=z]; t=X[o[0]]+X[o[1]]
        for j in JT:   # z k >= c_j (j z t - w1 - w2 - v)
            add({"k":-X[z],("w",z,o[0]):-cj(j),("w",z,o[1]):-cj(j),("v",z):-cj(j)},-cj(j)*j*X[z]*t)
        for j1,j2 in JP:
            add({"k":-X[z],("w",z,o[0]):-cj(j1)/2,("w",z,o[1]):-cj(j2)/2},-(cj(j1)*j1*X[z]*X[o[0]]+cj(j2)*j2*X[z]*X[o[1]])/2)
        add({("v",z):1.0},2*X[o[0]]*X[o[1]])
    add({"W":-1.0},-g*a)
    cost=np.zeros(n); cost[0]=cost[1]=1
    res=linprog(cost,A_ub=np.array(A),b_ub=B,bounds=(0,None),method="highs")
    return max(res.fun, b+g*(a-b))
def find_min(g,m):
    w=(9,None)
    for ia in range(m+1):
        for ib in range(min(ia,m-ia)+1):
            ic=m-ia-ib
            if ic>ib or ic<0 or ib==0: continue
            v=val((ia/m,ib/m,ic/m),g)-g
            if v<w[0]: w=(v,(ia/m,ib/m,ic/m))
    return w
m=int(sys.argv[1])
for g in map(float,sys.argv[2:]):
    w=find_min(g,m); print(f"gamma={g:.4f}, grid 1/{m}: minimum slack {w[0]:+.5f} at (a,b,c)=({w[1][0]:.3f},{w[1][1]:.3f},{w[1][2]:.3f})",flush=True)
