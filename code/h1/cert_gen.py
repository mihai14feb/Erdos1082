"""Independent Bernstein certificate for §5.5 (Astra's note). Generates the box tree.
The moments: direct solution of the system of means (not recurrence (3)). Variables (m, s', t), s' = s-6m+3m^2.
Output: cert_leaves.txt, one line 'interval_m path polynomial' each ; path = string of letters m0/m1/s0/s1/t0/t1."""
import sympy as sp, sys, time, math
from math import comb
from fractions import Fraction as Fr
import numpy as np
m,h,n,s,t,sp_=sp.symbols('m h n s t sp')
v=h/n
M={0:sp.Integer(1),1:m}
X=sp.Symbol('X')
for k in range(3,8):
    lhs=sum(comb(k,j)**2*((1+v)**(k-j)-(1-v)**(k-j))*(M[j] if j<k-1 else X) for j in range(k))
    rhs=((1+2*m+h)**k-(1+2*m-h)**k)/n
    sol=sp.expand(sp.solve(sp.Eq(lhs,rhs),X)[0])
    M[k-1]=sp.expand(sol.subs(n,1/sp.sqrt(t)).subs(h,sp.sqrt(s)))
w=M[2]
conds={'with_tail':(1+2*m)**2-s,'projection4':4*m-3*w,
       'projection6':(1-m/2)*(6*w-5*M[3])-16*(m/2-3*w/8)**2}
for k in range(5): conds['hankel2_%d'%k]=M[k]*M[k+2]-M[k+1]**2
for k in range(3): conds['hankel3_%d'%k]=sp.Matrix(3,3,lambda i,j:M[i+j+k]).det()
def topoly(e):
    e=sp.expand(sp.sympify(e).subs(s,sp_+6*m-3*m**2))
    P=sp.Poly(e,m,sp_,t)
    den=math.lcm(*[int(sp.fraction(c)[1]) for c in P.coeffs()])
    P=sp.Poly(sp.expand(e*den),m,sp_,t)
    d=P.degree_list()
    A=np.zeros(tuple(x+1 for x in d),dtype=object); A[...]=0
    for mon,c in P.terms(): A[mon]=int(c)
    return A
def bern_unit(A):
    """Bernstein coefficients on [0,1]^3 (positively scaled), A = integer monomial coefficients"""
    B=A.copy()
    for ax in range(3):
        d=B.shape[ax]-1


        Lc=math.lcm(*[comb(d,i) for i in range(d+1)])
        Bm=np.moveaxis(B,ax,0)
        new=np.empty_like(Bm)
        for i in range(d+1):
            acc=0
            for a in range(i+1):
                acc=acc+comb(i,a)*(int(Lc)//comb(d,a))*Bm[a]
            new[i]=acc
        B=np.moveaxis(new,0,ax)
    return B
def affine(A,box):
    """substitute x_k = lo_k + (hi_k-lo_k) u_k, multiply by the denominators -> integer coefficients in u"""
    B=A.copy()
    for ax,(lo,hi) in enumerate(box):
        d=B.shape[ax]-1
        den=math.lcm(Fr(lo).denominator,Fr(hi).denominator)
        Lo=int(Fr(lo)*den); W=int((Fr(hi)-Fr(lo))*den)
        Bm=np.moveaxis(B,ax,0)
        new=np.empty_like(Bm); new[...]=0
        for k in range(d+1):
            # (Lo + W u)^k * den^(d-k)
            for j in range(k+1):
                new[j]=new[j]+Bm[k]*(comb(k,j)*Lo**(k-j)*W**j*int(den)**(d-k))
        B=np.moveaxis(new,0,ax)
    return B
def casteljau(B,ax):
    Bm=np.moveaxis(B,ax,0); d=Bm.shape[0]-1
    if d==0: return B,B
    rows=[Bm[i] for i in range(d+1)]
    left=[None]*(d+1); right=[None]*(d+1)
    cur=rows
    for j in range(d+1):
        left[j]=cur[0]*(1<<(d-j)); right[d-j]=cur[-1]*(1<<(d-j))
        cur=[cur[i]+cur[i+1] for i in range(len(cur)-1)]
    return np.moveaxis(np.array(left,dtype=object),0,ax),np.moveaxis(np.array(right,dtype=object),0,ax)
leaves=[]
def rec(items,path,depth):
    act=[]
    for name,B in items:
        mx=max(B.flat); mn=min(B.flat)
        if mx<0:
            leaves.append((path,name)); return
        if mn<0: act.append((name,B))
    if not act or depth>60: raise RuntimeError('uncertified box '+path)
    # axis: for the polynomial with minimal relative max, the axis with maximal variation
    best=min(act,key=lambda it:Fr(int(max(it[1].flat)),int(max(abs(x) for x in it[1].flat))))
    B=best[1]; var=[]
    for ax in range(3):
        if B.shape[ax]<2: var.append(-1); continue
        D=np.diff(np.moveaxis(B,ax,0),axis=0)
        var.append(max(abs(x) for x in D.flat))
    ax=int(np.argmax(var))
    L=[];R=[]
    for name,B in act:
        a,b=casteljau(B,ax); L.append((name,a)); R.append((name,b))
    let='mst'[ax]
    rec(L,path+let+'0',depth+1); rec(R,path+let+'1',depth+1)
if __name__=='__main__':
    t0=time.time()
    out=open('cert_leaves.txt','w')
    base={k:topoly(e) for k,e in conds.items()}
    print('degrees',{k:A.shape for k,A in base.items()},flush=True)
    for lo,hi,bound,var in [(Fr(3,10),Fr(2,3),3-2*m,True),(Fr(2,3),Fr(4,3),4*m-1,False)]:
        box=[(lo,hi),(Fr(0),Fr(5)),(Fr(0),Fr(1,86**2))]
        tab_list=dict(base); tab_list['diameter_bound']=topoly((43*bound)**2-41**2*s)
        if var: tab_list['variance_bound']=topoly(2*(s*(1-t)-6*m+3*m*m)-9*(sp.Rational(19,20)-m)**2)
        items=[(k,bern_unit(affine(A,box))) for k,A in tab_list.items()]
        leaves.clear(); rec(items,'',0)
        for p,nm in leaves: out.write('%s/%s %s %s\n'%(lo,hi,p if p else '-',nm))
        print('interval',lo,hi,'leaves',len(leaves),'time %.0fs'%(time.time()-t0),flush=True)
    out.close()
