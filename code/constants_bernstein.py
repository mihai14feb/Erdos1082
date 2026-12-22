"""Search for simple rational constants (theta,eta,phi,psi) for which the final inequality of the Lean version has all
Bernstein coefficients positive on the simplex h,U>=0, h+U<=S. Exact computation in Fraction."""
from fractions import Fraction as F
import itertools, sys, time
from math import factorial as f
def mul(a,b):
    r={}
    for (i,j),x in a.items():
        for (k,l),y in b.items(): r[i+k,j+l]=r.get((i+k,j+l),0)+x*y
    return r
def add(*t):
    r={}
    for c,a in t:
        for k,x in a.items(): r[k]=r.get(k,0)+c*x
    return r
one={(0,0):F(1)};h={(1,0):F(1)};U={(0,1):F(1)}
def P(eps,th,eta,phi,psi):
    S=3*eps;c=(1+eps)/3;k=2+48*c+8*c/psi
    G=add((eps/2+eta*c/4,one),(1/(4*eta),U)); A=add((F(3),one),(-k,h)); D=add((S,one),(F(-1),h),(F(-1),U))
    R=add((F(2),one),(F(4),G),(8*psi,U)); w=add((1/(2*th)+F(3,2),one),(1/phi,h))
    X=add((F(1,2),one),(-(1+th),D),(F(-3),G),(-phi,U))
    return add((F(1),mul(A,X)),(F(-1),mul(h,mul(R,w)))),S,k
def bern(p,S,n):
    m=None
    q={k:x*S**(k[0]+k[1]) for k,x in p.items()}
    for i in range(n+1):
        for j in range(n+1-i):
            l=n-i-j; s=0
            for (a,b),x in q.items():
                if a<=i and b<=j: # coef of h^i U^j W^l after multiplying by (h+U+W)^(n-a-b)
                    s+=x*F(f(n-a-b),f(i-a)*f(j-b)*f(l))
            s/=F(f(n),f(i)*f(j)*f(l)); m=s if m is None else min(m,s)
    return m
t=time.time()
for eps in (F(1,40),F(3,100),F(1,32),F(1,31),F(1,30)):
    best=(F(-9),)
    for th,eta,phi,psi in itertools.product((F(3,2),F(2),F(5,2),F(3)),(F(1,5),F(1,4),F(3,10)),(F(1,3),F(1,2),F(2,3),F(3,4)),(F(3),F(4),F(5))):
        p,S,k=P(eps,th,eta,phi,psi); m=bern(p,S,3)
        if m>best[0]: best=(m,th,eta,phi,psi)
    m,*z=best; p,S,k=P(eps,*z)
    print("eps",eps,"c",(1+eps)/3,"min Bernstein degree 3:",float(m),"degree 5:",float(bern(p,S,5)),"degree 8:",float(bern(p,S,8)),[str(a) for a in z],"kappa",k,f"[{time.time()-t:.1f}s]",flush=True)
