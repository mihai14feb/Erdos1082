"""Exact audit (SymPy, rational numbers) of the polynomial identities in Astra's note (moments, H2).
Random set of n rational points, centred at the centre of mass. The palette sums (sum s_i^j) are symbols."""
import random, sys
import sympy as sp
x1,x2,S1p,S2p,S3p=sp.symbols('x1 x2 sig1 sig2 sig3')
def part(poly,d):
    P=sp.Poly(sp.expand(poly),x1,x2); return sp.expand(sum(c*x1**i*x2**j for (i,j),c in P.terms() if i+j==d))
ok=True
for n,seed in ((7,1),(10,2),(13,3)):
    rng=random.Random(seed); pts=[(sp.Rational(rng.randint(-9,9),rng.randint(1,4)),sp.Rational(rng.randint(-9,9),rng.randint(1,4))) for _ in range(n)]
    cx=sum(p[0] for p in pts)/n; cy=sum(p[1] for p in pts)/n; pts=[(a-cx,b-cy) for a,b in pts]
    u=x1**2+x2**2; d2=[(x1-a)**2+(x2-b)**2 for a,b in pts]
    A1=sp.expand(sum(d2)-2*S1p); A2=sp.expand(sum(q**2 for q in d2)-2*S2p); A3=sp.expand(sum(q**3 for q in d2)-2*S3p)
    t=A1; F=sp.expand(A2-t**2); B=sp.expand(A3-t**3); R=sp.expand(B-(n+1)*u*F)
    V=sum((x1*a+x2*b)**2 for a,b in pts); L=sum((a*a+b*b)*(x1*a+x2*b) for a,b in pts); W=sum((x1*a+x2*b)**3 for a,b in pts)
    c=sum(a*a+b*b for a,b in pts)-2*S1p
    T=[]
    T.append(("t = n u + c", sp.expand(t-(n*u+c))==0))
    T.append(("F_(4) = -n(n-1)u^2", sp.expand(part(F,4)+n*(n-1)*u**2)==0))
    T.append(("F_(3) = 0", part(F,3)==0))
    r=sp.expand(part(F,2)-4*V); T.append(("F_(2) = alpha u + 4V", sp.simplify(sp.cancel(r/u)).is_polynomial(x1,x2) and sp.Poly(sp.cancel(r/u),x1,x2).total_degree()<=0))
    T.append(("F_(1) = -4L", sp.expand(part(F,1)+4*L)==0))
    T.append(("deg R <= 4", sp.Poly(R,x1,x2).total_degree()<=4))
    r=sp.expand(part(R,4)-4*(2-n)*u*V); q=sp.cancel(r/u**2); T.append(("R_(4) = beta u^2 + 4(2-n)uV", sp.Poly(q,x1,x2).total_degree()<=0))
    T.append(("R_(3) = (4n-8)uL - 8W", sp.expand(part(R,3)-((4*n-8)*u*L-8*W))==0))
    lap=lambda f:sp.expand(sp.diff(f,x1,2)+sp.diff(f,x2,2))
    T.append(("Lap(uL) = 8L", sp.expand(lap(u*L)-8*L)==0)); T.append(("Lap(W) = 6L", sp.expand(lap(W)-6*L)==0))
    for name_str,v in T:
        ok&=bool(v)
        if not v: print(f"n={n}: FAILURE at {name_str}")
    print(f"n={n}: {sum(bool(v) for _,v in T)}/{len(T)} identities confirmed")
# averages over the four directions
rr,a,b=sp.symbols('r a b'); uu=rr**2; bb=a*a+b*b
dirs=[(rr,0),(-rr,0),(0,rr),(0,-rr)]
m4=sp.expand(sum(((X-a)**2+(Y-b)**2)**2 for X,Y in dirs)/4-(uu**2+4*uu*bb+bb**2)); m6=sp.expand(sum(((X-a)**2+(Y-b)**2)**3 for X,Y in dirs)/4-(uu**3+9*uu**2*bb+9*uu*bb**2+bb**3))
print("mean of |x-y|^4 over four directions:",m4==0,"; mean of |x-y|^6:",m6==0); ok&=(m4==0 and m6==0)
# relation (1)
n,v,m,w=sp.symbols('n v m w'); tp=1+2*m+n*v; tm=1+2*m-n*v
e1=sp.expand(tp**2+tp*tm+tm**2-(3+v**2+18*m+9*w)-((n**2-1)*v**2-(6*m-12*m**2+9*w)))
print("relation (1):",e1==0); ok&=(e1==0)
# the two quadratics of (2)
q1=sp.expand(sp.Rational(69,100)*(6*m-3*m**2+18*(sp.Rational(19,20)-m)**2)-(3-2*m)**2); q2=sp.expand(sp.Rational(69,100)*(6*m-3*m**2)-(3-2*m)**2)
print("quadratic for m<=19/20:",q1,"; discriminant",sp.discriminant(q1,m),"<0:",sp.discriminant(q1,m)<0)
print("quadratic for m>=19/20:",q2,"; values at 19/20 and 3/2:",q2.subs(m,sp.Rational(19,20)),q2.subs(m,sp.Rational(3,2)))
ok&=bool(sp.discriminant(q1,m)<0) and q2.subs(m,sp.Rational(19,20))>0 and q2.subs(m,sp.Rational(3,2))>0 and sp.Poly(q2,m).LC()<0
# (n-4)^2 >= 69/100 (n^2-1) for n>=24
g=sp.expand((n-4)**2-sp.Rational(69,100)*(n**2-1)); print("(n-4)^2 - 69/100 (n^2-1) at n=24:",g.subs(n,24),"; derivative at 24:",sp.diff(g,n).subs(n,24))
print("ALL CONFIRMED" if ok else "THERE ARE FAILURES")
