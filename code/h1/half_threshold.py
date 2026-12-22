"""Independent check of the signs in §4 (the threshold n/2+4). Without Astra's code."""
import sympy as sp
n,m,x=sp.symbols('n m x')
b=1-sp.Integer(2)/(n+16)
# branch m <= b: Phi(m) = (1-4/n)^2 (6m-3m^2+9 (n+8)/(n-8) (b-m)^2) - (3-2m)^2 ; we show Phi>0 for every real m
Phi=sp.together((1-4/n)**2*(6*m-3*m**2+9*(n+8)/(n-8)*(b-m)**2)-(3-2*m)**2)
num,den=sp.fraction(Phi)
P=sp.Poly(sp.expand(num),m)
a2,a1,a0=[sp.factor(c) for c in P.all_coeffs()]
disc=sp.factor(a1**2-4*a2*a0)
den_f=sp.factor(den)
print('denominator',den_f)
for nm,e in [('a2',a2),('-disc',-disc)]:
    q=sp.Poly(sp.expand(e.subs(n,x+24)),x)
    print(nm,'coefficients after n=24+x all >=0:',all(c>=0 for c in q.all_coeffs()),' constant term >0:',q.all_coeffs()[-1]>0)
# v < 2/(n-2) implies mean >= b:  2/(n+16) - 2(n-12)/((n-2)(n+8)) >= 0
e=sp.factor(sp.Integer(2)/(n+16)-2*(n-12)/((n-2)*(n+8)))
print('difference',e)
# branch m >= b >= 19/20: (25/36)(6m-3m^2)-(3-2m)^2 concave, positive at the endpoints
f=sp.Rational(25,36)*(6*m-3*m**2)-(3-2*m)**2
print('coef m^2',sp.Poly(f,m).LC(),' f(19/20)=',f.subs(m,sp.Rational(19,20)),' f(3/2)=',f.subs(m,sp.Rational(3,2)))
print('b>=19/20 for n>=24:',sp.simplify(b.subs(n,24)-sp.Rational(19,20))>=0, ' (1-4/n)^2>=25/36 at n=24:',(1-sp.Rational(4,24))**2==sp.Rational(25,36))
# v<2/(n-2) from (n-4)v <= 3-2m and m >= (1/2+4/n)(1-v)
v=sp.symbols('v')
vmax=sp.solve(sp.Eq((n-4)*v,3-2*(sp.Rational(1,2)+4/n)*(1-v)),v)[0]
print('v_max - 2/(n-2) =',sp.factor(vmax-2/(n-2)),'(negative for n>16)')
