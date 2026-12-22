# determinant of the form (f,g) -> Lambda(Y f g) on polynomials of total degree <= m in (Y,t)
import sympy as sp, sys
from math import factorial
mu,ka=sp.symbols('mu kappa')
def ff(x,k):
    r=1
    for i in range(k): r*=(x-i)
    return r
from functools import lru_cache
R=sp.QQ
@lru_cache(None)
def phi(a,b):
    j=a+b
    s=sum(sp.Rational(ff(j,b-i),factorial(i)*factorial(b-2*i))*(1+mu)**(b-2*i)*(mu+ka)**i for i in range(b//2+1))
    s-=sum(sp.Rational(ff(j,b-i)*ff(j,i),factorial(b-i)*factorial(i))*phi(a,i) for i in range(b))
    return sp.expand(s*sp.Rational(factorial(b),ff(j,b)))
for m in range(1,4):
    B=[(l,d-l) for d in range(m+1) for l in range(d+1)]
    M=sp.Matrix(len(B),len(B),lambda i,j:phi(1+B[i][0]+B[j][0],B[i][1]+B[j][1]))
    from sympy.polys.matrices import DomainMatrix
    dM=DomainMatrix.from_Matrix(M).convert_to(sp.QQ[mu,ka])
    print(m,len(B),sp.factor(dM.det().as_expr() if hasattr(dM.det(),'as_expr') else sp.sympify(dM.domain.to_sympy(dM.det()))),flush=True)
