# phi_b(a): sum_y y^a |y|^(2b) = gamma^a phi_b(a), from A_j = T^j on |x|=1.  T = 1+mu - x*gbar - xbar*g, |g|^2 = mu+kappa
import sympy as sp
from math import comb, factorial
mu,ka,A=sp.symbols('mu kappa a')
def ff(x,k):  # falling factorial
    r=sp.Integer(1)
    for i in range(k): r*=(x-i)
    return r
phi=[]
for b in range(0,9):
    j=A+b
    # harmonic a in T^j: sum_i j!/(i!(a+i)!(j-a-2i)!) tau^(b-2i) |g|^(2i);  in sum_y: sum_i C(j,a+i)C(j,i) sigma_{a,i}
    # C(j,a+i)=C(a+b,b-i)
    lhs=sum(ff(j,b-i)/factorial(b-i)*ff(j,i)/factorial(i)*phi[i] for i in range(b))
    rhs=sum(ff(j,b-i)/ (factorial(i)*factorial(b-2*i))*(1+mu)**(b-2*i)*(mu+ka)**i for i in range(b//2+1))
    lead=ff(j,b)/factorial(b)
    phi.append(sp.factor(sp.simplify((rhs-lhs)/lead)))
    print(b,phi[-1])
# centred moments
print('centred')
for b in range(0,9):
    c=sum(comb(b,i)*(-mu)**(b-i)*phi[i] for i in range(b+1))
    print(b,sp.factor(sp.simplify(c)))
