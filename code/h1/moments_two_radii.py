"""Independent derivation of the moments M_1..M_6 from the mean value formula on two concentric circles
(without Astra's recurrence (3)), then comparison with recurrence (3); numerical check of the mean value formula."""
import sympy as sp, random, cmath, math
from math import comb
m,h,n,s,t=sp.symbols('m h n s t',positive=True)
v=h/n
M={0:sp.Integer(1),1:m}
for k in range(2,8):
    up,um=1+v,1-v
    Tp,Tm=1+2*m+h,1+2*m-h
    X=sp.Symbol('X')
    lhs=sum(comb(k,j)**2*(up**(k-j)-um**(k-j))*(M[j] if j<k-1 else X) for j in range(k))
    rhs=(Tp**k-Tm**k)/n
    if k==2:
        assert sp.simplify(lhs.subs(X,m)-rhs)==0; continue
    sol=sp.expand(sp.solve(sp.Eq(lhs,rhs),X)[0])
    e=sp.expand(sol.subs(n,1/sp.sqrt(t)).subs(h,sp.sqrt(s)))
    assert not e.has(sp.sqrt(s)) and not e.has(sp.sqrt(t)),k
    M[k-1]=e
def B(k,a,b): return sum(comb(k,2*i+1)*a**(k-2*i-1)*b**i for i in range((k+1)//2))
MA=[sp.Integer(1)]
for k in range(2,8):
    r=B(k,1+2*m,s)-sum(comb(k,j)**2*MA[j]*B(k-j,1,s*t) for j in range(k-1))
    MA.append(sp.expand(r/k**2))
for j in range(7): assert sp.expand(M[j]-MA[j])==0,j
print('recurrence (3) agrees with the direct derivation, M_0..M_6')
random.seed(1)
for trial in range(5):
    P=[complex(random.uniform(-2,2),random.uniform(-2,2)) for _ in range(9)]
    g=sum(P)/len(P); P=[y-g for y in P]
    u=random.uniform(0.3,3); K=2048
    for k in range(1,8):
        avg=sum(sum(abs(cmath.rect(math.sqrt(u),2*math.pi*i/K)-y)**(2*k) for y in P) for i in range(K))/K
        form=sum(comb(k,j)**2*u**(k-j)*sum(abs(y)**(2*j) for y in P) for j in range(k+1))
        assert abs(avg-form)<1e-8*form,(k,avg,form)
print('mean value formula checked numerically (5 configurations, k=1..7)')
