"""Rigorous constant for the three-class structure (triangular lattice modulo sqrt(-3)).
Classes with fractions a >= b >= c >= 0, a+b+c=1, e2 = ab+bc+ca. Bounds (all proved on paper), for D/n, with induction hypothesis gamma:
  T1 = e2/2 + 1/4                      (theorem B)
  T2 = e2 + gamma*a/2                  (inequality A with W >= gamma*a)
  T4 = b + gamma*(a-b)                 (delete the smallest class, then the bipartition lemma)
gamma* = the largest gamma with max(T1,T2,T4) >= gamma for all (a,b,c). Exact arithmetic with fractions on a grid."""
from fractions import Fraction as Fr
import sys
def bad_list(g, m):
    worst=(Fr(9),None)
    for ia in range(m+1):
        for ib in range(min(ia,m-ia)+1):
            ic=m-ia-ib
            if ic>ib or ic<0: continue
            a,b,c=Fr(ia,m),Fr(ib,m),Fr(ic,m); e2=a*b+b*c+c*a
            v=max(e2/2+Fr(1,4), e2+g*a/2, b+g*(a-b))-g
            if v<worst[0]: worst=(v,(a,b,c))
    return worst
m=int(sys.argv[1]) if len(sys.argv)>1 else 240
lo,hi=Fr(1,3),Fr(1,2)
for _ in range(40):
    mid=(lo+hi)/2
    if bad_list(mid,m)[0]>=0: lo=mid
    else: hi=mid
w=bad_list(lo,m); print(f"grid 1/{m}: gamma* ~ {float(lo):.5f}; tightest case: (a,b,c) = {tuple(float(x) for x in w[1])}, slack {float(w[0]):.2e}")
for g in (Fr(3,8),Fr(19,50),Fr(2,5)):
    w=bad_list(g,m); print(f"   gamma = {g} = {float(g):.4f}: minimum slack {float(w[0]):+.5f} at {tuple(round(float(x),4) for x in w[1])}")
