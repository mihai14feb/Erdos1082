"""Like gamma_three.py, but with one more explicit bound:
  T7_j = gamma*a + (2 j t - t^2/a)/(j(j+1)),  t = 1-a   (the points of the large class A see the rest at at least that many distances; j=1,2,3)
gamma* = the largest gamma with max(T1,T2,T4,T7_j) >= gamma on the whole grid. Exact arithmetic."""
from fractions import Fraction as Fr
import sys
def bound_list(a,b,c,g):
    e2=a*b+b*c+c*a; t=1-a
    L=[("T1",e2/2+Fr(1,4)),("T2",e2+g*a/2),("T4",b+g*(a-b))]
    for j in (1,2,3): L.append((f"T7_{j}",g*a+(2*j*t-t*t/a)/(j*(j+1))))
    return L
def bad_list(g,m):
    worst=(Fr(9),None,None)
    for ia in range(m+1):
        for ib in range(min(ia,m-ia)+1):
            ic=m-ia-ib
            if ic>ib or ic<0 or ib==0: continue
            a,b,c=Fr(ia,m),Fr(ib,m),Fr(ic,m); L=bound_list(a,b,c,g); name_str,v=max(L,key=lambda x:x[1])
            if v-g<worst[0]: worst=(v-g,(a,b,c),name_str)
    return worst
m=int(sys.argv[1]); lo,hi=Fr(1,3),Fr(1,2)
for _ in range(30):
    mid=(lo+hi)/2
    if bad_list(mid,m)[0]>=0: lo=mid
    else: hi=mid
w=bad_list(lo,m); print(f"grid 1/{m}: gamma* ~ {float(lo):.5f}; tightest case (a,b,c)=({float(w[1][0]):.4f},{float(w[1][1]):.4f},{float(w[1][2]):.4f}), active bound {w[2]}")
for g in (Fr(7,20),Fr(9,25),Fr(3,8)):
    w=bad_list(g,m); print(f"   gamma={g}={float(g):.4f}: minimum slack {float(w[0]):+.5f} at ({float(w[1][0]):.4f},{float(w[1][1]):.4f},{float(w[1][2]):.4f}) [{w[2]}]")
