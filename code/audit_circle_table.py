"""Independent recomputation of the table A_u, B_u, C_u from Zhou's note on circles (AnyRichCircle, section 2).
rho = exp(i pi/u), R_i = 2cos(pi i/u), X_e = {R_i : 0<=i<=u, i = e mod 2}, Y = X_0 without 2.
A_u: the maximum number of solutions (x,y) in X_e x X_f of y = c + d x with c,d nonzero;
B_u: x in X_e, y in Y, with c + d^2 = 1;   C_u: x in X_0, y in Y, with c + 2d = 2.
Numerical screen in double precision (tolerance 1e-9); it is not an exact verification."""
import math, itertools, sys
import numpy as np


def table_list(u):
    R=np.array([2*math.cos(math.pi*i/u) for i in range(u+1)])
    X=[R[0::2],R[1::2]]; Y=R[2::2]   # X_0 without index 0
    def max_val(xs,ys,cond):
        best=1; bl=None
        for i,j in itertools.combinations(range(len(xs)),2):
            for a in range(len(ys)):
                for b in range(len(ys)):
                    if a==b: continue
                    d=(ys[a]-ys[b])/(xs[i]-xs[j]); c=ys[a]-d*xs[i]
                    if abs(c)<1e-9 or not cond(c,d): continue
                    v=c+d*xs; n=int((np.abs(v[:,None]-ys[None,:]).min(axis=1)<1e-9).sum())
                    if n>best: best=n; bl=(c,d)
        return best
    A=max(max_val(X[e],X[f],lambda c,d:True) for e in (0,1) for f in (0,1))
    B=max(max_val(X[e],Y,lambda c,d:abs(c+d*d-1)<1e-9) for e in (0,1))
    C=max_val(X[0],Y,lambda c,d:abs(c+2*d-2)<1e-9)
    return A,B,C
zhou={8:(3,2,1),9:(2,2,1),10:(3,2,1),11:(2,1,1),12:(4,3,2),13:(2,1,1),14:(3,2,1),15:(2,2,1),16:(3,2,1),17:(2,1,1),18:(4,3,2),19:(2,1,1),
      20:(3,3,1),21:(2,2,1),22:(3,2,1),23:(2,1,1),24:(4,4,2),25:(2,1,1),26:(3,2,1),27:(2,2,1),28:(3,3,1),29:(2,1,1),30:(5,5,3)}
ok=True
for u in range(int(sys.argv[1]),int(sys.argv[2])+1):
    t=table_list(u); same=t==zhou[u]; ok&=same
    J=u//2; A,B,C=t
    cond=(2*B+C<=J, 2*J+1-2*B>u/2, 2*B+A<=J)
    print(f"u={u:2d}: A,B,C = {t}  paper_vals: {zhou[u]}  {'same' if same else 'DIFFERENT'}   conditions (2B+C<=J, 2J+1-2B>u/2, 2B+A<=J): {cond}",flush=True)
print("TABLE CONFIRMED" if ok else "THERE ARE DIFFERENCES")
