"""Exact check (integers, Z[sqrt3]) of the record sets: 2T, D, the collinear triples and the excess inequality. 2z = X+iY, X,Y in Z[sqrt3]."""
import sys, itertools, math
from collections import Counter
S3=math.sqrt(3); R=range(-6,7); T={}
for a,b,c,d in itertools.product(R,repeat=4): T.setdefault((round(((2*a+c)+b*S3)/2,6)+0.0,round(((b+2*d)+c*S3)/2,6)+0.0),((2*a+c,b),(b+2*d,c)))
sub=lambda x,y:(x[0]-y[0],x[1]-y[1]); add=lambda x,y:(x[0]+y[0],x[1]+y[1]); mul=lambda x,y:(x[0]*y[0]+3*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
for f in sys.argv[1:]:
    P=[tuple(map(float,l.split()[2:])) for l in open(f) if l.startswith("P ")]; Q=[T[(round(x,6)+0.0,round(y,6)+0.0)] for x,y in P]; n=len(Q)
    assert len(set(Q))==n and all(abs((X[0]+X[1]*S3)/2-x)+abs((Y[0]+Y[1]*S3)/2-y)<1e-9 for (X,Y),(x,y) in zip(Q,P))
    d2=lambda p,q:add(mul(sub(p[0],q[0]),sub(p[0],q[0])),mul(sub(p[1],q[1]),sub(p[1],q[1])))
    col=sum(sub(mul(sub(b[0],a[0]),sub(c[1],a[1])),mul(sub(b[1],a[1]),sub(c[0],a[0])))==(0,0) for a,b,c in itertools.combinations(Q,3))
    pr=[Counter(d2(p,q) for q in Q if q!=p) for p in Q]; D=len(set().union(*pr)); T2=sum(k*(k-1) for c in pr for k in c.values()); ab=sum((k-2)**2 for c in pr for k in c.values())+sum(4*(D-len(c)) for c in pr)
    witness_counts=Counter(sum(d2(p,q)==d2(p,r) for p in Q if p not in(q,r)) for q,r in itertools.combinations(Q,2))
    print(f"n={n} collinear_count={col} D={D} 2T={T2} excess_val={T2-n*(n-1)} needed_for_counterexample={2*n+ab} deviation2={ab} witnesses(0,1,2)={[witness_counts[i] for i in range(3)]} identity_ok={ab==T2-3*n*(n-1)+4*n*D}")
    print("   per-point profiles:",Counter(tuple(sorted(c.values(),reverse=True)) for c in pr).most_common(4))
