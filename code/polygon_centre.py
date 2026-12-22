"""Regular N-gon (N odd) + centre: exact, combinatorial (the distances on the circle depend only on the step; radius = chord of step k <=> 6k=N or 5N, impossible for N odd)."""
from collections import Counter
from itertools import combinations
import cmath, math
for N in (5,7,9,11,17,23,27,51,101):
    P=list(range(N))+["O"]; n=N+1
    d=lambda a,b:"R" if "O" in (a,b) else min((a-b)%N,(b-a)%N)
    pr=[Counter(d(p,q) for q in P if q!=p) for p in P]; D=len(set().union(*pr)); T2=sum(k*(k-1) for c in pr for k in c.values())
    ab=sum((k-2)**2 for c in pr for k in c.values())+sum(4*(D-len(c)) for c in pr)
    z=[cmath.exp(2j*math.pi*k/N) for k in range(N)]+[0]; col=sum(abs(((b-a)*(c-a).conjugate()).imag)<1e-9 for a,b,c in combinations(z,3)) if N<60 else "-"
    num=[]; 
    for x in sorted(abs(a-b) for a,b in combinations(z,2)):
        if not num or x-num[-1]>1e-9: num.append(x)
    assert T2==2*N*(N-1) and T2-n*(n-1)==N*N-3*N and ab==T2-3*n*(n-1)+4*n*D and len(num)==D
    print(f"n={n:3d} collinear_count={col} D={D} n/2={n//2} 2T={T2} rho={T2/(n*(n-1)):.3f} excess_val={T2-n*(n-1)} required_val={2*n+ab}")
print("n odd: regular n-gon minus one vertex + centre, 2T=(n-1)(2n-5); compared with the maximum found by search")
found={9:112,10:148,11:182,12:228,13:230,14:240,15:286,16:308,18:380,20:436,24:608,27:714,28:728}
for n,g in found.items():
    N=n if n%2 else n-1; P=list(range(n-1))+["O"]
    d=lambda a,b:"R" if "O" in (a,b) else min((a-b)%N,(b-a)%N)
    pr=[Counter(d(p,q) for q in P if q!=p) for p in P]; T2=sum(k*(k-1) for c in pr for k in c.values()); D=len(set().union(*pr))
    assert T2==((n-1)*(2*n-5) if n%2 else 2*(n-1)*(n-2))
    print(f"n={n:2d} polygon+centre 2T={T2} D={D} n//2={n//2} | search 2T={g} | better: {'polygon' if T2>g else 'search_bfs'}")
