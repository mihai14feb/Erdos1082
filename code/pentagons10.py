"""The unlabelled tables with 10 diameter endpoints (Zhou's note "Finite", "Reducing fourteen points to ten"): the rank
table is invariant under the shift by two indices, so the points form two regular pentagons with the same centre;
the large one has radius 1, and one distance between the pentagons equals the diagonal of the large one. Model (complex coordinate and
its conjugate, formal): A_j = rho^j, B_j = z rho^j, z = 1 + x, conj(z) = 1 + D/x, D = 2 - rho^2 - rho^-2, rho = exp(2 pi i/5).
The squared distances, multiplied by x, are polynomials in x over Q(rho). With the general sieve (code/sieve2.py) we search for all
points that can be added without a new colour (budget 8), for every value of the parameter x.
usage: pentagons10.py out_path
"""
import sys, itertools
sys.path.insert(0, 'code')
import extend12_famK as FK
import sieve2 as S2
from extend12_famK import PolK
from flint import fmpq, fmpq_poly

PolK.m = fmpq_poly([1, 1, 1, 1, 1])                 # Phi_5
u = fmpq_poly([0, 1])
def rp(k):                                          # rho^k as an element of Q(rho)
    r = fmpq_poly([1])
    for _ in range(k % 5): r = (r * u) % PolK.m
    return r
Dd = (2 - rp(2) - rp(-2)) % PolK.m
x = PolK([fmpq_poly([0]), fmpq_poly([1])])
# sites (Z, Y): A_j = (rho^j, rho^-j); B_j = ((1+x) rho^j, (1 + D/x) rho^-j).  We work with x*Y instead of Y.
Z = [PolK([rp(j)]) for j in range(5)] + [PolK([rp(j), rp(j)]) for j in range(5)]
xY = [PolK([fmpq_poly([0]), rp(-j)]) for j in range(5)] + [PolK([(Dd * rp(-j)) % PolK.m, rp(-j)]) for j in range(5)]
n = 10
D = [[PolK([])] * n for _ in range(n)]
for i in range(n):
    for j in range(n):
        if i != j: D[i][j] = (Z[i] - Z[j]) * (xY[i] - xY[j])          # x * |p_i - p_j|^2
L = []
for i in range(n):
    for j in range(i + 1, n):
        if not any((D[i][j] - l).is_zero() for l in L): L.append(D[i][j])
print("distinct colours, generic:", len(L))
with open(sys.argv[1], 'w') as out:
    out.write(f"two pentagons: {len(L)} colours, generic\n")
    S2.sieve_table(FK.BaseK(), 'pentagons10', D, L, out, 1, 8, 8)
print(open(sys.argv[1]).read()[:1500])
