"""Independent checks for Zhou's note on diameters (Diameter.tex), written from the text:
(1) the 8 exceptional tables at n = 14 (from code/diam_ranks.cpp): all 9 ranks, equal sides,
    step 2 alternates between two distinct values, step 6 alternates between 8 and 9;
(2) the model {w^j} u {-u w^j}, w = e^{2 pi i/7}, u = 2cos(pi/14) - 1: 9 distances, no three collinear (numeric);
(3) the model cannot be extended: the F_29 loop of the note, plus a search over the reals by trilateration;
(4) h = 12 in the rich circle theorem: at most 3 reused angles (modulo 193 and 313, and over the reals)."""
import math, itertools, cmath
# ---------- (1)
table_list = [list(map(int, l.split()[1:])) for l in open('results/dyadic/diam_exceptions14.txt')]
n = 14
def R_of(t):
    R = {}; it = iter(t)
    for i in range(n):
        for j in range(i+1, n):
            R[(i, j)] = next(it)
    return lambda a, b: R[(min(a % n, b % n), max(a % n, b % n))]
ok1 = len(table_list) == 8
for t in table_list:
    R = R_of(t)
    ok1 &= set(t) == set(range(1, 10))
    ok1 &= len({R(i, i+1) for i in range(n)}) == 1
    p2 = [R(i, i+2) for i in range(n)]
    ok1 &= len(set(p2[0::2])) == 1 and len(set(p2[1::2])) == 1 and p2[0] != p2[1]
    p6 = [R(i, i+6) for i in range(n)]
    ok1 &= len(set(p6[0::2])) == 1 and len(set(p6[1::2])) == 1 and {p6[0], p6[1]} == {8, 9}
    ok1 &= all(R(i, i+7) == 9 for i in range(n))
print("(1) the 8 exceptional tables have the properties stated in the note:", ok1)
# ---------- (2)
w = cmath.exp(2j*math.pi/7); u = 2*math.cos(math.pi/14) - 1
M = [w**j for j in range(7)] + [-u*w**j for j in range(7)]
def distinct_vals(vals, tol=1e-9):
    out = []
    for v in sorted(vals):
        if not out or v - out[-1] > tol: out.append(v)
    return out
pal = distinct_vals([abs(a-b) for a, b in itertools.combinations(M, 2)])
col = min(abs(((b-a).conjugate()*(c-a)).imag) for a, b, c in itertools.combinations(M, 3))
print(f"(2) the model: {len(pal)} distinct distances (note: 9); minimal triangle area (doubled) = {col:.4f} (> 0: no three collinear)")
# ---------- (3) F_29
p = 29
assert all(pow(2, k, p) != 1 for k in range(1, 28)) and pow(2, 28, p) == 1
inv = lambda x: pow(x, -1, p)
U = [((a*pow(2, 4*j, p)) % p, (a*inv(pow(2, 4*j, p))) % p) for j in range(7) for a in (1, (-16) % p)]
assert len(set(U)) == 14
D = {((v[0]-x[0])*(v[1]-x[1])) % p for v in U for x in U if v != x}
cnt = sum(1 for x in range(p) for y in range(p) if all(((x-a)*(y-b)) % p in D for a, b in U))
print(f"(3) F_29: |D| = {len(D)} (note: 9), zero in D: {0 in D}, points that can be added: {cnt} (note: 0)")
# (3') over the reals: a new point has its distances to three fixed vertices in the palette
A = M[0], M[1], M[2]
found = 0
for d1, d2 in itertools.product(pal, repeat=2):
    # intersection of the circles with centre A[0] radius d1 and A[1] radius d2
    c0, c1 = A[0], A[1]; L = abs(c1-c0)
    if d1 + d2 < L - 1e-12 or abs(d1-d2) > L + 1e-12: continue
    a = (d1*d1 - d2*d2 + L*L) / (2*L); h2 = max(d1*d1 - a*a, 0.0); e = (c1-c0)/L
    for sg in (1, -1):
        q = c0 + a*e + sg*math.sqrt(h2)*1j*e
        if min(abs(q-x) for x in M) < 1e-7: continue
        if all(min(abs(abs(q-x)-d) for d in pal) < 1e-7 for x in M): found += 1
print(f"(3') over the reals: new points with all distances in the palette: {found}")
# ---------- (4)
def max_reused(p):
    g = next(x for x in range(2, p) if pow(x, 24, p) == 1 and all(pow(x, k, p) != 1 for k in range(1, 24)))
    x = [(pow(g, i, p) + pow(g, -i, p)) % p for i in range(13)]
    assert len(set(x)) == 13
    targets = {x[i] for i in (2, 4, 6, 8, 10, 12)}
    best = 0
    for uu in range(2, p-1):
        for e in (0, 1):
            best = max(best, sum(1 for i in range(e, 13, 2) if (1 - uu*uu + uu*x[i]) % p in targets))
    return best
print("(4) h = 12, maximal number of reused angles: modulo 193:", max_reused(193), " modulo 313:", max_reused(313), " (note: 3)")
X = [2*math.cos(math.pi*i/12) for i in range(13)]; T = [X[i] for i in (2, 4, 6, 8, 10, 12)]
bestr = 0
for e in (0, 1):
    idx = list(range(e, 13, 2))
    for i1, i2 in itertools.combinations(idx, 2):
        for y1, y2 in itertools.permutations(T, 2):
            r = (y1 - y2) / (X[i1] - X[i2])
            if r <= 1e-9 or abs(r-1) < 1e-9: continue
            if abs(1 - r*r + r*X[i1] - y1) > 1e-9: continue
            bestr = max(bestr, sum(1 for i in idx if min(abs(1 - r*r + r*X[i] - t) for t in T) < 1e-9))
print("    over the reals (r > 0, r != 1):", bestr)
