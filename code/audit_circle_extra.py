"""Two minor checks from Zhou's note on circles (section 2), in double precision:
(1) u = 18: every line y = c + d x with c + d^2 = 1, c != 0, with at least three solutions x in X_1 (odd indices), y in Y
    contains the output R_6;
(2) the "half size" case: for m >= 5, u = 2mh <= 60, 2 B_u < (m-1)h + 2 - (h mod 2), with the exception (m,h) = (6,1),
    where B_u is bounded by min(b(u), value from the table if u <= 30)."""
import math, itertools
import numpy as np
TOL = 1e-9
def solutions_B(u, e):
    R = np.array([2*math.cos(math.pi*i/u) for i in range(u+1)])
    xi = list(range(e, u+1, 2)); yi = list(range(2, u+1, 2))
    xs = R[xi]; ys = R[yi]
    results_list = {}
    for i, j in itertools.combinations(range(len(xs)), 2):
        for a in range(len(ys)):
            for b in range(len(ys)):
                if a == b: continue
                d = (ys[a]-ys[b])/(xs[i]-xs[j]); c = ys[a]-d*xs[i]
                if abs(c) < TOL or abs(c+d*d-1) > TOL: continue
                v = c + d*xs
                out = frozenset(yi[int(np.argmin(np.abs(ys-t)))] for t in v if np.abs(ys-t).min() < TOL)
                results_list[(round(c, 7), round(d, 7))] = out
    return results_list
r = solutions_B(18, 1)
large_ones = [s for s in r.values() if len(s) >= 3]
print(f"(1) u=18, e=1: {len(r)} lines with at least two solutions, {len(large_ones)} with at least three; "
      f"all contain R_6: {all(6 in s for s in large_ones)}; output sets: {sorted(set(tuple(sorted(s)) for s in large_ones))}")
Btab = {8:2,9:2,10:2,11:1,12:3,13:1,14:2,15:2,16:2,17:1,18:3,19:1,20:3,21:2,22:2,23:1,24:4,25:1,26:2,27:2,28:3,29:1,30:5}
ok = True; exceptions = []
for mh in range(5, 31):
    u = 2*mh
    b = next(j for j in range(2, u+2) if math.gcd(j, u) == 1)
    if u in Btab: b = min(b, Btab[u])
    for m in range(5, mh+1):
        if mh % m == 0:
            h = mh // m
            if not ((m-1)*h + 2 - h % 2 > 2*b):
                exceptions.append((m, h, b))
print(f"(2) exceptions to 2B_u < (m-1)h+2-eps for u <= 60: {exceptions}   (note: only m=6, h=1)")
# for u >= 61: 2 b(u) <= u/4 ?
bad_list = [u for u in range(62, 2000, 2) if 2*next(j for j in range(2, u+2) if math.gcd(j, u) == 1) > u/4]
print(f"    even u in [62, 2000) with 2 b(u) > u/4: {bad_list}")
