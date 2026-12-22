"""The hitting lemma via torsion points (round 5, secondary milestone). Numerical control, NOT a proof.
The curve X_t: t (u + 1/u) - (v + 1/v) = t^2 - 1, i.e. F_t(u,v) = t u^2 v + t v - u v^2 - u - (t^2-1) u v = 0.
(1) irreducibility: symbolic factorisation over Q(t) and for a few values of t (control; the proof is via the Newton polygon);
(2) for all values of t produced by a hit (u, v) with u, v in mu_M0, I count the torsion points (u, v) in mu_M x mu_M
    on X_t (M = 2520); Beukers-Smyth: at most 22 * area(Newton) = 44 torsion points in total.
usage: python code/h1/torsion_hits.py M0 M"""
import sys, math, collections
import numpy as np
import sympy as sp

def irreducibility():
    t, x, y = sp.symbols('t x y')
    F = t*x**2*y + t*y - x*y**2 - x - (t**2 - 1)*x*y
    print("factorisation over Q(t):", sp.factor_list(F, x, y, t))
    for tv in [sp.Integer(3), sp.Rational(1, 2), sp.sqrt(2), sp.sqrt(5)/2 + sp.Rational(1, 2)]:
        G = F.subs(t, tv)
        ext = [tv] if not tv.is_rational else []
        fl = sp.factor_list(sp.expand(G), x, y, extension=ext) if ext else sp.factor_list(sp.expand(G), x, y)
        print(f"  t={tv}: nonzero_factors={[(sp.Poly(f, x, y).total_degree(), e) for f, e in fl[1]]}")
    # area of the Newton polygon
    mon = [(2, 1), (0, 1), (1, 2), (1, 0), (1, 1)]
    print("monomials:", mon, "Newton area = 2 (square with diagonals (0,1)-(2,1) and (1,0)-(1,2), both of length 2)")

def count_hits(M0, M):
    xs = 2 * np.cos(2 * np.pi * np.arange(M) / M)          # u + 1/u for u = e^{2 pi i a / M}
    cand = set()
    for a in range(M0 // 2 + 1):
        x = 2 * math.cos(2 * math.pi * a / M0)
        for k in range(1, M0 // 2 + 1):
            y = 2 * math.cos(2 * math.pi * k / M0)
            disc = x * x + 4 - 4 * y
            if disc < 0: continue
            for s in (1, -1):
                tt = (x + s * math.sqrt(disc)) / 2
                if abs(tt) > 1e-7 and abs(abs(tt) - 1) > 1e-7: cand.add(round(tt, 11))
    max_val = 0; dist = collections.Counter(); example = None
    ks_sort = np.argsort(xs); ys_sort = xs[ks_sort]
    for tt in cand:
        yv = tt * xs - (tt * tt - 1)                        # v + 1/v
        pos = np.clip(np.searchsorted(ys_sort, yv), 1, M - 1)
        st, dr = ys_sort[pos - 1], ys_sort[pos]
        nearest_pos = np.where(np.abs(yv - st) < np.abs(yv - dr), pos - 1, pos)
        rot = np.abs(ys_sort[nearest_pos] - yv) < 1e-9
        idx = np.nonzero(rot)[0]
        pts = 0; classes = set()
        for a in idx:
            kk = ks_sort[nearest_pos[a]]
            nv = 1 if (2 * kk) % M == 0 else 2               # v and 1/v (a single value for v = +-1)
            pts += nv
            classes.add(min(a, (M - a) % M))
        dist[pts] += 1
        if pts > max_val: max_val, example = pts, (tt, len(classes))
    print(f"M0={M0} M={M}: {len(cand)} values of t; maximum number of torsion points in mu_M^2 on X_t = {max_val} (t, classes = {example})")
    print("  distribution (points: number of t):", sorted(dist.items()))

if __name__ == '__main__':
    irreducibility()
    count_hits(int(sys.argv[1]), int(sys.argv[2]))
