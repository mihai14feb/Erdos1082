"""Seeds with 3 and 4 colours in case I of the seeded proposition (S of type (14, 8) inside a P of type (20, 9)).

q = 4 (six rigid components), 4 new colours allowed. A new point x with at most 4 new colours is of one of the types:
  T1  three old spokes or three equal spokes (in the old field; the standard enumeration over all triangles);
  otherwise it has at most two old spokes, no equal triple, hence 5-7 new spokes, each colour at most twice:
  T2  two pairs of equidistant anchors with distinct perpendicular bisectors: their intersection (old field);
  T2d one equidistant pair and two old spokes c, c' to two other anchors h, h': intersection of the bisector with the line
      d_h - d_h' = c - c' (old field), if the lines do not coincide;
  T3  point on a bisector, with an old spoke to an anchor outside the pair (equation of degree 2);
  U   three pairs with the same bisector and no old spoke (new spokes (2,2,2,1)): undetermined point on an axis with three
      pairs; an axis with u anchors on it contains at most 2 - u such points (no three collinear).
Search: (a) for every T3 point with at least 3 new colours and (b1) for every determined point (T1, T2, T2d) with at
least 2 new colours: the point is added to the anchors (8 anchors, at most 2 new colours left, 8 >= 2b + 3) and the
other 6 points are searched completely at budget 8; then the candidates at budget 9. (b2) There remain the sets S minus K formed only of determined points
with at most one new colour and U points: one reports the maximum size of a compatible set of such determined points
and the capacity of the axes with three pairs. If their sum is below 7, the case is excluded.

q = 3 (the heptagon), 5 new colours allowed. By the maximality argument in the note (checked by hand), a new point has
all 7 spokes distinct: 5 new and two different old ones; it is the intersection of two circles around two anchors.
usage: extend_b4.py out_path
"""
import sys, itertools, time
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
import extend12_small as M
from flint import fmpq, fmpq_poly

HOW_MANY, BUDGET, BUDGET2 = 7, 8, 9

def points_on_line(K, D, al, be, ga, h, col):
    """the points of the line al*e + be*f = ga at squared distance col from anchor h: list of (K', lift_elem, e, f)."""
    m = len(D)
    U, V, Z = D[0][1], D[0][2], D[1][2]; W = U + V - Z
    if not al.is_zero(): e0 = K.m(ga, K.inv(al)); f0 = fmpq_poly([0])
    else: e0 = fmpq_poly([0]); f0 = K.m(ga, K.inv(be))
    ve = (-be) % K.f; vf = al
    c2 = (K.m(U, K.m(ve, ve)) + K.m(V, K.m(vf, vf)) + K.m(W, K.m(ve, vf))) % K.f
    c1 = (2 * K.m(U, K.m(e0, ve)) + 2 * K.m(V, K.m(f0, vf)) + K.m(W, K.m(e0, vf) + K.m(f0, ve))) % K.f
    c0n = (K.m(U, K.m(e0, e0)) + K.m(V, K.m(f0, f0)) + K.m(W, K.m(e0, f0))) % K.f
    assert not c2.is_zero()
    c2i = K.inv(c2)
    Ah = D[0][h] + U - D[1][h]; Bh = D[0][h] + V - D[2][h]
    l1 = (c1 - K.m(ve, Ah) - K.m(vf, Bh)) % K.f
    l0 = (c0n - K.m(e0, Ah) - K.m(f0, Bh) + D[0][h]) % K.f
    out = []
    for Kp, lift_elem, uh in M.quadratic_extensions(K, K.m(l1, c2i), K.m((l0 - col) % K.f, c2i)):
        e = (lift_elem(e0) + Kp.m(uh, lift_elem(ve))) % Kp.f; f = (lift_elem(f0) + Kp.m(uh, lift_elem(vf))) % Kp.f
        out.append((Kp, lift_elem, e, f))
    return out

def branch8(K, D, L, sp, results_list):
    """adds the point with spokes sp to the anchors and searches completely for the other HOW_MANY-1 points; puts (colours, candidates) into results_list."""
    D8 = [row[:] + [sp[i]] for i, row in enumerate(D)] + [sp[:] + [fmpq_poly([0])]]
    L8 = X.table_colors(K, D8); b8 = BUDGET - len(L8)
    assert 0 <= b8 and 8 >= 2 * b8 + 3
    c8 = X.candidates(K, D8, L8, b8, min(8, 2 * b8 + 3))
    if len(c8) < HOW_MANY - 1: return
    for T in X.subsets(K, D8, L8, c8, HOW_MANY - 1, BUDGET):
        LT = X.table_colors(K, T); b2 = BUDGET2 - len(LT)
        results_list.append((len(LT), len(X.candidates(K, T, LT, b2, 2 * b2 + 3))))

def count_new(K, L, sp):
    Lk = {K.elem_key(x) for x in L}
    return len({K.elem_key(v) for v in sp} - Lk)

def q4(idx, word, out):
    comp = []; R.solve_pattern(word, None, comp)
    m = 7; b = 4
    for ci, (f, L, real) in enumerate(comp):
        t0 = time.time()
        K = X.NumberField(f); D = X.table_from_component(word, L); q = len(L)
        assert BUDGET - q == b
        U, V = D[0][1], D[0][2]
        Ai = [(D[0][i] + U - D[1][i]) % K.f for i in range(m)]; Bi = [(D[0][i] + V - D[2][i]) % K.f for i in range(m)]
        per = list(itertools.combinations(range(m), 2))
        med = [M.bisector(K, D, g, h) for g, h in per]
        det_pts = {}
        def put_point(sp):
            if M.good_point(K, D, L, sp, b): det_pts.setdefault(tuple(K.elem_key(v) for v in sp), sp)
        for sp in X.candidates(K, D, L, b, m): put_point(sp)                       # T1
        n1 = len(det_pts)
        def intersect(l1, l2):
            (a1, b1, g1), (a2, b2, g2) = l1, l2
            det = (K.m(a1, b2) - K.m(a2, b1)) % K.f
            if det.is_zero(): return None
            di = K.inv(det)
            return K.m((K.m(g1, b2) - K.m(g2, b1)) % K.f, di), K.m((K.m(a1, g2) - K.m(a2, g1)) % K.f, di)
        classes = []          # axes: classes of identical perpendicular bisectors
        for a in range(len(per)):
            for c in range(a + 1, len(per)):
                p = intersect(med[a], med[c])
                if p is not None: put_point(M.spokes_from_coords(K, D, p[0], p[1])); continue          # T2
                (a1, b1, g1), (a2, b2, g2) = med[a], med[c]
                if ((K.m(a1, g2) - K.m(a2, g1)) % K.f).is_zero() and ((K.m(b1, g2) - K.m(b2, g1)) % K.f).is_zero():
                    for cl in classes:
                        if a in cl or c in cl: cl.update([a, c]); break
                    else: classes.append({a, c})
        n2 = len(det_pts) - n1
        for a, (g, h0) in enumerate(per):                                           # T2d
            others = [i for i in range(m) if i not in (g, h0)]
            for h, h2 in itertools.combinations(others, 2):
                for c in L:
                    for c2 in L:
                        line_coeffs = ((Ai[h2] - Ai[h]) % K.f, (Bi[h2] - Bi[h]) % K.f, (D[0][h2] - D[0][h] + c - c2) % K.f)
                        p = intersect(med[a], line_coeffs)
                        if p is None: continue
                        sp = M.spokes_from_coords(K, D, p[0], p[1])
                        if ((sp[h] - c) % K.f).is_zero(): put_point(sp)
        n2d = len(det_pts) - n1 - n2
        results_list = []
        strong_items = [sp for sp in det_pts.values() if count_new(K, L, sp) >= 2]
        weak_pts = [sp for sp in det_pts.values() if count_new(K, L, sp) <= 1]
        for sp in strong_items: branch8(K, D, L, sp, results_list)                                    # (b1)
        nb1 = len(results_list)
        n3 = 0                                                                        # (a)
        for a, (g, h0) in enumerate(per):
            al, be, ga = med[a]
            for h in range(m):
                if h in (g, h0): continue
                for col in L:
                    for Kp, lift_elem, e, ff in points_on_line(K, D, al, be, ga, h, col):
                        Dp = [[lift_elem(x) for x in row] for row in D]; Lp = [lift_elem(x) for x in L]
                        sp = M.spokes_from_coords(Kp, Dp, e, ff)
                        if not M.good_point(Kp, Dp, Lp, sp, b) or count_new(Kp, Lp, sp) < 3: continue
                        n3 += 1
                        branch8(Kp, Dp, Lp, sp, results_list)
        # (b2): determined points with at most one new colour + capacity of the axes with three pairs
        coord = [X.coords_of(K, D, [D[i][0], D[i][1], D[i][2]]) for i in range(m)]
        cap_U = 0; axes_text = []
        for cl in classes:
            al, be, ga = med[min(cl)]
            u = sum(1 for i in range(m) if ((K.m(al, coord[i][0]) + K.m(be, coord[i][1]) - ga) % K.f).is_zero())
            axes_text.append(f"{len(cl)}per/u={u}")
            if len(cl) >= 3: cap_U += max(0, 2 - u)
        emax = 0
        for k in range(1, len(weak_pts) + 1):
            if X.subsets(K, D, L, weak_pts, k, BUDGET): emax = k
            else: break
        old_count = sum(1 for sp in weak_pts if count_new(K, L, sp) == 0)
        out.write(f"{idx} comp={ci} q=4 fdegree={f.degree()} real={int(real)} T1={n1} T2={n2} T2d={n2d} determined_strong={len(strong_items)} tables_b1={nb1} points_T3={n3} tables_a={len(results_list) - nb1}"
                  f" determined_weak={len(weak_pts)} (old_only={old_count}) max_weak_subset={emax} axes=[{','.join(axes_text)}] capacity_U={cap_U} total_sum={emax + cap_U}"
                  + (" ext(colors,candidates)=" + ','.join(f"{a}:{c}" for a, c in results_list) if results_list else "") + f" sec={time.time() - t0:.0f}\n"); out.flush()

def q3(idx, word, out):
    comp = []; R.solve_pattern(word, None, comp)
    m = 7; b = 5
    for ci, (f, L, real) in enumerate(comp):
        t0 = time.time()
        K = X.NumberField(f); D = X.table_from_component(word, L)
        U, V = D[0][1], D[0][2]
        Ai = [(D[0][i] + U - D[1][i]) % K.f for i in range(m)]; Bi = [(D[0][i] + V - D[2][i]) % K.f for i in range(m)]
        npt = 0; results_list = []; neq = 0
        for h, h2 in itertools.combinations(range(m), 2):
            for c in L:
                for c2 in L:
                    if K.elem_key(c) == K.elem_key(c2): continue
                    line_coeffs = ((Ai[h2] - Ai[h]) % K.f, (Bi[h2] - Bi[h]) % K.f, (D[0][h2] - D[0][h] + c - c2) % K.f)
                    neq += 1
                    for Kp, lift_elem, e, ff in points_on_line(K, D, line_coeffs[0], line_coeffs[1], line_coeffs[2], h, c):
                        Dp = [[lift_elem(x) for x in row] for row in D]; Lp = [lift_elem(x) for x in L]
                        sp = M.spokes_from_coords(Kp, Dp, e, ff)
                        if not M.good_point(Kp, Dp, Lp, sp, b) or count_new(Kp, Lp, sp) != 5: continue
                        npt += 1
                        branch8(Kp, Dp, Lp, sp, results_list)
        out.write(f"{idx} comp={ci} q=3 fdegree={f.degree()} real={int(real)} two_circle_equations={neq} points_with_5_new_colors={npt} tables14={len(results_list)}"
                  + (" ext(colors,candidates)=" + ','.join(f"{a}:{c}" for a, c in results_list) if results_list else "") + f" sec={time.time() - t0:.0f}\n"); out.flush()

if __name__ == '__main__':
    R.configure(7)
    with open(sys.argv[1], 'w') as out:
        for l in open('results/dyadic/t7_catalog.txt'):
            p = l.split()
            if p[2] not in ('ours:finitely_many', 'ours:excluded'): continue
            q = max(int(c) for c in p[1]) + 1
            if q == 3: q3(int(p[0]), p[1], out)
            elif q == 4: q4(int(p[0]), p[1], out)
