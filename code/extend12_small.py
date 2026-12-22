"""Seeds with 3 or 4 colours for the 12-point theorem (Zhou's note "Finite", section "Twelve points with at most
seven distances", cases q = 3, 4), verified by an independent route, without the maximality argument at q = 4.

q = 3 (the regular heptagon, pattern 758): the hand argument in the note (verified) only requires: (a) any deletion of a
vertex keeps all 3 colours; (b) there is no new point with all spokes of old colours. The program checks (a) and (b).

q = 4 (six patterns): budget 7, hence at most 3 new colours. A new point x has either three old spokes or three equal
spokes (type 1: the standard enumeration with b = 3 over all triangles), or at most two old spokes and no equal triple; then
it has 5 or 6 new spokes in 3 colours, each at most twice, hence two disjoint pairs of anchors equidistant from x:
  type 2: their perpendicular bisectors are distinct, x is their intersection (coordinates in the old field);
  type 3: the bisectors coincide; x lies on this axis and has one old spoke to an anchor (degree 2 equation over the field).
The sets formed only of points of types 1 and 2 are enumerated in the old field. For each point of type 3 one passes to
the quadratic extension, adds the point to the anchors (8 anchors, at most 2 new colours left, 8 >= 2b+3) and searches
exhaustively for the other 4 points.
usage: extend12_small.py output
"""
import sys, itertools
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
from flint import fmpq, fmpq_mat, fmpq_poly

def quadratic_extensions(K, q1, q0):
    """the fields of K[u]/(u^2 + q1 u + q0), K = Q[t]/(f): list of (K', lift_elem, u') with lift_elem: element of K -> K'."""
    f = K.f; n0 = f.degree(); n = 2 * n0
    if ((K.m(q1, q1) - 4 * q0) % f).is_zero():        # double root: u = -q1/2, in the old field
        return [(K, (lambda p: p % f), ((-q1) / 2) % f)]
    fc = list(f.coeffs()); lc = fc[n0]
    def vec(p, j):       # the element p(t) * u^j as a vector (basis t^i u^j, index i + n0*j)
        v = [fmpq(0)] * n
        for i, c in enumerate(p.coeffs()): v[i + n0 * j] = c
        return v
    def mul_t(v):
        r = [fmpq(0)] * n
        for j in range(2):
            for i in range(n0):
                c = v[i + n0 * j]
                if c == 0: continue
                if i + 1 < n0: r[i + 1 + n0 * j] += c
                else:
                    for a in range(n0): r[a + n0 * j] += -c * fc[a] / lc
        return r
    def mul_u(v):
        r = [fmpq(0)] * n
        for i in range(n0): r[i + n0] += v[i]                       # p(t) * u
        p1 = fmpq_poly(v[n0:])                                        # p1(t) u * u = -p1 q1 u - p1 q0
        a = (-(p1 * q1)) % f; bb = (-(p1 * q0)) % f
        for i, c in enumerate(a.coeffs()): r[i + n0] += c
        for i, c in enumerate(bb.coeffs()): r[i] += c
        return r
    for c in range(0, 80):
        def mul_w(v):
            a = mul_u(v); bt = mul_t(v)
            return [a[i] + c * bt[i] for i in range(n)]
        cols = [[fmpq(1)] + [fmpq(0)] * (n - 1)]
        for _ in range(n): cols.append(mul_w(cols[-1]))
        P = fmpq_mat(n, n, [cols[j][i] for i in range(n) for j in range(n)])
        if P.det() == 0: continue
        Pi = P.inv()
        x = Pi * fmpq_mat(n, 1, cols[n])
        chi = fmpq_poly([-x[i, 0] for i in range(n)] + [1])
        vec_t = [fmpq(0)] * n; vec_u = [fmpq(0)] * n
        if n0 > 1: vec_t[1] = fmpq(1)
        else: vec_t[0] = -fc[0] / lc
        vec_u[n0] = fmpq(1)
        ct = Pi * fmpq_mat(n, 1, vec_t); cu = Pi * fmpq_mat(n, 1, vec_u)
        tp = fmpq_poly([ct[i, 0] for i in range(n)]); up = fmpq_poly([cu[i, 0] for i in range(n)])
        results_list = []
        for h, mult in chi.factor()[1]:
            h = fmpq_poly(h); h = h / h.leading_coefficient()
            if mult != 1: raise RuntimeError('non-primitive element')
            th = tp % h; uh = up % h
            Kp = X.NumberField(h)
            def lift_elem(p, th=th, h=h):
                v = fmpq_poly([0])
                for a in reversed(list(p.coeffs())): v = (v * th + a) % h
                return v
            assert lift_elem(f).is_zero()
            assert ((uh * uh + lift_elem(q1) * uh + lift_elem(q0)) % h).is_zero()
            results_list.append((Kp, lift_elem, uh))
        return results_list
    raise RuntimeError('no primitive element')

def spokes_from_coords(K, D, e, f):
    """the spokes from the point x = p_0 + e (p_1 - p_0) + f (p_2 - p_0) to all the anchors."""
    m = len(D)
    U, V, Z = D[0][1], D[0][2], D[1][2]; W = U + V - Z
    n2 = (K.m(U, K.m(e, e)) + K.m(V, K.m(f, f)) + K.m(W, K.m(e, f))) % K.f
    sp = []
    for i in range(m):
        Ai = D[0][i] + U - D[1][i]; Bi = D[0][i] + V - D[2][i]
        sp.append((n2 - K.m(e, Ai) - K.m(f, Bi) + D[0][i]) % K.f)
    return sp

def good_point(K, D, L, sp, b):
    """nonzero spokes, at most b new colours, not collinear with any two anchors."""
    m = len(D); Lk = {K.elem_key(x) for x in L}
    if any(v.is_zero() for v in sp): return False
    if len({K.elem_key(v) for v in sp} - Lk) > b: return False
    for g in range(m):
        for h in range(g + 1, m):
            if X.Heron(K, sp[g], sp[h], D[g][h]).is_zero(): return False
    return True

def bisector(K, D, g, h):
    """(alpha, beta, gamma): alpha e + beta f = gamma, the locus of points equidistant from the anchors g and h."""
    U, V = D[0][1], D[0][2]
    A = lambda i: D[0][i] + U - D[1][i]
    B = lambda i: D[0][i] + V - D[2][i]
    return ((A(h) - A(g)) % K.f, (B(h) - B(g)) % K.f, (D[0][h] - D[0][g]) % K.f)

def process_pattern(idx, word, out):
    comp = []
    R.solve_pattern(word, None, comp)
    q = max(int(c) for c in word) + 1
    m = 7
    for ci, (f, L, real) in enumerate(comp):
        K = X.NumberField(f)
        D = X.table_from_component(word, L)
        if q == 3:
            keeps_colors = all(len({K.elem_key(D[i][j]) for i in range(m) for j in range(i + 1, m) if v not in (i, j)}) == 3 for v in range(m))
            c0 = X.candidates(K, D, L, 0, 3)
            c1 = X.candidates(K, D, L, 1, 5)          # budget 4 (order 10)
            out.write(f"{idx} comp={ci} q=3 fdegree={f.degree()} real={int(real)} any_deletion_keeps_3_colors={keeps_colors} points_old_only={len(c0)} points_at_budget_4={len(c1)}\n")
            continue
        b = 7 - q
        # type 1
        C1 = X.candidates(K, D, L, b, m)
        key_set = {tuple(K.elem_key(v) for v in sp) for sp in C1}
        old_count = sum(1 for sp in C1 if all(K.elem_key(v) in {K.elem_key(x) for x in L} for v in sp))
        # type 2: intersections of distinct perpendicular bisectors
        per = list(itertools.combinations(range(m), 2))
        med = [bisector(K, D, g, h) for g, h in per]
        C2 = []
        axes = {}          # common axes: canonical key -> (line, list of pairs)
        for a in range(len(per)):
            for c in range(a + 1, len(per)):
                (a1, b1, g1), (a2, b2, g2) = med[a], med[c]
                det = (K.m(a1, b2) - K.m(a2, b1)) % K.f
                if det.is_zero():
                    # parallel or identical
                    if ((K.m(a1, g2) - K.m(a2, g1)) % K.f).is_zero() and ((K.m(b1, g2) - K.m(b2, g1)) % K.f).is_zero():
                        if not (set(per[a]) & set(per[c])):
                            axes.setdefault(a, (med[a], set()))[1].update([per[a], per[c]])
                    continue
                di = K.inv(det)
                e = K.m((K.m(g1, b2) - K.m(g2, b1)) % K.f, di); ff = K.m((K.m(a1, g2) - K.m(a2, g1)) % K.f, di)
                sp = spokes_from_coords(K, D, e, ff)
                ch = tuple(K.elem_key(v) for v in sp)
                if ch in key_set: continue
                if good_point(K, D, L, sp, b): key_set.add(ch); C2.append(sp)
        all_points = C1 + C2
        tab_list = X.subsets(K, D, L, all_points, 5, 7)
        # type 3: common axes of two disjoint pairs + one old spoke
        nq = 0; n3 = 0; tab3 = 0
        U, V, Z = D[0][1], D[0][2], D[1][2]; W = U + V - Z
        visited_axes = []
        for a, ((al, be, ga), pairs) in axes.items():
            # only once for each line
            if any(((K.m(al, b2) - K.m(a2, be)) % K.f).is_zero() and ((K.m(al, g2) - K.m(a2, ga)) % K.f).is_zero() and ((K.m(be, g2) - K.m(b2, ga)) % K.f).is_zero() for (a2, b2, g2) in visited_axes): continue
            visited_axes.append((al, be, ga))
            # point on the line and direction: (e, f) = (e0, f0) + u (-be, al)
            if not al.is_zero(): e0 = K.m(ga, K.inv(al)); f0 = fmpq_poly([0])
            else: e0 = fmpq_poly([0]); f0 = K.m(ga, K.inv(be))
            ve = (-be) % K.f; vf = al
            # norm(u) = c2 u^2 + c1 u + c0n
            c2 = (K.m(U, K.m(ve, ve)) + K.m(V, K.m(vf, vf)) + K.m(W, K.m(ve, vf))) % K.f
            c1 = (2 * K.m(U, K.m(e0, ve)) + 2 * K.m(V, K.m(f0, vf)) + K.m(W, K.m(e0, vf) + K.m(f0, ve))) % K.f
            c0n = (K.m(U, K.m(e0, e0)) + K.m(V, K.m(f0, f0)) + K.m(W, K.m(e0, f0))) % K.f
            assert not c2.is_zero()
            c2i = K.inv(c2)
            for h in range(m):
                Ah = D[0][h] + U - D[1][h]; Bh = D[0][h] + V - D[2][h]
                # d_h(u) = norm(u) - e A_h - f B_h + D_0h
                l1 = (c1 - K.m(ve, Ah) - K.m(vf, Bh)) % K.f
                l0 = (c0n - K.m(e0, Ah) - K.m(f0, Bh) + D[0][h]) % K.f
                for col in L:
                    q1 = K.m(l1, c2i); q0 = K.m((l0 - col) % K.f, c2i)
                    nq += 1
                    for Kp, lift_elem, uh in quadratic_extensions(K, q1, q0):
                        Dp = [[lift_elem(x) for x in row] for row in D]; Lp = [lift_elem(x) for x in L]
                        e = (lift_elem(e0) + Kp.m(uh, lift_elem(ve))) % Kp.f; ff = (lift_elem(f0) + Kp.m(uh, lift_elem(vf))) % Kp.f
                        sp = spokes_from_coords(Kp, Dp, e, ff)
                        if not good_point(Kp, Dp, Lp, sp, b): continue
                        n3 += 1
                        # the table with 8 anchors
                        D8 = [row[:] + [sp[i]] for i, row in enumerate(Dp)] + [sp[:] + [fmpq_poly([0])]]
                        L8 = X.table_colors(Kp, D8)
                        b8 = 7 - len(L8)
                        c8 = X.candidates(Kp, D8, L8, b8, min(8, 2 * b8 + 3))
                        t8 = X.subsets(Kp, D8, L8, c8, 4, 7) if len(c8) >= 4 else []
                        tab3 += len(t8)
                        for T in t8:
                            out.write(f"  T {idx} {ci} type3 h={list(Kp.f.coeffs())} words_by_id={''.join(format(x, 'x') for x in X.word_of(Kp, T))} final(colors,cand10,cand7,subsets4,cand6,pairs)={X.final_checks(Kp, T)}\n")
        out.write(f"{idx} comp={ci} q={q} fdegree={f.degree()} real={int(real)} type1={len(C1)} (old_only={old_count}) type2={len(C2)} subsets5_old_field={len(tab_list)} axes={len(visited_axes)} quadratic_equations={nq} points_type3={n3} tables12_with_type3={tab3}\n")
        for T in tab_list:
            out.write(f"  T {idx} {ci} type12 f={list(f.coeffs())} words_by_id={''.join(format(x, 'x') for x in X.word_of(K, T))} final(colors,cand10,cand7,subsets4,cand6,pairs)={X.final_checks(K, T)}\n")
        out.flush()

if __name__ == '__main__':
    R.configure(7)
    with open(sys.argv[1], 'w') as out:
        for l in open('results/dyadic/t7_catalog.txt'):
            p = l.split()
            if p[2] not in ('ours:finitely_many', 'ours:excluded'): continue
            if max(int(c) for c in p[1]) + 1 <= 4: process_pattern(int(p[0]), p[1], out)
