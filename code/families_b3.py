r"""The one-parameter families for which exactly 3 new colours are allowed (case I of the proposition on seeds, q = 5: S of
type (14, 8), hence 7 points to add at budget 8). Independent route, without the maximality argument.

A new point x (valid at a value t0 of the parameter) is of one of the types:
  1. three old spokes on a triangle of anchors or three equal spokes (circumcentre);
  2. intersection of two distinct perpendicular bisectors of pairs of anchors;
  A. otherwise it has at most two old spokes and no equal triple, hence 5 or 6 new spokes in exactly 3 colours, each at most
     twice: two disjoint pairs of anchors with the same perpendicular bisector. x lies on an AXIS (common bisector of two
     disjoint pairs). Since S has no three collinear points, an axis with u anchors on it contains at most 2 - u new points.
So at a value t0 the number of points of type 1 or 2 in S \ K is at least 7 - cap(t0), cap = sum of the axis capacities.
The program computes, over Q(t): the generic points of types 1 and 2, the generic axes and their capacity; then the finite
set of special values of t (outside which the points of type 1/2 and the axes are exactly the generic ones, with the generic
colour pattern). At each special value that can have enough points it does the exhaustive search on the fixed table
(code/extend_b3.py). Outside them a generic set of 7 - cap determined points is required.
usage: families_b3.py out_path indices [analyze]
"""
import sys, itertools, collections, time
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
import extend12_small as M
import extend_b3 as EB
import sieve2 as S2
import families7 as F7
import extend12_fam as XF
from extend12_fam import Frac, RatFuncField, irreducible_factors
from flint import fmpq, fmpq_poly

def analyze(idx, word, L, out, how_many=7, budget=8, budget2=9, search=True):
    t0 = time.time()
    q = len(L); b = budget - q; m = 7
    assert b == 3
    zero = fmpq_poly([0])
    D = [[zero] * m for _ in range(m)]
    for (i, j), ch in zip(itertools.combinations(range(m), 2), word): D[i][j] = D[j][i] = L[int(ch)]
    invalid_polys = set()
    def mark_invalid(p):
        assert not p.is_zero()
        for g in irreducible_factors(p): invalid_polys.add(str(g))
    for i in range(q):
        mark_invalid(L[i])
        for j in range(i + 1, q): mark_invalid(L[i] - L[j])
    for i, j, k in itertools.combinations(range(m), 3):
        w = D[i][j] + D[i][k] - D[j][k]
        mark_invalid(4 * D[i][j] * D[i][k] - w * w)
    rad = {}; desc = collections.defaultdict(set); new_axis_events = collections.defaultdict(set)
    cache = {}
    def roots(p):
        ks = str(p)
        if ks not in cache: cache[ks] = [g for g in irreducible_factors(p) if str(g) not in invalid_polys]
        return cache[ks]
    def add_item(p, d):
        for g in roots(p):
            rad[str(g)] = g
            if d is not None: desc[str(g)].add(d)
    KF = RatFuncField()
    DF = [[Frac(x) for x in row] for row in D]; LF = [Frac(x) for x in L]
    LFk = {KF.elem_key(x) for x in LF}
    gen = {}          # determined generic points: key -> spokes (Frac)
    # ---- type 1
    for i, j, k in itertools.combinations(range(m), 3):
        U, V, Z = D[i][j], D[i][k], D[j][k]
        W = U + V - Z; H = 4 * U * V - W * W
        variants = [('c', i, j, k, -1, -1, -1)]
        for ia in range(q):
            a = L[ia]
            for iy in range(q):
                A = U + a - L[iy]
                for iz in range(q):
                    Bv = V + a - L[iz]
                    E = V * A * A + U * Bv * Bv - W * A * Bv - H * a
                    d = ('s', i, j, k, ia, iy, iz)
                    if not E.is_zero(): add_item(E, d)
                    else: variants.append(d)
        for d in variants:
            kind_tag = d[0]
            if kind_tag == 'c': A, Bv = U, V
            else: a = L[d[4]]; A = U + a - L[d[5]]; Bv = V + a - L[d[6]]
            e_n = 2 * V * A - W * Bv; f_n = 2 * U * Bv - W * A
            Nh = []
            for h in range(m):
                base_h = (U * V * Z + D[i][h] * H) if kind_tag == 'c' else (a + D[i][h]) * H
                Nh.append(base_h - e_n * (U + D[i][h] - D[j][h]) - f_n * (V + D[i][h] - D[k][h]))
            if any(n.is_zero() for n in Nh): continue
            new_ones = []
            for n in Nh:
                if any((n - Lj * H).is_zero() for Lj in L): continue
                if not any((n - x).is_zero() for x in new_ones): new_ones.append(n)
            if len(new_ones) > b:
                for x, y2 in itertools.combinations(new_ones, 2): add_item(x - y2, d)
                for x in new_ones:
                    for Lj in L: add_item(x - Lj * H, d)
                continue
            sp = [Frac(n, H) for n in Nh]
            if any(X.Heron(KF, sp[g1], sp[h1], DF[g1][h1]).is_zero() for g1 in range(m) for h1 in range(g1 + 1, m)): continue
            gen.setdefault(tuple(KF.elem_key(v) for v in sp), (sp, d))
    n1 = len(gen)
    # ---- perpendicular bisectors, type 2, axes
    U0, V0 = D[0][1], D[0][2]
    Ai = [D[0][i] + U0 - D[1][i] for i in range(m)]; Bi = [D[0][i] + V0 - D[2][i] for i in range(m)]
    per = list(itertools.combinations(range(m), 2))
    med = [(Ai[h] - Ai[g], Bi[h] - Bi[g], D[0][h] - D[0][g]) for g, h in per]
    generic_axes = []       # (line, set of pairs)
    for a in range(len(per)):
        for c in range(a + 1, len(per)):
            (a1, b1, g1), (a2, b2, g2) = med[a], med[c]
            det = a1 * b2 - a2 * b1; m2 = a1 * g2 - a2 * g1; m3 = b1 * g2 - b2 * g1
            disj = not (set(per[a]) & set(per[c]))
            if det.is_zero() and m2.is_zero() and m3.is_zero():
                assert disj
                for ax in generic_axes:
                    if a in ax[1] or c in ax[1]: ax[1].update([a, c]); break
                else: generic_axes.append((med[a], {a, c}))
                continue
            if disj:
                nonzero_list = [p for p in (det, m2, m3) if not p.is_zero()]
                gg = nonzero_list[0]
                for p in nonzero_list[1:]: gg = gg.gcd(p)
                for g in roots(gg):
                    rad[str(g)] = g; new_axis_events[str(g)].add(a)
            if det.is_zero(): continue
            di = Frac(fmpq_poly([1]), det)
            e = Frac(g1 * b2 - g2 * b1) * di; f = Frac(a1 * g2 - a2 * g1) * di
            sp = M.spokes_from_coords(KF, DF, e, f)
            if any(v.is_zero() for v in sp): continue
            ch = tuple(KF.elem_key(v) for v in sp)
            if ch in gen: continue
            new_ones = {}
            for v in sp:
                kk = KF.elem_key(v)
                if kk not in LFk: new_ones[kk] = v
            if len(new_ones) > b:
                d = ('m', a, c)
                vn = list(new_ones.values())
                for x, y2 in itertools.combinations(vn, 2): add_item((x - y2).n, d)
                for x in vn:
                    for Lj in LF: add_item((x - Lj).n, d)
                continue
            if any(X.Heron(KF, sp[g1_], sp[h1], DF[g1_][h1]).is_zero() for g1_ in range(m) for h1 in range(g1_ + 1, m)): continue
            gen[ch] = (sp, ('m', a, c))
    n2 = len(gen) - n1
    # ---- type 2': on an axis with exactly two pairs, a point which is not of type 1 or 2 has new spokes (2,2,1) and two
    #      old spokes c, c' to two of the three unpaired anchors h, h'; it lies on the line d_h - d_h' = c - c'.
    #      If this line does not coincide with the axis, the point is their intersection (determined). If it coincides
    #      generically with the axis, the axis keeps its capacity; if it coincides only at a special value, the value is recorded.
    axis_cap = [False] * len(generic_axes)
    for na, ((al, be, ga), prs) in enumerate(generic_axes):
        if len(prs) != 2: continue
        unpaired = set()
        for pi in prs: unpaired.update(per[pi])
        free_cols = [i for i in range(m) if i not in unpaired]
        for h, h2 in itertools.combinations(free_cols, 2):
            for ic in range(q):
                for ic2 in range(q):
                    ad = Ai[h2] - Ai[h]; bd = Bi[h2] - Bi[h]; gd = D[0][h2] - D[0][h] + L[ic] - L[ic2]
                    det = al * bd - ad * be; m2 = al * gd - ad * ga; m3 = be * gd - bd * ga
                    if det.is_zero() and m2.is_zero() and m3.is_zero():
                        axis_cap[na] = True; continue
                    nonzero_list = [p for p in (det, m2, m3) if not p.is_zero()]
                    gg = nonzero_list[0]
                    for p in nonzero_list[1:]: gg = gg.gcd(p)
                    for g in roots(gg):
                        rad[str(g)] = g; new_axis_events[str(g)].add(('d', na))
                    if det.is_zero(): continue
                    di = Frac(fmpq_poly([1]), det)
                    e = Frac(ga * bd - gd * be) * di; f = Frac(al * gd - ad * ga) * di
                    sp = M.spokes_from_coords(KF, DF, e, f)
                    d = ('x', na, h, h2, ic, ic2)
                    r0 = sp[h] - LF[ic]
                    if not r0.is_zero():
                        add_item(r0.n, d); continue
                    if any(v.is_zero() for v in sp): continue
                    ch = tuple(KF.elem_key(v) for v in sp)
                    if ch in gen: continue
                    new_ones = {}
                    for v in sp:
                        kk = KF.elem_key(v)
                        if kk not in LFk: new_ones[kk] = v
                    if len(new_ones) > b:
                        vn = list(new_ones.values())
                        for x, y2 in itertools.combinations(vn, 2): add_item((x - y2).n, d)
                        for x in vn:
                            for Lj in LF: add_item((x - Lj).n, d)
                        continue
                    if any(X.Heron(KF, sp[g1_], sp[h1], DF[g1_][h1]).is_zero() for g1_ in range(m) for h1 in range(g1_ + 1, m)): continue
                    gen[ch] = (sp, d)
    n2p = len(gen) - n1 - n2
    # ---- capacity: the axes with at least three pairs and the axes with two pairs on which a difference line coincides generically
    coord = [X.coords_of(KF, DF, [DF[i][0], DF[i][1], DF[i][2]]) for i in range(m)]
    cap = 0; raw_cap = 0; axes_text = []
    for na, ((al, be, ga), prs) in enumerate(generic_axes):
        u = sum(1 for i in range(m) if (Frac(al) * coord[i][0] + Frac(be) * coord[i][1] - Frac(ga)).is_zero())
        counts_flag = len(prs) >= 3 or axis_cap[na]
        raw_cap += max(0, 2 - u)
        if counts_flag: cap += max(0, 2 - u)
        axes_text.append(f"{len(prs)}per/u={u}{'' if counts_flag else '/determined'}")
    gen_list = [v[0] for v in gen.values()]; gen_descs = [v[1] for v in gen.values()]; num_gen = len(gen_list)
    needed = how_many - cap
    gen_subsets = None
    if needed <= 0:
        gen_subsets = 'CAPACITATE>=HOW_MANY'
    elif num_gen >= needed:
        # coincidences between the generic values (so that outside the roots the colour pattern is the generic one)
        Ug, Vg, Zg = DF[0][1], DF[0][2], DF[1][2]; Wg = Ug + Vg - Zg
        co = [X.coords_of(KF, DF, sp) for sp in gen_list]
        value_map = {}
        for x in LF: value_map[KF.elem_key(x)] = x
        for sp in gen_list:
            for x in sp: value_map[KF.elem_key(x)] = x
        for x in range(num_gen):
            for y in range(x + 1, num_gen):
                de = co[x][0] - co[y][0]; df = co[x][1] - co[y][1]
                dd = Ug * (de * de) + Vg * (df * df) + Wg * (de * df)
                value_map[KF.elem_key(dd)] = dd
        vl = list(value_map.values())
        for x, y in itertools.combinations(vl, 2):
            diff_val = x - y
            if not diff_val.is_zero(): add_item(diff_val.n, None)
        gen_subsets = len(X.subsets(KF, DF, LF, gen_list, needed, budget))
    # ---- the special values. At a root g: the valid determined points (specialised generic ones + the descriptions which
    #      vanish at g) and the capacity at most cap + 2 * (number of new axes or coincidences at g). If there is no
    #      set of 7 - capacity determined points compatible at the budget, the root is excluded; otherwise exhaustive search.
    def point_at(K, Dg, Lg, Lk, d):
        if d[0] in ('s', 'c'): return S2.point_from_desc(K, Dg, Lg, Lk, b, d)
        if d[0] == 'm':
            (a1, b1, g1), (a2, b2, g2) = [tuple(x % K.f for x in med[d[1]]), tuple(x % K.f for x in med[d[2]])]
        else:
            _, na, h, h2, ic, ic2 = d
            a1, b1, g1 = [x % K.f for x in generic_axes[na][0]]
            a2 = (Ai[h2] - Ai[h]) % K.f; b2 = (Bi[h2] - Bi[h]) % K.f; g2 = (D[0][h2] - D[0][h] + L[ic] - L[ic2]) % K.f
        det = (K.m(a1, b2) - K.m(a2, b1)) % K.f
        if det.is_zero(): return None
        di = K.inv(det)
        e = K.m((K.m(g1, b2) - K.m(g2, b1)) % K.f, di); f = K.m((K.m(a1, g2) - K.m(a2, g1)) % K.f, di)
        sp = M.spokes_from_coords(K, Dg, e, f)
        if d[0] == 'x' and not ((sp[d[2]] - Lg[d[4]]) % K.f).is_zero(): return None
        return sp if M.good_point(K, Dg, Lg, sp, b) else None
    ncl = 0; num_tables = 0; num_untested = 0
    for k, g in rad.items():
        K = X.NumberField(g)
        Lg = [x % g for x in L]; Dg = [[x % g for x in row] for row in D]
        Lk = {K.elem_key(x) for x in Lg}
        need_here = how_many - cap - 2 * len(new_axis_events[k])
        is_complete = need_here <= 0
        if not is_complete:
            pts = {}
            for d in list(desc[k]) + gen_descs:
                sp = point_at(K, Dg, Lg, Lk, d)
                if sp is not None: pts[tuple(K.elem_key(v) for v in sp)] = sp
            if len(pts) < need_here: continue
            if not X.subsets(K, Dg, Lg, list(pts.values()), need_here, budget): continue
        else: num_untested += 1
        ncl += 1
        if not search: continue
        txt, ext = EB.search(K, Dg, Lg, how_many, budget, budget2)
        if ext:
            num_tables += len(ext)
            out.write(f"  R {idx} g={list(g.coeffs())} fdegree={g.degree()} needed={need_here} {txt}\n"); out.flush()
    out.write(f"{idx} q={q} type1_generic={n1} type2_generic={n2} type2prime_generic={n2p} generic_axes_count={len(generic_axes)}[{','.join(axes_text)}] capacity={cap} needed={needed} generic_subsets={gen_subsets} roots={len(rad)} roots_fully_searched={ncl} (of which without test: {num_untested}) table_list={num_tables} sec={time.time() - t0:.0f}\n"); out.flush()

if __name__ == '__main__':
    R.configure(7)
    out_path = sys.argv[1]
    only_ids = [int(v) for v in sys.argv[2].split(',')]
    search = not (len(sys.argv) > 3 and sys.argv[3] == 'analyze')
    w = {int(l.split()[0]): l.split()[1] for l in open('results/dyadic/t7_catalog.txt')}
    with open(out_path, 'w') as out:
        for idx in only_ids:
            fam = F7.family(w[idx])
            analyze(idx, w[idx], [-c for c in fam['colors']], out, search=search)
