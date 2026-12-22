"""Sieve for the one-parameter families, fast and general version (any number of points to add and any budget
with 7 >= 2b + 3). The same logic as code/extend12_fam.py and code/extend12_famK.py, with a single change:
at a root g of the parameter the whole enumeration of candidates is no longer redone; instead we compute directly the points given by
the descriptions that vanish at g and by the generic candidates. It is complete: every point valid at g has a description
(triangle + three old spokes, or circle centre) with E_d(g) = 0; if E_d is not identically zero, the description is recorded at g;
if E_d = 0 identically and the point does not fit generically in the budget, g is a root of a difference of colours of the description;
otherwise the point is a generic candidate.
usage: sieve2.py out_path how_many budget next_budget indices
   (e.g.: 5 7 10 for the 12-point theorem; 7 8 9 for case I of the proposition on seeds)
"""
import sys, itertools, collections, time
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
import families7 as F7
import extend12_fam as XF
import extend12_famK as FK
from flint import fmpq, fmpq_poly

def point_from_desc(K, D, L, Lk, b, d):
    """the spokes of the point given by description d over the field K, or None if it is not valid (consistency, zero spoke,
    too many new colours, collinear with two anchors)."""
    kind_tag, i, j, k, ia, iy, iz = d
    m = len(D)
    U, V, Z = D[i][j], D[i][k], D[j][k]; W = U + V - Z
    H = (4 * K.m(U, V) - K.m(W, W)) % K.f
    Hi = K.inv(H)
    if kind_tag == 'c':
        A, Bv = U, V; a = K.m(K.m(K.m(U, V), Z), Hi)
    else:
        a, y, z = L[ia], L[iy], L[iz]; A = U + a - y; Bv = V + a - z
        if not ((K.m(V, K.m(A, A)) + K.m(U, K.m(Bv, Bv)) - K.m(K.m(W, A), Bv) - K.m(H, a)) % K.f).is_zero(): return None
    e = K.m(2 * K.m(V, A) - K.m(W, Bv), Hi); f = K.m(2 * K.m(U, Bv) - K.m(W, A), Hi)
    sp = []; new_ones = set()
    for h in range(m):
        v = a if h == i else (a + D[i][h] - K.m(e, U + D[i][h] - D[j][h]) - K.m(f, V + D[i][h] - D[k][h])) % K.f
        if v.is_zero(): return None
        c = K.elem_key(v)
        if c not in Lk:
            new_ones.add(c)
            if len(new_ones) > b: return None
        sp.append(v % K.f)
    for g in range(m):
        for h in range(g + 1, m):
            if X.Heron(K, sp[g], sp[h], D[g][h]).is_zero(): return None
    return sp

def sieve(basis_obj, idx, word, L, out, how_many, budget, budget2):
    m = 7
    zero = basis_obj.lift_poly(fmpq_poly([0]))
    D = [[zero] * m for _ in range(m)]
    for (i, j), ch in zip(itertools.combinations(range(m), 2), word): D[i][j] = D[j][i] = L[int(ch)]
    sieve_table(basis_obj, idx, D, L, out, how_many, budget, budget2)

def sieve_table(basis_obj, idx, D, L, out, how_many, budget, budget2):
    """the same sieve for an arbitrary table D (m x m, polynomials in the parameter) with the list of distinct colours L."""
    t0 = time.time()
    q = len(L); b = budget - q; m = len(D); prefix = min(m, 2 * b + 3)
    assert m >= 2 * b + 3
    invalid_polys = set()
    def mark_invalid(p):
        assert not p.is_zero()
        for k, K, pr in basis_obj.roots(p): invalid_polys.add(k)
    for i in range(q):
        mark_invalid(L[i])
        for j in range(i + 1, q): mark_invalid(L[i] - L[j])
    for i, j, k in itertools.combinations(range(m), 3):
        w = D[i][j] + D[i][k] - D[j][k]
        mark_invalid(4 * D[i][j] * D[i][k] - w * w)
    rad = {}; desc = collections.defaultdict(set)
    cache = {}
    def add_item(p, d):
        ks = str(p) if not isinstance(p, FK.PolK) else None
        lst = cache.get(ks) if ks is not None else None
        if lst is None:
            lst = [(k, K, pr) for k, K, pr in basis_obj.roots(p) if k not in invalid_polys]
            if ks is not None: cache[ks] = lst
        for k, K, pr in lst:
            rad[k] = (K, pr)
            if d is not None: desc[k].add(d)
    gen = []          # generic candidates: (H, [N_h], description)
    nd = 0
    for i, j, k in itertools.combinations(range(m), 3):
        U, V, Z = D[i][j], D[i][k], D[j][k]
        W = U + V - Z; H = 4 * U * V - W * W
        variants = [('c', i, j, k, -1, -1, -1)]
        if k < prefix:
            for ia in range(q):
                a = L[ia]
                for iy in range(q):
                    A = U + a - L[iy]
                    for iz in range(q):
                        Bv = V + a - L[iz]
                        E = V * A * A + U * Bv * Bv - W * A * Bv - H * a
                        d = ('s', i, j, k, ia, iy, iz); nd += 1
                        if not E.is_zero(): add_item(E, d)
                        else: variants.append(d)
        for d in variants:
            kind_tag = d[0]
            if kind_tag == 'c': nd += 1; A, Bv = U, V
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
            col = False
            for g1 in range(m):
                for h1 in range(g1 + 1, m):
                    s1 = Nh[g1] + Nh[h1] - D[g1][h1] * H
                    if (4 * Nh[g1] * Nh[h1] - s1 * s1).is_zero(): col = True; break
                if col: break
            if col: continue
            if not any(all((Nh[h] * H2 - N2[h] * H).is_zero() for h in range(m)) for H2, N2, _ in gen): gen.append((H, Nh, d))
    num_gen = len(gen)
    num_gen_subsets = None
    if num_gen >= how_many:
        # sets formed only of generic candidates: generically, and at the values where two generically distinct colours coincide
        Fr, KF = (XF.Frac, XF.RatFuncField()) if isinstance(basis_obj, FK.BaseQ) else (FK.FracK, FK.RatFuncFieldK())
        DF = [[Fr(x) for x in row] for row in D]; LF = [Fr(x) for x in L]
        genF = [[Fr(n, H) for n in Nh] for H, Nh, _ in gen]
        Ug, Vg, Zg = DF[0][1], DF[0][2], DF[1][2]; Wg = Ug + Vg - Zg
        co = [X.coords_of(KF, DF, sp) for sp in genF]
        value_map = {}
        for x in LF: value_map[KF.elem_key(x)] = x
        for sp in genF:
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
        num_gen_subsets = len(X.subsets(KF, DF, LF, genF, how_many, budget))
    gen_descs = [d for _, _, d in gen]
    num_searched = 0; num_tables = 0; num_comp_with_tables = 0; max_points_seen = 0
    line_set = []
    for k, (K, pr) in rad.items():
        if num_gen + len(desc[k]) < how_many: continue
        Lg = [pr(x) for x in L]
        Dg = [[pr(x) for x in row] for row in D]
        Lk = {K.elem_key(x) for x in Lg}
        pts = {}
        for d in list(desc[k]) + gen_descs:
            sp = point_from_desc(K, Dg, Lg, Lk, b, d)
            if sp is not None: pts[tuple(K.elem_key(v) for v in sp)] = sp
        max_points_seen = max(max_points_seen, len(pts))
        if len(pts) < how_many: continue
        num_searched += 1
        cand = list(pts.values())
        table_list = X.subsets(K, Dg, Lg, cand, how_many, budget)
        if not table_list: continue
        num_comp_with_tables += 1; num_tables += len(table_list)
        ext = []
        for T in table_list:
            LT = X.table_colors(K, T); b2 = budget2 - len(LT)
            c1 = X.candidates(K, T, LT, b2, min(len(T), 2 * b2 + 3))
            ext.append((len(LT), len(c1)))
        line_set.append(f"  R {idx} elem_key={k.split('#')[0].replace(' ', '')} fdegree={K.f.degree()} point_list={len(cand)} table_list={len(table_list)} ext(colors,candidates)=" + ','.join(f"{a}:{c}" for a, c in ext))
    out.write(f"{idx} q={q} b={b} generic_count={num_gen} generic_subsets={num_gen_subsets} descriptions={nd} roots={len(rad)} roots_with_enough_points={num_searched} max_points={max_points_seen} components_with_tables={num_comp_with_tables} table_list={num_tables} sec={time.time() - t0:.0f}\n")
    for l in line_set: out.write(l + "\n")
    out.flush()

if __name__ == '__main__':
    R.configure(7)
    out_path, how_many, budget, budget2 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    only_ids = [int(v) for v in sys.argv[5].split(',')]
    w = {int(l.split()[0]): l.split()[1] for l in open('results/dyadic/t7_catalog.txt')}
    with open(out_path, 'w') as out:
        for idx in only_ids:
            fk = FK.family_K(idx)
            if fk is not None:
                mm, L = fk
                assert F7.minors_vanish(w[idx], L)
                sieve(FK.BaseK(), idx, w[idx], L, out, how_many, budget, budget2)
            else:
                fam = F7.family(w[idx])
                L = [-c for c in fam['colors']] if fam is not None else F7.special_family(idx)
                sieve(FK.BaseQ(), idx, w[idx], L, out, how_many, budget, budget2)
