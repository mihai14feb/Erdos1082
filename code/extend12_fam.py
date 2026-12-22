"""Sieve for the one-parameter families (Zhou's note "Finite", "Specializations of a one-parameter list" and
"Twelve points with at most seven distances"), rewritten INDEPENDENTLY.

Family: the colours are polynomials L_j(t) in Q[t] (code/families7.py). Total budget 7 colours, b = 7 - q new colours, 5 points to add.
 1. Generic candidates (valid for every t): the same enumeration as for the fixed tables, but over the field Q(t).
 2. The special values of t: for each description d (anchor triangle + three old spokes, or circle centre):
      - if the consistency equation E_d(t) is not identically zero, its roots;
      - if E_d = 0 identically but the point does not fit generically in the budget, the roots of the differences between the new spokes and between
        them and the old colours (only there can the number of new colours drop).
    At a root g(t) the number of possible points is at most (generic candidates) + (special descriptions vanishing on g).
    If this number is >= 5, the full search is run on the fixed table over Q[t]/(g).
 3. If there are at least 5 generic candidates, the generic sets are enumerated as well (and flagged).
usage: extend12_fam.py out_path [indices]
"""
import sys, itertools, collections
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
import families7 as F7
from flint import fmpq, fmpq_poly

class Frac:
    """rational function over Q, in canonical form (monic denominator, reduced fraction)."""
    __slots__ = ('n', 'd')
    def __init__(s, n, d=None):
        if d is None:
            s.n = n; s.d = fmpq_poly([1]); return
        g = n.gcd(d)
        if not g.is_one(): n = n // g; d = d // g
        lc = d.leading_coefficient()
        if lc != 1: n = n / lc; d = d / lc
        s.n = n; s.d = d
    @staticmethod
    def co(x):
        if isinstance(x, Frac): return x
        if isinstance(x, fmpq_poly): return Frac(x)
        return Frac(fmpq_poly([x]))
    def __add__(s, o):
        o = Frac.co(o)
        if s.d == o.d: return Frac(s.n + o.n, s.d)
        return Frac(s.n * o.d + o.n * s.d, s.d * o.d)
    __radd__ = __add__
    def __neg__(s): return Frac(-s.n, s.d)
    def __sub__(s, o): return s + (-Frac.co(o))
    def __rsub__(s, o): return Frac.co(o) + (-s)
    def __mul__(s, o):
        o = Frac.co(o); return Frac(s.n * o.n, s.d * o.d)
    __rmul__ = __mul__
    def __mod__(s, o): return s
    def is_zero(s): return s.n.is_zero()
    def is_one(s): return s.n.is_one() and s.d.is_one()

class RatFuncField:
    f = None
    def m(s, a, b): return Frac.co(a) * Frac.co(b)
    def inv(s, a):
        a = Frac.co(a); assert not a.is_zero()
        return Frac(a.d, a.n)
    def elem_key(s, a):
        a = Frac.co(a); return str(a.n) + '|' + str(a.d)

def irreducible_factors(p):
    """the monic irreducible factors of a nonzero polynomial in Q[t] (as fmpq_poly), without multiplicities."""
    if p.degree() <= 0: return []
    return [fmpq_poly(f) / fmpq_poly(f).leading_coefficient() for f, _ in p.factor()[1]]

def poly_table(word, L):
    M = 7
    D = [[fmpq_poly([0])] * M for _ in range(M)]
    for (i, j), ch in zip(itertools.combinations(range(M), 2), word):
        D[i][j] = D[j][i] = L[int(ch)]
    return D

def sieve(idx, word, L, out, how_many=5, budget=7, on_table=None):
    q = len(L); b = budget - q; m = 7; prefix = 2 * b + 3
    D = poly_table(word, L)
    zero = fmpq_poly([0])
    # the polynomials that make the seed invalid: colours, differences, areas
    invalid_polys = []
    for i in range(q):
        invalid_polys.append(L[i])
        for j in range(i + 1, q): invalid_polys.append(L[i] - L[j])
    for i, j, k in itertools.combinations(range(m), 3):
        w = D[i][j] + D[i][k] - D[j][k]
        invalid_polys.append(4 * D[i][j] * D[i][k] - w * w)
    assert all(not p.is_zero() for p in invalid_polys)
    invalid_factors = {}
    for p in invalid_polys:
        for g in irreducible_factors(p): invalid_factors[str(g)] = g
    # 1. the generic candidates
    KF = RatFuncField()
    DF = [[Frac(x) for x in row] for row in D]; LF = [Frac(x) for x in L]
    gen = X.candidates(KF, DF, LF, b, prefix)
    num_gen = len(gen)
    # 2. the special values
    rad = {}; desc = collections.defaultdict(set)
    def add_item(p, d):
        for g in irreducible_factors(p):
            k = str(g)
            if k in invalid_factors: continue
            rad[k] = g
            if d is not None: desc[k].add(d)
    nd = 0
    for i, j, k in itertools.combinations(range(m), 3):
        U, V, Z = D[i][j], D[i][k], D[j][k]
        W = U + V - Z; H = 4 * U * V - W * W
        variants = [('c', None, U, V, None)]        # the centre of the circle: a = UVZ/H, A = U, B = V
        if k < prefix:
            for a in L:
                for y in L:
                    A = U + a - y
                    for z in L:
                        Bv = V + a - z
                        E = V * A * A + U * Bv * Bv - W * A * Bv - H * a
                        d = (i, j, k, str(a), str(y), str(z)); nd += 1
                        if not E.is_zero(): add_item(E, d)
                        else: variants.append(('s', a, A, Bv, d))
        for kind_tag, a, A, Bv, d in variants:
            if kind_tag == 'c': d = (i, j, k, 'has_centre'); nd += 1
            # the spokes = Nh / H
            e_n = 2 * V * A - W * Bv; f_n = 2 * U * Bv - W * A
            Nh = []
            for h in range(m):
                if kind_tag == 'c': basis_obj = U * V * Z + D[i][h] * H
                else: basis_obj = (a + D[i][h]) * H
                Nh.append(basis_obj - e_n * (U + D[i][h] - D[j][h]) - f_n * (V + D[i][h] - D[k][h]))
            if any(n.is_zero() for n in Nh): continue                    # coincides identically with an anchor
            new_ones = []
            for n in Nh:
                if any((n - Lj * H).is_zero() for Lj in L): continue
                if not any((n - x).is_zero() for x in new_ones): new_ones.append(n)
            if len(new_ones) <= b: continue                                   # fits generically: it is among the generic candidates (or is identically degenerate)
            for x, y2 in itertools.combinations(new_ones, 2): add_item(x - y2, d)
            for x in new_ones:
                for Lj in L: add_item(x - Lj * H, d)
    # 2b. if there are at least `how_many` generic candidates: a set formed only of generic candidates can fit in the budget
    #     only at a value of t where two generically distinct colours coincide (old colours, spokes, mutual distances)
    if num_gen >= how_many:
        Ug, Vg, Zg = DF[0][1], DF[0][2], DF[1][2]
        Wg = Ug + Vg - Zg
        co = [X.coords_of(KF, DF, sp) for sp in gen]
        value_map = {}
        for x in LF: value_map[KF.elem_key(x)] = x
        for sp in gen:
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
    # 3. the full search at the roots with enough descriptions
    todo_list = [k for k in rad if num_gen + len(desc[k]) >= how_many]
    out.write(f"{idx} q={q} generic_count={num_gen} descriptions={nd} roots={len(rad)} to_search={len(todo_list)} degree_sum={sum(rad[k].degree() for k in todo_list)}\n")
    for k in todo_list:
        g = rad[k]
        K = X.NumberField(g)
        Lg = [x % g for x in L]
        Dg = [[x % g for x in row] for row in D]
        cand = X.candidates(K, Dg, Lg, b, prefix)
        table_list = X.subsets(K, Dg, Lg, cand, how_many, budget) if len(cand) >= how_many else []
        text_line = f"  R {idx} g={list(g.coeffs())} fdegree={g.degree()} descriptions={len(desc[k])} candidates={len(cand)} tables12={len(table_list)}"
        ext = []
        if on_table is None:
            for T in table_list:
                L12 = X.table_colors(K, T); b2 = 10 - len(L12)
                c1 = X.candidates(K, T, L12, b2, 2 * b2 + 3)
                ext.append((len(L12), len(c1)))
        if ext: text_line += " ext(colors,candidates)=" + ','.join(f"{a}:{c}" for a, c in ext)
        out.write(text_line + "\n")
        for T in table_list:
            out.write(f"  T {idx} g={list(g.coeffs())} words_by_id={''.join(format(x, 'x') for x in X.word_of(K, T))}" + (f" {on_table(K, T)}" if on_table else "") + "\n")
        out.flush()
    if num_gen >= how_many:
        tg = X.subsets(KF, DF, LF, gen, how_many, budget)
        out.write(f"  G {idx} WARNING: {num_gen} generic candidates, generic sets of {how_many}: {len(tg)} (coincidences between generic candidates are included in the roots)\n")
    out.flush()

if __name__ == '__main__':
    R.configure(7)
    out_path = sys.argv[1]
    only_ids = {int(v) for v in sys.argv[2].split(',')} if len(sys.argv) > 2 else None
    with open(out_path, 'w') as out:
        for l in open('results/dyadic/t7_catalog.txt'):
            p = l.split()
            if p[2] != 'ours:flex': continue
            idx, word = int(p[0]), p[1]
            if only_ids and idx not in only_ids: continue
            fam = F7.family(word)
            if fam is None:
                L = F7.special_family(idx)
                if L is None:
                    out.write(f"{idx} special over Q(u) (treated separately)\n"); continue
                sieve(idx, word, L, out)
            else:
                sieve(idx, word, [-c for c in fam['colors']], out)
