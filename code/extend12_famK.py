"""Sieve for the one-parameter families whose colours have coefficients in a number field K0 = Q[u]/(m)
(patterns 417: regular pentagon, u^2+u-1; 715: regular heptagon minus one vertex, u^3+u^2-2u-1), and, as a cross-check,
over Q (same logic, a different implementation of the generic candidates than code/extend12_fam.py).

The polynomials in t have coefficients in K0 (class PolK). Roots of a polynomial E(u,t): the norm N(t) = Res_u(m, E) is
computed by interpolation and factored over Q; for each factor g(t), the algebra Q[u,t]/(m, g) is decomposed
into fields with a primitive element w = t + c u (minimal polynomial h(w), u and t polynomials in w); the root is kept in
the components in which E really vanishes.
usage: extend12_famK.py out_path indices
"""
import sys, itertools, collections
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
import families7 as F7
from flint import fmpq, fmpq_mat, fmpq_poly

class PolK:
    """polynomial in t with coefficients in Q[u]/(m); m is PolK.m (monic fmpq_poly)."""
    m = None
    __slots__ = ('c',)
    def __init__(s, c):
        c = [x % PolK.m for x in c]
        while c and c[-1].is_zero(): c.pop()
        s.c = c
    @staticmethod
    def co(x):
        if isinstance(x, PolK): return x
        if isinstance(x, fmpq_poly): return PolK([x])
        return PolK([fmpq_poly([x])])
    def __add__(s, o):
        o = PolK.co(o); n = max(len(s.c), len(o.c)); z = fmpq_poly([0])
        return PolK([(s.c[i] if i < len(s.c) else z) + (o.c[i] if i < len(o.c) else z) for i in range(n)])
    __radd__ = __add__
    def __neg__(s): return PolK([-x for x in s.c])
    def __sub__(s, o): return s + (-PolK.co(o))
    def __rsub__(s, o): return PolK.co(o) + (-s)
    def __mul__(s, o):
        o = PolK.co(o)
        if not s.c or not o.c: return PolK([])
        r = [fmpq_poly([0])] * (len(s.c) + len(o.c) - 1)
        for i, a in enumerate(s.c):
            if a.is_zero(): continue
            for j, b in enumerate(o.c):
                r[i + j] = r[i + j] + a * b
        return PolK(r)
    __rmul__ = __mul__
    def is_zero(s): return not s.c
    def degree(s): return len(s.c) - 1
    def at(s, t0):
        """the value at t = t0 (rational): an element of K0."""
        v = fmpq_poly([0])
        for a in reversed(s.c): v = (v * t0 + a) % PolK.m
        return v

def interpolate(xs, ys):
    n = len(xs)
    V = fmpq_mat(n, n, [fmpq(x) ** j for x in xs for j in range(n)])
    c = V.solve(fmpq_mat(n, 1, ys))
    return fmpq_poly([c[i, 0] for i in range(n)])

def norm_in_t(p):
    """N(t) = Res_u(m, p(u, t)) in Q[t]."""
    dm = PolK.m.degree(); n = p.degree() * dm
    xs = list(range(n + 1))
    ys = [PolK.m.resultant(p.at(fmpq(x))) for x in xs]
    return interpolate(xs, ys)

_desc = {}
def decompose(g):
    """the fields of Q[u,t]/(m(u), g(t)): list of (h, u_h, t_h), with u_h, t_h polynomials in w modulo h."""
    k = str(PolK.m) + '|' + str(g)          # the key includes the base field (otherwise the families get mixed up)
    if k in _desc: return _desc[k]
    m = PolK.m; dm = m.degree(); dg = g.degree(); n = dm * dg
    mc = [c for c in m.coeffs()]; gc = [c for c in g.coeffs()]
    def idx(i, j): return i * dg + j
    Mu = [[fmpq(0)] * n for _ in range(n)]; Mt = [[fmpq(0)] * n for _ in range(n)]
    for i in range(dm):
        for j in range(dg):
            col = idx(i, j)
            if i + 1 < dm: Mu[idx(i + 1, j)][col] = fmpq(1)
            else:
                for a in range(dm): Mu[idx(a, j)][col] = -mc[a] / mc[dm]
            if j + 1 < dg: Mt[idx(i, j + 1)][col] = fmpq(1)
            else:
                for a in range(dg): Mt[idx(i, a)][col] = -gc[a] / gc[dg]
    Mu = fmpq_mat(n, n, [x for r in Mu for x in r]); Mt = fmpq_mat(n, n, [x for r in Mt for x in r])
    for c in range(0, 60):
        Mw = Mt + fmpq(c) * Mu
        v = fmpq_mat(n, 1, [fmpq(1)] + [fmpq(0)] * (n - 1))
        cols = [v]
        for _ in range(n): cols.append(Mw * cols[-1])
        P = fmpq_mat(n, n, [cols[j][i, 0] for i in range(n) for j in range(n)])
        if P.det() == 0: continue
        Pi = P.inv()
        x = Pi * cols[n]
        chi = fmpq_poly([-x[i, 0] for i in range(n)] + [1])
        vec_u = fmpq_mat(n, 1, [fmpq(1) if i == (idx(1, 0) if dm > 1 else -1) else fmpq(0) for i in range(n)])
        vec_t = fmpq_mat(n, 1, [fmpq(1) if i == (idx(0, 1) if dg > 1 else -1) else fmpq(0) for i in range(n)])
        if dm == 1: vec_u = fmpq_mat(n, 1, [-mc[0] / mc[1]] + [fmpq(0)] * (n - 1))
        if dg == 1: vec_t = fmpq_mat(n, 1, [-gc[0] / gc[1]] + [fmpq(0)] * (n - 1))
        cu = Pi * vec_u; ct = Pi * vec_t
        up = fmpq_poly([cu[i, 0] for i in range(n)]); tp = fmpq_poly([ct[i, 0] for i in range(n)])
        results_list = []
        for h, mult in chi.factor()[1]:
            h = fmpq_poly(h); h = h / h.leading_coefficient()
            assert mult == 1
            uh = up % h; th = tp % h
            # check: m(u_h) = 0 and g(t_h) = 0 in Q[w]/(h)
            def ev(pol, x):
                v = fmpq_poly([0])
                for a in reversed(list(pol.coeffs())): v = (v * x + a) % h
                return v
            assert ev(m, uh).is_zero() and ev(g, th).is_zero()
            results_list.append((h, uh, th))
        _desc[k] = results_list
        return results_list
    raise RuntimeError('no primitive element')

class BaseK:
    def lift_poly(s, x): return PolK.co(x)
    def project(s, p, h, uh, th):
        v = fmpq_poly([0])
        for a in reversed(p.c):
            au = fmpq_poly([0])
            for cc in reversed(list(a.coeffs())): au = (au * uh + cc) % h
            v = (v * th + au) % h
        return v
    def roots(s, p):
        if p.degree() <= 0: return []
        N = norm_in_t(p); out = []
        for g, _ in N.factor()[1]:
            g = fmpq_poly(g); g = g / g.leading_coefficient()
            for h, uh, th in decompose(g):
                if s.project(p, h, uh, th).is_zero():
                    out.append((str(g) + '#' + str(h), X.NumberField(h), (lambda x, h=h, uh=uh, th=th: s.project(PolK.co(x), h, uh, th))))
        return out

class BaseQ:
    def lift_poly(s, x): return x
    def roots(s, p):
        if p.degree() <= 0: return []
        out = []
        for g, _ in p.factor()[1]:
            g = fmpq_poly(g); g = g / g.leading_coefficient()
            out.append((str(g), X.NumberField(g), (lambda x, g=g: x % g)))
        return out

def sieve(basis_obj, idx, word, L, out, how_many=5, budget=7):
    q = len(L); b = budget - q; m = 7; prefix = 2 * b + 3
    D = [[basis_obj.lift_poly(fmpq_poly([0]))] * m for _ in range(m)]
    for (i, j), ch in zip(itertools.combinations(range(m), 2), word):
        D[i][j] = D[j][i] = L[int(ch)]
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
    def add_item(p, d):
        for k, K, pr in basis_obj.roots(p):
            if k in invalid_polys: continue
            rad[k] = (K, pr); desc[k].add(d)
    gen = []          # generic candidates: (H, [N_h])
    nd = 0
    for i, j, k in itertools.combinations(range(m), 3):
        U, V, Z = D[i][j], D[i][k], D[j][k]
        W = U + V - Z; H = 4 * U * V - W * W
        variants = [('c', None, U, V, None)]
        if k < prefix:
            for a in L:
                for y in L:
                    A = U + a - y
                    for z in L:
                        Bv = V + a - z
                        E = V * A * A + U * Bv * Bv - W * A * Bv - H * a
                        d = (i, j, k, id(a), id(y), id(z)); nd += 1
                        if not E.is_zero(): add_item(E, d)
                        else: variants.append(('s', a, A, Bv, d))
        for kind_tag, a, A, Bv, d in variants:
            if kind_tag == 'c': d = (i, j, k, 'has_centre'); nd += 1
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
            # fits generically: a generic candidate unless identically collinear with two anchors
            col = False
            for g1 in range(m):
                for h1 in range(g1 + 1, m):
                    s1 = Nh[g1] + Nh[h1] - D[g1][h1] * H
                    if (4 * Nh[g1] * Nh[h1] - s1 * s1).is_zero(): col = True; break
                if col: break
            if col: continue
            if not any(all((Nh[h] * H2 - N2[h] * H).is_zero() for h in range(m)) for H2, N2 in gen): gen.append((H, Nh))
    num_gen = len(gen)
    todo_list = [k for k in rad if num_gen + len(desc[k]) >= how_many]
    out.write(f"{idx} q={q} generic_count={num_gen} descriptions={nd} roots={len(rad)} to_search={len(todo_list)} degree_sum={sum(rad[k][0].f.degree() for k in todo_list)}\n")
    if num_gen >= how_many: out.write(f"  G {idx} WARNING: {num_gen} generic candidates; coincidences among them are NOT handled in this program\n")
    for k in todo_list:
        K, pr = rad[k]
        Lg = [pr(x) for x in L]
        Dg = [[pr(x) for x in row] for row in D]
        cand = X.candidates(K, Dg, Lg, b, prefix)
        table_list = X.subsets(K, Dg, Lg, cand, how_many, budget) if len(cand) >= how_many else []
        text_line = f"  R {idx} h={list(K.f.coeffs())} elem_key={k.split('#')[0].replace(' ', '')} fdegree={K.f.degree()} descriptions={len(desc[k])} candidates={len(cand)} tables12={len(table_list)}"
        ext = []
        for T in table_list:
            L12 = X.table_colors(K, T); b2 = 10 - len(L12)
            c1 = X.candidates(K, T, L12, b2, 2 * b2 + 3)
            ext.append((len(L12), len(c1)))
        if ext: text_line += " ext(colors,candidates)=" + ','.join(f"{a}:{c}" for a, c in ext)
        out.write(text_line + "\n")
        for T in table_list:
            out.write(f"  T {idx} h={list(K.f.coeffs())} words_by_id={''.join(format(x, 'x') for x in X.word_of(K, T))}\n")
        out.flush()
    out.flush()

def family_K(idx):
    """the colours of families 417 and 715 as PolK (coefficients in Q[u]/(m)); returns (m, colours)."""
    u = fmpq_poly([0, 1]); poly_one = fmpq_poly([1]); zero = fmpq_poly([0])
    if idx == 417:
        m = fmpq_poly([-1, 1, 1]); PolK.m = m
        # regular pentagon 0,1,5,6,2 (radius 1, u = 2cos(angle)), p3 = t p5, p4 = t p6
        return m, [PolK([2 - u]), PolK([poly_one, -(u * u - 2), poly_one]), PolK([4 - u * u]), PolK([poly_one, -u, poly_one]), PolK([zero, zero, 2 - u]), PolK([poly_one, fmpq_poly([-2]), poly_one])]
    if idx == 715:
        m = fmpq_poly([-1, -2, 1, 1]); PolK.m = m
        v = u * u - 2; w = u * v - u
        # regular heptagon minus one vertex (5,2,0,1,3,4 consecutive), point 6 on the ray of the missing vertex, at signed radius t
        return m, [PolK([2 - u]), PolK([2 - v]), PolK([2 - w]), PolK([poly_one, -w, poly_one]), PolK([poly_one, -v, poly_one]), PolK([poly_one, -u, poly_one])]
    return None

if __name__ == '__main__':
    R.configure(7)
    out_path = sys.argv[1]
    only_ids = [int(v) for v in sys.argv[2].split(',')]
    w = {int(l.split()[0]): l.split()[1] for l in open('results/dyadic/t7_catalog.txt')}
    with open(out_path, 'w') as out:
        for idx in only_ids:
            fk = family_K(idx)
            if fk is not None:
                mm, L = fk
                # check by substitution: all Gram minors vanish identically
                assert F7.minors_vanish(w[idx], L), 'the minors do not vanish'
                out.write(f"{idx} family over Q[u]/({mm}); the Gram minors vanish identically\n")
                sieve(BaseK(), idx, w[idx], L, out)
            else:
                fam = F7.family(w[idx])
                L = [-c for c in fam['colors']] if fam is not None else F7.special_family(idx)
                sieve(BaseQ(), idx, w[idx], L, out)

# ---------------------------------------------------------------------------------------------------------------
# Rational functions over K0 = Q[u]/(m) (for the sets formed only of generic candidates, family 715)
def _inv_K0(a):
    g, s, t = a.xgcd(PolK.m)
    assert g.is_one()
    return s % PolK.m

def polk_monic(p):
    i = _inv_K0(p.c[-1])
    return PolK([x * i for x in p.c])

def polk_divmod(a, b):
    assert b.c
    bi = _inv_K0(b.c[-1]); r = list(a.c); db = len(b.c) - 1
    if len(r) - 1 < db: return PolK([]), a
    q = [fmpq_poly([0])] * (len(r) - db)
    for k in range(len(r) - 1 - db, -1, -1):
        co = (r[k + db] * bi) % PolK.m
        q[k] = co
        if not co.is_zero():
            for j in range(db + 1): r[k + j] = (r[k + j] - co * b.c[j]) % PolK.m
    return PolK(q), PolK(r[:db])

def polk_gcd(a, b):
    while b.c:
        a, b = b, polk_divmod(a, b)[1]
    return polk_monic(a) if a.c else a

class FracK:
    """rational function over K0, in canonical form (reduced fraction, monic denominator)."""
    __slots__ = ('n', 'd')
    def __init__(s, n, d=None):
        n = PolK.co(n)
        if d is None:
            s.n = n; s.d = PolK([fmpq_poly([1])]); return
        if not n.c:
            s.n = n; s.d = PolK([fmpq_poly([1])]); return
        g = polk_gcd(n, d)
        if g.degree() > 0: n = polk_divmod(n, g)[0]; d = polk_divmod(d, g)[0]
        i = _inv_K0(d.c[-1])
        s.n = PolK([x * i for x in n.c]); s.d = PolK([x * i for x in d.c])
    @staticmethod
    def co(x): return x if isinstance(x, FracK) else FracK(x)
    def __add__(s, o):
        o = FracK.co(o); return FracK(s.n * o.d + o.n * s.d, s.d * o.d)
    __radd__ = __add__
    def __neg__(s): return FracK(-s.n, s.d)
    def __sub__(s, o): return s + (-FracK.co(o))
    def __rsub__(s, o): return FracK.co(o) + (-s)
    def __mul__(s, o):
        o = FracK.co(o); return FracK(s.n * o.n, s.d * o.d)
    __rmul__ = __mul__
    def __mod__(s, o): return s
    def is_zero(s): return s.n.is_zero()

class RatFuncFieldK:
    f = None
    def m(s, a, b): return FracK.co(a) * FracK.co(b)
    def inv(s, a):
        a = FracK.co(a); assert not a.is_zero()
        return FracK(a.d, a.n)
    def elem_key(s, a):
        a = FracK.co(a); return '|'.join(str(x) for x in a.n.c) + '/' + '|'.join(str(x) for x in a.d.c)
