"""INDEPENDENT algebraic solver for the distance patterns with 6 points (Zhou's note "Finite", sections
"Arithmetic of a pattern" and "Six points using six colours"), written from the text of the note, with python-flint (exact arithmetic).

For a pattern (the colour of each edge of K_6; colours = squares of distinct, nonzero distances):
 1. the 3x3 minors of the Gram matrix (based at vertex 0) vanish  =>  linear relations between the cubic monomials;
    N = basis of the kernel (cubic monomials = N * alpha_vec).
 2. saturation: if F is a surely nonzero factor (x_i, x_i - x_j, 16*area^2 of a triangle) and a combination C of rows
    gives C*(F*M_d) = 0, then C*M_d = 0; multiplied by all monomials of degree 3-d this gives new relations. Repeat until stable.
    The pattern is excluded if the space becomes zero or a cubic monomial becomes identically zero.
 3. if the rows x_0*M_2 have full rank: multiplication matrices T_j, T = sum a_j T_j, the characteristic polynomial is factored;
    on each irreducible factor f the colours are polynomials in t modulo f. The component is valid if: the colours are nonzero
    and distinct, all areas are nonzero, all 3x3 Gram minors vanish exactly, and there is a REAL root of f
    at which all colours and all areas^2 are positive (rigorous Arb balls).
 Result per pattern: 'zero' / 'excluded' (no valid component) / 'finitely_many' / 'flex' (unresolved, kept).

usage: patterns6_solve.py item_list.txt out_path.txt num_parts part_idx
"""
import sys, itertools
from flint import fmpq, fmpq_mat, fmpz_mat, fmpq_poly, fmpz_poly, arb, ctx

M = 6
PER = list(itertools.combinations(range(M), 2))
def configure(m):
    """switch to patterns with m points (6 or 7)."""
    global M, PER, TRI3, MINOR_LIST
    M = m
    PER = list(itertools.combinations(range(M), 2))
    TRI3 = list(itertools.combinations(range(1, M), 3))
    MINOR_LIST = [(r, c) for r in TRI3 for c in TRI3 if r <= c]
PERM3 = [((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)]
TRI3 = list(itertools.combinations(range(1, M), 3))
MINOR_LIST = [(r, c) for r in TRI3 for c in TRI3 if r <= c]          # 55 minors up to transposition

def right_null(Mat):
    """basis of the right kernel of an fmpq_mat, as an fmpq_mat (ncols x nullity)."""
    seq_no, nc = Mat.nrows(), Mat.ncols()
    if seq_no == 0:
        return fmpq_mat(nc, nc, [fmpq(1) if i == j else fmpq(0) for i in range(nc) for j in range(nc)])
    R, rk = Mat.rref()
    piv = []
    for i in range(rk):
        j = 0
        while R[i, j] == 0: j += 1
        piv.append(j)
    free_cols = [j for j in range(nc) if j not in piv]
    K = [[fmpq(0)] * len(free_cols) for _ in range(nc)]
    for k, j in enumerate(free_cols):
        K[j][k] = fmpq(1)
        for i, pj in enumerate(piv):
            K[pj][k] = -R[i, j]
    return fmpq_mat(nc, len(free_cols), [x for row in K for x in row]) if free_cols else fmpq_mat(nc, 0, [])

def mat(rows, nc):
    return fmpq_mat(len(rows), nc, [x for r in rows for x in r]) if rows else fmpq_mat(0, nc, [])

def padd(a, b, s=1):
    for k, v in b.items():
        a[k] = a.get(k, 0) + s * v
    return a
def pmul(a, b):
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(sorted(k1 + k2)); r[k] = r.get(k, 0) + v1 * v2
    return r

class Pattern:
    def __init__(s, word):
        s.w = word
        s.D = [[None] * M for _ in range(M)]
        for (i, j), ch in zip(PER, word):
            s.D[i][j] = s.D[j][i] = int(ch)
        s.q = max(int(ch) for ch in word) + 1
        q = s.q
        s.m1 = [(i,) for i in range(q)]
        s.m2 = list(itertools.combinations_with_replacement(range(q), 2))
        s.m3 = list(itertools.combinations_with_replacement(range(q), 3))
        s.i3 = {m: k for k, m in enumerate(s.m3)}
        s.tri = sorted({tuple(sorted((s.D[i][j], s.D[i][k], s.D[j][k]))) for i, j, k in itertools.combinations(range(M), 3)})
    def gram(s, a, b):            # linear form G_ab = D_0a + D_0b - D_ab, as a dictionary {(colour,): coefficient}
        g = {}
        padd(g, {(s.D[0][a],): 1}); padd(g, {(s.D[0][b],): 1})
        if a != b: padd(g, {(s.D[a][b],): -1})
        return {k: v for k, v in g.items() if v}
    def kernel(s):
        G = {(a, b): s.gram(a, b) for a in range(1, M) for b in range(1, M)}
        rows = set()
        for r, c in MINOR_LIST:
            pol = {}
            for sg, sgn in PERM3:
                t = pmul(pmul(G[(r[0], c[sg[0]])], G[(r[1], c[sg[1]])]), G[(r[2], c[sg[2]])])
                padd(pol, t, sgn)
            row = [0] * len(s.m3)
            for k, v in pol.items(): row[s.i3[k]] = v
            if any(row): rows.add(tuple(row))
        rows = list(rows)
        if not rows:
            n = len(s.m3)
            return fmpq_mat(n, n, [fmpq(1) if i == j else fmpq(0) for i in range(n) for j in range(n)])
        A = fmpq_mat(len(rows), len(s.m3), [fmpq(x) for r in rows for x in r])
        return right_null(A)
    def mono_row(s, N, mono):         # the row of N for a cubic monomial
        i = s.i3[tuple(sorted(mono))]
        return [N[i, j] for j in range(N.ncols())]
    def nonzero_factors(s):
        q = s.q; F = []
        for i in range(q): F.append(({(i,): 1}, 2))
        for i in range(q):
            for j in range(i + 1, q): F.append(({(i,): 1, (j,): -1}, 2))
        for (U, V, Z) in s.tri:   # H = 4UV - (U+V-Z)^2
            w = {}; padd(w, {(U,): 1}); padd(w, {(V,): 1}); padd(w, {(Z,): -1})
            H = pmul({(U,): 4}, {(V,): 1}); padd(H, pmul(w, w), -1)
            F.append(({k: v for k, v in H.items() if v}, 1))
        return F
    def saturate(s, N):
        fact = s.nonzero_factors()
        changed = True
        while changed and N.ncols() > 0:
            changed = False
            for F, d in fact:
                r = N.ncols()
                if r == 0: break
                Md = s.m2 if d == 2 else s.m1
                Mc = s.m1 if d == 2 else s.m2      # monomials of degree 3-d
                E = []
                for mu in Md:
                    row = [fmpq(0)] * r
                    for k, v in F.items():
                        rr = s.mono_row(N, k + mu)
                        for j in range(r): row[j] += v * rr[j]
                    E.append(row)
                C = right_null(mat(E, r).transpose())          # the columns of C = left relations
                if C.ncols() == 0: continue
                cons = []
                for c in range(C.ncols()):
                    for nu in Mc:
                        row = [fmpq(0)] * r
                        for a, mu in enumerate(Md):
                            ca = C[a, c]
                            if ca != 0:
                                rr = s.mono_row(N, mu + nu)
                                for j in range(r): row[j] += ca * rr[j]
                        if any(x != 0 for x in row): cons.append(row)
                if not cons: continue
                K = right_null(mat(cons, r))
                if K.ncols() < r:
                    N = N * K; changed = True
        return N

def eval_sign(pol_coefs, tau, prec0=128):
    """sign of the value of the polynomial (fmpq coefficients, increasing) at a real root given as a function of the precision; None if undecided."""
    prec = prec0
    while prec <= 8192:
        ctx.prec = prec
        x = tau(prec); val = arb(0)
        for c in reversed(pol_coefs):
            val = val * x + arb(c.p) / arb(c.q)
        if val > 0: return 1
        if val < 0: return -1
        prec *= 2
    return None

def solve_pattern(word, details=None, comp=None):
    """comp (optional): list to which (f, L, real) is appended for EVERY algebraically valid component (with or without a good real root)."""
    T = Pattern(word); q = T.q
    N = T.kernel()
    N = T.saturate(N)
    r = N.ncols()
    if r == 0: return 'zero', r
    for i in range(N.nrows()):
        if all(N[i, j] == 0 for j in range(r)): return 'zero', r      # a cubic monomial identically zero
    # the matrices Y_j
    Y = [mat([T.mono_row(N, (j,) + mu) for mu in T.m2], r) for j in range(q)]
    if Y[0].rank() < r: return 'flex', r
    R, rk = Y[0].transpose().rref()
    piv = []
    for i in range(rk):
        j = 0
        while R[i, j] == 0: j += 1
        piv.append(j)
    W = [mat([[Yj[p, c] for c in range(r)] for p in piv], r) for Yj in Y]
    W0i = W[0].inv()
    Tj = [W0i * Wj for Wj in W]
    v = mat([T.mono_row(N, (0, 0, 0))], r)
    B = None
    for attempt in range(40):
        a = [((attempt + 2) ** (j + 1) + 3 * j * attempt) % 97 - 48 for j in range(q)]
        Tm = fmpq_mat(r, r, [fmpq(0)] * (r * r))
        for j in range(q):
            if a[j]: Tm = Tm + fmpq(a[j]) * Tj[j]
        rows = [v]
        for i in range(1, r): rows.append(rows[-1] * Tm)
        Bm = mat([[rw[0, c] for c in range(r)] for rw in rows], r)
        if Bm.det() != 0: B = Bm; break
    if B is None: return 'flex', r
    Bi = B.inv()
    cp = Tm.charpoly()
    valid_count = 0
    for f, _mult in fmpq_poly(cp).factor()[1]:
        f = fmpq_poly(f); n = f.degree()
        def red(p): return p % f
        tpow = [fmpq_poly([1])]
        for i in range(1, r): tpow.append(red(tpow[-1] * fmpq_poly([0, 1])))
        alpha_vec = []
        for i in range(r):
            acc = fmpq_poly([0])
            for k in range(r):
                if Bi[i, k] != 0: acc = acc + Bi[i, k] * tpow[k]
            alpha_vec.append(red(acc))
        L = []
        for j in range(q):
            rr = T.mono_row(N, (0, 0, j)); acc = fmpq_poly([0])
            for c in range(r):
                if rr[c] != 0: acc = acc + rr[c] * alpha_vec[c]
            L.append(red(acc))
        if any(x.is_zero() for x in L): continue
        if any((L[i] - L[j]).is_zero() for i in range(q) for j in range(i + 1, q)): continue
        Hs = []
        ok = True
        for (U, V, Z) in T.tri:
            w = L[U] + L[V] - L[Z]
            H = red(4 * L[U] * L[V] - w * w)
            if H.is_zero(): ok = False; break
            Hs.append(H)
        if not ok: continue
        # all 3x3 Gram minors vanish exactly
        G = {(a, b): (L[T.D[0][a]] + L[T.D[0][b]] - (L[T.D[a][b]] if a != b else fmpq_poly([0]))) for a in range(1, M) for b in range(1, M)}
        for rw, cl in MINOR_LIST:
            det = fmpq_poly([0])
            for sg, sgn in PERM3:
                det = det + sgn * red(red(G[(rw[0], cl[sg[0]])] * G[(rw[1], cl[sg[1]])]) * G[(rw[2], cl[sg[2]])])
            if not red(det).is_zero(): ok = False; break
        if not ok: continue
        # reality: a real root at which all colours and all areas^2 are positive
        fz = fmpz_poly([int(c) for c in (f * f.denom()).coeffs()]) if f.denom() != 1 else fmpz_poly([int(c) for c in f.coeffs()])
        real = False
        ctx.prec = 128
        nreal = sum(1 for rt, _ in fz.complex_roots() if rt.imag == 0)
        for idx in range(nreal):
            def tau(prec, idx=idx):
                ctx.prec = prec
                rr = [rt for rt, _ in fz.complex_roots() if rt.imag == 0]
                rr.sort(key=lambda z: float(z.real.mid()))
                return rr[idx].real
            is_good = True
            for pol in L + Hs:
                sgn = eval_sign(list(pol.coeffs()), tau)
                if sgn == -1: is_good = False; break
            if is_good:
                real = True
                if details is None: break
                ctx.prec = 128; x = tau(128)
                vals = []
                for pol in L:
                    val = arb(0)
                    for c in reversed(list(pol.coeffs())): val = val * x + arb(c.p) / arb(c.q)
                    vals.append(float(val.mid()))
                details.append(vals)
        ctx.prec = 128
        if comp is not None: comp.append((f, L, real))
        if real: valid_count += 1
    return ('finitely_many' if valid_count else 'excluded'), r

if __name__ == '__main__':
    item_list, out_path, num_parts, part_idx = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    with open(item_list) as f: words = [l.strip() for l in f if l.strip()]
    with open(out_path, 'w') as out:
        for i, w in enumerate(words):
            if i % num_parts != part_idx: continue
            try:
                st, r = solve_pattern(w)
            except Exception as e:
                st, r = 'ERROR:' + type(e).__name__, -1
            out.write(f"{w} {st} {r}\n")
            if (i // num_parts) % 2000 == 0: out.flush()
