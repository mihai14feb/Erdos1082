"""The one-parameter families of the patterns with 7 points (Zhou's note "Finite", "Solving the seven-point patterns").
For the 39 patterns with dimension 7 after saturation: the rows x_0^2 x_j have rank 3, so the colours are linear
combinations of three of them, Y = (x_0, x_a, x_b); the six rows x_0 Y_i Y_j have rank 5 and give a conic F(Y) = 0.
I find a rational point P on the conic and parametrize: Y(t) = F(Q) P - B(P, Q) Q, Q = Q0 + t Q1 (all points of the conic,
except the one given by the direction Q1, treated separately). Everything computed INDEPENDENTLY, from my solver.
functions: family(word) -> dict(colors=[fmpq_poly...], exception_val=[fmpq...] or None, ...) ; verify_case(word, colors)
usage: families7.py   (computes and verifies all 39; writes results/dyadic/families7.txt)
"""
import sys, itertools
sys.path.insert(0, 'code')
import patterns6_solve as R
from flint import fmpq, fmpq_mat, fmpq_poly

def left_null(rows, r):
    """the linear relations between rows: the vectors c with sum c_i row_i = 0."""
    return R.right_null(R.mat(rows, r).transpose())

def conic_of(word):
    T = R.Pattern(word); q = T.q
    N = T.saturate(T.kernel()); r = N.ncols()
    rows = [T.mono_row(N, (0, 0, j)) for j in range(q)]
    if R.mat(rows, r).rank() != 3: return None
    # three independent colours, the first being 0
    Y = [0]
    for j in range(1, q):
        if R.mat([rows[i] for i in Y + [j]], r).rank() == len(Y) + 1: Y.append(j)
        if len(Y) == 3: break
    assert len(Y) == 3
    # x_j = sum_i c[j][i] Y_i
    coef = []
    for j in range(q):
        C = left_null([rows[i] for i in Y] + [rows[j]], r)
        assert C.ncols() == 1 and C[3, 0] != 0
        coef.append([-C[i, 0] / C[3, 0] for i in range(3)])
    mon = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    rows2 = [T.mono_row(N, (0, Y[a], Y[b])) for a, b in mon]
    C = left_null(rows2, r)
    if C.ncols() != 1: return None
    F = [C[i, 0] for i in range(6)]
    return dict(T=T, Y=Y, coef=coef, mon=mon, F=F)

def Fval(F, mon, y):
    return sum((F[k] * y[a] * y[b] for k, (a, b) in enumerate(mon)), fmpq(0))

def rational_point(F, mon, H=12):
    pts = sorted(itertools.product(range(-H, H + 1), repeat=3), key=lambda p: (max(abs(c) for c in p), sum(abs(c) for c in p), p))
    for p in pts:
        if p == (0, 0, 0): continue
        y = [fmpq(c) for c in p]
        if Fval(F, mon, y) == 0: return y
    return None

def family(word):
    c = conic_of(word)
    if c is None: return None
    F, mon = c['F'], c['mon']
    # nonsingular conic: determinant of the symmetric matrix
    S = fmpq_mat(3, 3, [2 * F[0], F[1], F[2], F[1], 2 * F[3], F[4], F[2], F[4], 2 * F[5]])
    assert S.det() != 0, 'singular conic'
    P = rational_point(F, mon)
    assert P is not None, 'no small rational point'
    # Q0, Q1: two vectors of the standard basis that complete P to a basis
    basis_obj = [[fmpq(1), fmpq(0), fmpq(0)], [fmpq(0), fmpq(1), fmpq(0)], [fmpq(0), fmpq(0), fmpq(1)]]
    for i, j in itertools.combinations(range(3), 2):
        if fmpq_mat(3, 3, P + basis_obj[i] + basis_obj[j]).det() != 0:
            Q0, Q1 = basis_obj[i], basis_obj[j]; break
    t = fmpq_poly([0, 1])
    Q = [fmpq_poly([Q0[k]]) + Q1[k] * t for k in range(3)]
    def Fp(y): return sum((F[k] * y[a] * y[b] for k, (a, b) in enumerate(mon)), fmpq_poly([0]))
    Pp = [fmpq_poly([x]) for x in P]
    FQ = Fp(Q); Bq = Fp([Pp[k] + Q[k] for k in range(3)]) - FQ          # F(P) = 0
    Yt = [FQ * Pp[k] - Bq * Q[k] for k in range(3)]
    colors = [sum((c['coef'][j][i] * Yt[i] for i in range(3)), fmpq_poly([0])) for j in range(c['T'].q)]
    # the exceptional point: direction Q1
    FQ1 = Fval(F, mon, Q1); B1 = Fval(F, mon, [P[k] + Q1[k] for k in range(3)]) - FQ1
    Ye = [FQ1 * P[k] - B1 * Q1[k] for k in range(3)]
    exc = [sum((c['coef'][j][i] * Ye[i] for i in range(3)), fmpq(0)) for j in range(c['T'].q)]
    return dict(colors=colors, exception_val=exc, P=P, Y=c['Y'], F=F)

def minors_vanish(word, colors):
    """all 3x3 Gram minors vanish identically on the family (polynomials in t)."""
    M = R.M
    D = [[None] * M for _ in range(M)]
    for (i, j), ch in zip(R.PER, word): D[i][j] = D[j][i] = colors[int(ch)]
    z = colors[0] * 0
    G = {(a, b): (D[0][a] + D[0][b] - (D[a][b] if a != b else z)) for a in range(1, M) for b in range(1, M)}
    for rw, cl in R.MINOR_LIST:
        det = z
        for sg, sgn in R.PERM3:
            det = det + sgn * (G[(rw[0], cl[sg[0]])] * G[(rw[1], cl[sg[1]])] * G[(rw[2], cl[sg[2]])])
        if not det.is_zero() if hasattr(det, 'is_zero') else det != 0: return False
    return True

def point_status(word, vals):
    """for a fixed point (rational colours): 'valid' if the colours are nonzero and distinct, the areas are nonzero and the minors vanish."""
    q = len(vals)
    if any(v == 0 for v in vals): return 'zero colour'
    if any(vals[i] == vals[j] for i in range(q) for j in range(i + 1, q)): return 'equal colours'
    T = R.Pattern(word)
    for (U, V, Z) in T.tri:
        w = vals[U] + vals[V] - vals[Z]
        if 4 * vals[U] * vals[V] - w * w == 0: return 'zero area'
    return 'valid' if minors_vanish(word, vals) else 'nonzero minors'

if __name__ == '__main__':
    R.configure(7)
    out = open('results/dyadic/families7.txt', 'w')
    n = 0; nfam = 0
    for l in open('results/dyadic/t7_catalog.txt'):
        p = l.split()
        if p[2] != 'ours:flex': continue
        n += 1
        idx, word = int(p[0]), p[1]
        fam = family(word)
        if fam is None:
            out.write(f"{idx} {word} special {p[3]}\n"); continue
        nfam += 1
        ok = minors_vanish(word, fam['colors'])
        se = point_status(word, fam['exception_val'])
        out.write(f"{idx} {word} conic_of Y={fam['Y']} F={[str(x) for x in fam['F']]} P={[str(x) for x in fam['P']]} minors_vanish={ok} exception_val={se} colors={[str(c) for c in fam['colors']]}\n")
        out.flush()
    print(n, nfam)

# ---------------------------------------------------------------------------------------------------------------
# The four special families with rational coefficients (4516, 502, 567, 4408), following the descriptions in Zhou's note,
# which I rechecked by hand starting from the pattern words (see NOTA_2ADIC.md, 10.4).
def special_family(idx):
    t = fmpq_poly([0, 1]); poly_one = fmpq_poly([1])
    if idx == 4516:
        # point 6 = the centre; 0,5,3,2,4,1 at angles 0, th, ..., 5 th on the unit circle; t = 2 cos th; T_j(t) = 2 cos(j th)
        T = [fmpq_poly([2]), t]
        for j in range(2, 6): T.append(t * T[-1] - T[-2])
        return [2 - T[5], 2 - T[3], 2 - T[2], 2 - T[4], 2 - T[1], poly_one]
    if idx in (502, 567):
        # 0 at the origin, pairs (A, +-a), (B, +-b), (C, +-1); b = 1 + eps a; a = (d - 6t)/(3t^2 - 4); s = 1 + t a;
        # A = sqrt3 (s + b), B = sqrt3 (s + eps a), C = sqrt3 s.  Everything multiplied by (3t^2-4)^2.
        eps, d = (-1, -4) if idx == 502 else (1, 8)
        an = d - 6 * t; ad = 3 * t * t - 4
        b = ad + eps * an; s = ad + t * an
        x0 = 3 * (s + b) * (s + b) + an * an
        x1 = 3 * (s + eps * an) * (s + eps * an) + b * b
        if idx == 502: return [x0, x1, 4 * (ad * ad - an * b), 4 * an * an, 4 * ad * ad, 4 * b * b]
        return [x0, x1, 4 * b * b, 4 * an * an, 4 * ad * ad, 4 * (ad * ad + an * b)]
    if idx == 4408:
        # 2 at the origin, pairs 0,1 = (A, +-a), 3,4 = (B, +-1), 5,6 = (C, +-t); a = 1 - t^2; x = 4(t-1)^2/(2-t). Multiplied by (2-t).
        a = 1 - t * t; n = 2 - t
        x = 4 * (t - 1) * (t - 1)
        x4 = x + 4 * t * n
        return [4 * a * a * n, x, 4 * t * t * n, 4 * n, x4, x4 + 4 * a * t * n]
    return None
