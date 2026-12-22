"""EXACT and separate verifier for candidates for Erdos problem #1082 (i).

No approximation is used for any decision: the points are elements of the cyclotomic field Q(zeta_m),
represented as rational polynomials modulo Phi_m (python-flint).  A point z = x+iy is an element of
Q(zeta_m); complex conjugation is zeta -> zeta^-1.
  distance^2 (z,w)  = (z-w) * conj(z-w)                     -> exact equality in the field
  z1,z2,z3 collinear <=> (z2-z1)*conj(z3-z1) - conj(..) = 0  -> exact zero test
Answer: n, D, floor(n/2), the number of collinear triples, verdict.
Nothing is imported or reused from the search programs.
"""
import sys
from itertools import combinations
from fractions import Fraction
from flint import fmpq, fmpq_poly


def cyclotomic(m):
    """Phi_m by exact divisions, with rational coefficients."""
    num = fmpq_poly([-1] + [0] * (m - 1) + [1])
    for d in range(1, m):
        if m % d == 0:
            q, r = divmod(num, cyclotomic(d))
            assert r == 0
            num = q
    return num


class NumberField:
    def __init__(self, m):
        self.m = m
        self.phi = cyclotomic(m)
        self.fdegree = self.phi.degree()
        self.powers = [self.red(fmpq_poly([0] * k + [1])) for k in range(m)]

    def red(self, p):
        return divmod(p, self.phi)[1]

    def zeta(self, k):
        return self.powers[k % self.m]

    def rat(self, a, b=1):
        return fmpq_poly([fmpq(a, b)])

    def mul(self, a, b):
        return self.red(a * b)

    def conj(self, a):
        s = fmpq_poly([0])
        for k, c in enumerate(a.coeffs()):
            if c != 0:
                s += c * self.powers[(-k) % self.m]
        return s

    def inv(self, a):
        """inverse by the extended Euclidean algorithm; fails if a = 0"""
        r0, r1, s0, s1 = self.phi, self.red(a), fmpq_poly([0]), fmpq_poly([1])
        if r1 == 0:
            raise ZeroDivisionError
        while r1.degree() > 0:
            q, r = divmod(r0, r1)
            r0, r1, s0, s1 = r1, r, s1, s0 - q * s1
        x = self.red(s1 * (1 / r1.coeffs()[0]))
        assert self.mul(x, a) == fmpq_poly([1])
        return x


def elem_key(p):
    return tuple((int(c.p), int(c.q)) for c in p.coeffs())


def verify_case(K, point_list, name_str="", quiet_flag=False):
    pts = [K.red(p) for p in point_list]
    n = len(pts)
    if len({elem_key(p) for p in pts}) != n:
        raise ValueError("repeated points")
    cj = [K.conj(p) for p in pts]
    dist = set()
    for i, j in combinations(range(n), 2):
        dist.add(elem_key(K.mul(pts[i] - pts[j], cj[i] - cj[j])))
    assert () not in dist
    col = 0
    for i in range(n):
        for j in range(i + 1, n):
            u, ub = pts[j] - pts[i], cj[j] - cj[i]
            for k in range(j + 1, n):
                if K.mul(u, cj[k] - cj[i]) == K.mul(ub, pts[k] - pts[i]):
                    col += 1
    D = len(dist)
    is_counterexample = col == 0 and D < n // 2
    if not quiet_flag:
        v = "COUNTEREXAMPLE EXACT" if is_counterexample else ("equality with the bound" if col == 0 and D == n // 2 else "not a counterexample")
        print(f"{name_str:<46} n={n:<3} D={D:<3} floor(n/2)={n//2:<3} triples collinear_count={col:<4} -> {v}")
    return n, D, col, is_counterexample


def rings(K, N, specs):
    """specs = [(radius in K, phase multiple f)]: the points r*zeta_m^f*zeta_N^j"""
    step_size = K.m // N
    assert step_size * N == K.m
    return [K.mul(r, K.zeta(f + step_size * j)) for r, f in specs for j in range(N)]


def controls():
    ok = True

    def require_that(c, t):
        nonlocal ok
        ok &= bool(c)
        print(("   OK    " if c else "   WRONG ") + t)

    for N in (5, 8, 9, 13):
        K = NumberField(N)
        n, D, c, _ = verify_case(K, rings(K, N, [(K.rat(1), 0)]), f"regular polygon N={N}")
        require_that((n, D, c) == (N, N // 2, 0), "expected D=floor(N/2), 0 collinear")
    # Harborth: squares with radii 1 and (1+sqrt3)/sqrt2, rotated by 45 degrees relative to each other; the whole field Q(zeta_24)
    K = NumberField(24)
    z = K.zeta
    s2, s3 = z(3) + z(-3), z(2) + z(-2)
    require_that(K.mul(s2, s2) == K.rat(2) and K.mul(s3, s3) == K.rat(3), "sqrt2 and sqrt3 exact in Q(zeta_24)")
    R = K.mul(K.rat(1) + s3, K.inv(s2))
    n, D, c, x = verify_case(K, rings(K, 4, [(K.rat(1), 0), (R, 3)]), "Harborth H8")
    require_that((n, D, c, x) == (8, 4, 0, False), "expected 8 points, 4 distances, 0 collinear")
    # the 42-point example for question (ii): two 21-gons, r a root of x^3-x^2-2x+1
    K = NumberField(42)
    z = K.zeta
    for k in (1, 2, 3):
        r = z(6 * k) + z(-6 * k)
        r = -r  # the roots of x^3-x^2-2x+1 are -2cos(2 pi k/7)
        require_that(K.mul(K.mul(r, r), r) - K.mul(r, r) - 2 * r + 1 == 0, f"exact cubic root, k={k}")
        for f in (0, 1):
            n, D, c, x = verify_case(K, rings(K, 21, [(K.rat(1), 0), (r, f)]), f"two 21-gons, r=-2cos(2pi*{k}/7), phase {f}")
            require_that(n == 42 and not x, "not a counterexample to (i)")
    # negative controls: collinearity and broken distances
    K = NumberField(4)
    g = [K.rat(a) + K.rat(b) * K.zeta(1) for a in range(3) for b in range(3)]
    n, D, c, x = verify_case(K, g, "3x3 grid (must be rejected)")
    require_that((n, D, c, x) == (9, 5, 8, False), "expected D=5, 8 lines of three points each")
    K = NumberField(24)
    z = K.zeta
    s2, s3 = z(3) + z(-3), z(2) + z(-2)
    R = K.mul(K.rat(1) + s3, K.inv(s2)) + K.rat(1, 10 ** 30)
    n, D, c, x = verify_case(K, rings(K, 4, [(K.rat(1), 0), (R, 3)]), "H8 perturbed by 1e-30 (must be detected)")
    require_that(D > 4, "the 1e-30 perturbation is seen exactly")
    print("CONTROLS:", "ALL PASS" if ok else "FAILURE")
    return ok


if __name__ == "__main__":
    sys.exit(0 if controls() else 1)
