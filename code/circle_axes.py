"""Independent check of the remaining two-coset cases, h = 4, 6, 7, of Zhou's note on circles
(section "The two-coset survivors"), on the residual polynomials produced by code/circle_filter.cpp (a different prime from the author's).
Written from the text of the note. For each root T = z^2 of a residual polynomial (in F_p or F_{p^2}):
  the chord palette C; on line j, the candidates S = (a-b)/(L_{j,k+1}-L_{j,k}) with radius k equal to a and at most B0/2 radii outside C;
  (1) every candidate of line 0 gives exactly 2h-1 distinct nonzero values in C u radii;
  (2) on line j (1 if h=4, otherwise 0) there are no two compatible candidates: T(S-S')^2 is not in the palette.
usage: circle_axes.py file1 [file2 ...]"""
import sys
from itertools import permutations, combinations_with_replacement
from collections import Counter

class F2:
    """F_p[t]/(t^2 + b t + c); elements (x, y) = x + y t. In the split case only y = 0 is used."""
    def __init__(s, p, b=0, c=0): s.p, s.b, s.c = p, b, c
    def add(s, u, v): return ((u[0]+v[0]) % s.p, (u[1]+v[1]) % s.p)
    def sub(s, u, v): return ((u[0]-v[0]) % s.p, (u[1]-v[1]) % s.p)
    def sc(s, a, u): return (a*u[0] % s.p, a*u[1] % s.p)
    def mul(s, u, v):
        # t^2 = -b t - c
        x = u[0]*v[0] - s.c*u[1]*v[1]
        y = u[0]*v[1] + u[1]*v[0] - s.b*u[1]*v[1]
        return (x % s.p, y % s.p)
    def inv(s, u):
        # the conjugate of x + y t is x + y(-b - t); norm = x^2 - b x y + c y^2
        x, y = u
        n = (x*x - s.b*x*y + s.c*y*y) % s.p
        assert n, "non-invertible element"
        ni = pow(n, -1, s.p)
        return ((x - s.b*y) * ni % s.p, (-y) * ni % s.p)

def roots_T(p, coef):
    """coef = coefficients, in increasing order, of the residual polynomial in z (monic, even). Returns the list (field_obj, T)."""
    assert all(c == 0 for c in coef[1::2]), "the polynomial is not even"
    g = coef[0::2]
    assert len(g) in (2, 3) and g[-1] == 1 and g[0] != 0, "the degree in T is not 1 or 2"
    if len(g) == 2:
        return [(F2(p), ((-g[0]) % p, 0), 'linear_factor')]
    c, b, _ = g
    disc = (b*b - 4*c) % p
    assert disc, "double root"
    if pow(disc, (p-1)//2, p) == 1:
        w = next(x for x in range(1, p) if x*x % p == disc)
        i2 = pow(2, -1, p)
        return [(F2(p), ((-b + sg*w) * i2 % p, 0), 'split_factor') for sg in (1, -1)]
    return [(F2(p, b, c), (0, 1), 'irreducibility')]

def verify_case(h, p, rho, K, T):
    add, sub, mul, sc, inv = K.add, K.sub, K.mul, K.sc, K.inv
    zero, one, two = (0, 0), (1, 0), (2, 0)
    assert pow(rho, 2*h, p) == 1 and all(pow(rho, i, p) != 1 for i in range(1, 2*h))
    rp = lambda i: pow(rho, i % (2*h), p)
    Ti = inv(T)
    assert mul(T, Ti) == one
    C = set()
    for k in range(1, h//2 + 1):
        C.add(((2 - rp(2*k) - rp(-2*k)) % p, 0))
    for k in range(h):
        C.add(sub(two, add(sc(rp(2*k), T), sc(rp(-2*k), Ti))))
    assert len(C) == h + h//2 and zero not in C, "the chords do not stay distinct and nonzero"
    B0 = h - 2 + h % 2
    def candidates(j):
        L = [add(sc(rp(2*k - j), T), (rp(j - 2*k), 0)) for k in range(h)]
        assert len(set(L)) == h, "the values L do not stay distinct"
        tab_list = {}
        for k in range(h):
            k1 = (k + 1) % h
            di = inv(sub(L[k1], L[k]))
            for a, b in permutations(C, 2):
                S = mul(sub(a, b), di)
                basis_obj = add(one, mul(T, mul(S, S)))
                if sub(basis_obj, mul(S, L[k])) != a:
                    continue
                radius_set = [sub(basis_obj, mul(S, x)) for x in L]
                assert radius_set[k1] == b
                if sum(1 for r in set(radius_set) if r not in C) <= B0 // 2 and len(set(radius_set)) == h:
                    tab_list[S] = frozenset(radius_set)
                elif len(set(radius_set)) < h:
                    # equal radii after reduction: we keep the candidate (to be safe) if the loss test passes
                    if sum(1 for r in radius_set if r not in C) <= B0 // 2:
                        tab_list[S] = frozenset(radius_set)
        return tab_list
    first_line = candidates(0)
    for S, radius_set in first_line.items():
        assert zero not in radius_set, "zero radius"
        assert len(radius_set | C) == 2*h - 1, f"the union has {len(radius_set | C)} values, not {2*h-1}"
    j = 1 if h == 4 else 0
    other_line = candidates(j) if j else first_line
    pairs = 0
    for S0, raze0 in first_line.items():
        palette = C | raze0
        loc_list = [S for S, radius_set in other_line.items() if radius_set <= palette]
        for s, u in combinations_with_replacement(loc_list, 2):
            g = sub(s, u)
            assert mul(T, mul(g, g)) not in palette, "two compatible observers on the same line"
            pairs += 1
    return len(first_line), pairs

nominal_counts = Counter(); case_tally = Counter(); kind_tag = Counter(); cand = Counter(); per = Counter()
for name_str in sys.argv[1:]:
    for text_line in open(name_str, encoding='ascii'):
        if not text_line.startswith('ROOT '):
            continue
        m, h, l, eta, ia, ib, p, rho, lost, d, *f = map(int, text_line.split()[1:])
        assert m == 2 and l == 2 and eta == 0 and h in (2, 3, 4, 6, 7), f"unexpected case: {text_line[:40]}"
        assert d + 1 == len(f)
        nominal_counts[h] += 1
        if h <= 3:
            continue          # treated by hand in the note
        assert all(p % a for a in range(2, int(p**0.5) + 1)) and p % (2*h) == 1
        for K, T, root_kind in roots_T(p, f):
            n1, n2 = verify_case(h, p, rho, K, T)
            case_tally[h] += 1; kind_tag[(h, root_kind)] += 1; cand[h] += n1; per[h] += n2
print("residual polynomials per h:", dict(sorted(nominal_counts.items())))
print("cases (roots T up to conjugation) per h:", dict(sorted(case_tally.items())))
print("types:", dict(sorted(kind_tag.items())))
print("candidates on the reference line (total) per h:", dict(sorted(cand.items())))
print("excluded observer pairs (total) per h:", dict(sorted(per.items())))
print("ALL CHECKS PASSED")
