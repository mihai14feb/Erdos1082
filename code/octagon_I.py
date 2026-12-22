r"""The special case of seed 363 (regular octagon minus one vertex) in case I of the proposition on seeds (Zhou's note
"Finite", "Finishing the small-colour cases"), verified exactly.

From code/extend_b4.py: the only points that can still enter S \ K are the missing vertex of the octagon and points "U" on
the axes with three pairs; the axes through the midpoints of the sides (4, with no anchors on them) have 2 places each, the
axis through the missing vertex has 1 place. Hence at least 6 new points lie on the axes through the midpoints of the sides.
Such a point, at signed radius r (the octagon has radius 1), sees the vertices at the squared distances
M(r) = {1 + r^2 - r z : z = h, c, -c, -h}, h = 2cos(pi/8), c = h^3 - 3h = 2cos(3pi/8). All the points U use the same 4 new
colours, hence have the same r^2 and occupy at least 6 of the 8 vertices of a rotated octagon of radius |r|; its chords,
r^2 * L, must lie in the palette L u M(r). The program solves exactly 4 r^2 in L u M(r) (the diameter of the rotated octagon)
and checks for each solution whether all four chords r^2 * l are in the palette. Then it checks the combinatorial claim
about the 16-gon.
"""
import sys, itertools
sys.path.insert(0, 'code')
import extend12 as X
import extend12_small as M
from flint import fmpq, fmpq_poly

f = fmpq_poly([2, 0, -4, 0, 1])            # h^4 - 4h^2 + 2, h = 2cos(pi/8)
K = X.NumberField(f)
h = fmpq_poly([0, 1]); c = (h * h * h - 3 * h) % f; s2 = (h * h - 2) % f
poly_one = fmpq_poly([1])
assert ((s2 * s2 - 2) % f).is_zero() and ((c * c - (2 - s2)) % f).is_zero() and ((h * h - (2 + s2)) % f).is_zero()
L = [2 - s2, fmpq_poly([2]), 2 + s2, fmpq_poly([4])]
zs = [h, c, (-c) % f, (-h) % f]
equations = [(fmpq_poly([0]), (-x * fmpq(1, 4)) % f, f"4r^2 = L[{i}]") for i, x in enumerate(L)]
equations += [((z * fmpq(1, 3)) % f, fmpq_poly([fmpq(-1, 3)]), f"4r^2 = 1 + r^2 - r*z[{i}]") for i, z in enumerate(zs)]
remaining = []
for q1, q0, name_str in equations:
    for Kp, lift_elem, r in M.quadratic_extensions(K, q1, q0):
        Lp = [lift_elem(x) for x in L]; zp = [lift_elem(z) for z in zs]
        r2 = Kp.m(r, r)
        Mr = [(1 + r2 - Kp.m(r, z)) % Kp.f for z in zp]
        pal = {Kp.elem_key(x) for x in Lp} | {Kp.elem_key(x) for x in Mr}
        squared_chords = [Kp.elem_key(Kp.m(r2, l)) for l in Lp]
        all_ok = all(x in pal for x in squared_chords)
        print(f"{name_str:28s} fdegree={Kp.f.degree()} chords in the palette: {sum(x in pal for x in squared_chords)}/4" + ("  r^2 = 1" if (r2 - 1).is_zero() else ""))
        if all_ok: remaining.append((name_str, (r2 - 1).is_zero()))
print("solutions with all 4 chords in the palette:", remaining)
assert remaining and all(e for _, e in remaining), "something other than r^2 = 1 remains"
# the 16-gon: any 13 vertices contain 7 in arithmetic progression with odd step (hence 7 points with exactly 6 distances)
n = 0
for sub in itertools.combinations(range(16), 13):
    S = set(sub); n += 1
    assert any(all((a + k * d) % 16 in S for k in range(7)) for a in sub for d in (1, 3, 5, 7))
for d in (1, 3, 5, 7):
    assert len({min(k * d % 16, 16 - k * d % 16) for k in range(1, 7)}) == 6
print(f"16-gon: all {n} subsets of 13 vertices contain 7 vertices in progression with odd step (6 distances)")
