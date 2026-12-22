"""Rigid seeds for which exactly 3 new colours are allowed (b = 3): exhaustive enumeration without the maximality argument,
the same split into types as in code/extend12_small.py (type 1: three old spokes or three equal ones; type 2: intersection
of two distinct perpendicular bisectors; type 3: point on a common axis of two disjoint pairs, with one old spoke, in a
quadratic extension of the field). All tables with 7 + how_many points at the given budget are searched for, then for each
table the candidates for ONE more point at the next budget.
Used for: case I of the proposition on seeds, q = 5 (how_many = 7, budget = 8, next budget = 9).
usage: extend_b3.py out_path q how_many budget next_budget num_parts part_idx
"""
import sys, itertools, time
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
import extend12_small as M
from flint import fmpq, fmpq_poly

def next_stage(K, T, budget2):
    LT = X.table_colors(K, T); b2 = budget2 - len(LT)
    assert len(T) >= 2 * b2 + 3
    return len(LT), len(X.candidates(K, T, LT, b2, 2 * b2 + 3))

def process_pattern(idx, word, out, how_many, budget, budget2):
    comp = []
    R.solve_pattern(word, None, comp)
    q = max(int(c) for c in word) + 1
    for ci, (f, L, real) in enumerate(comp):
        t0 = time.time()
        K = X.NumberField(f); D = X.table_from_component(word, L)
        txt, ext = search(K, D, L, how_many, budget, budget2)
        out.write(f"{idx} comp={ci} q={q} fdegree={f.degree()} real={int(real)} " + txt + f" sec={time.time() - t0:.0f}\n")
        out.flush()

def search(K, D, L, how_many, budget, budget2):
    """exhaustive search on a fixed table with 7 anchors and exactly 3 new colours allowed; returns (text, list ext)."""
    m = 7; b = budget - len(L)
    assert b == 3
    if True:
        C1 = X.candidates(K, D, L, b, m)
        key_set = {tuple(K.elem_key(v) for v in sp) for sp in C1}
        per = list(itertools.combinations(range(m), 2))
        med = [M.bisector(K, D, g, h) for g, h in per]
        C2 = []; axes = {}
        for a in range(len(per)):
            for c in range(a + 1, len(per)):
                (a1, b1, g1), (a2, b2, g2) = med[a], med[c]
                det = (K.m(a1, b2) - K.m(a2, b1)) % K.f
                if det.is_zero():
                    if ((K.m(a1, g2) - K.m(a2, g1)) % K.f).is_zero() and ((K.m(b1, g2) - K.m(b2, g1)) % K.f).is_zero():
                        if not (set(per[a]) & set(per[c])): axes.setdefault(a, (med[a], set()))[1].update([per[a], per[c]])
                    continue
                di = K.inv(det)
                e = K.m((K.m(g1, b2) - K.m(g2, b1)) % K.f, di); ff = K.m((K.m(a1, g2) - K.m(a2, g1)) % K.f, di)
                sp = M.spokes_from_coords(K, D, e, ff)
                ch = tuple(K.elem_key(v) for v in sp)
                if ch in key_set: continue
                if M.good_point(K, D, L, sp, b): key_set.add(ch); C2.append(sp)
        all_points = C1 + C2
        tab_list = X.subsets(K, D, L, all_points, how_many, budget) if len(all_points) >= how_many else []
        ext = [next_stage(K, T, budget2) for T in tab_list]
        nq = 0; n3 = 0
        U, V, Z = D[0][1], D[0][2], D[1][2]; W = U + V - Z
        visited = []
        for a, ((al, be, ga), pairs) in axes.items():
            if any(((K.m(al, b2) - K.m(a2, be)) % K.f).is_zero() and ((K.m(al, g2) - K.m(a2, ga)) % K.f).is_zero() and ((K.m(be, g2) - K.m(b2, ga)) % K.f).is_zero() for (a2, b2, g2) in visited): continue
            visited.append((al, be, ga))
            if not al.is_zero(): e0 = K.m(ga, K.inv(al)); f0 = fmpq_poly([0])
            else: e0 = fmpq_poly([0]); f0 = K.m(ga, K.inv(be))
            ve = (-be) % K.f; vf = al
            c2 = (K.m(U, K.m(ve, ve)) + K.m(V, K.m(vf, vf)) + K.m(W, K.m(ve, vf))) % K.f
            c1 = (2 * K.m(U, K.m(e0, ve)) + 2 * K.m(V, K.m(f0, vf)) + K.m(W, K.m(e0, vf) + K.m(f0, ve))) % K.f
            c0n = (K.m(U, K.m(e0, e0)) + K.m(V, K.m(f0, f0)) + K.m(W, K.m(e0, f0))) % K.f
            assert not c2.is_zero()
            c2i = K.inv(c2)
            for h in range(m):
                Ah = D[0][h] + U - D[1][h]; Bh = D[0][h] + V - D[2][h]
                l1 = (c1 - K.m(ve, Ah) - K.m(vf, Bh)) % K.f
                l0 = (c0n - K.m(e0, Ah) - K.m(f0, Bh) + D[0][h]) % K.f
                for col in L:
                    q1 = K.m(l1, c2i); q0 = K.m((l0 - col) % K.f, c2i)
                    nq += 1
                    for Kp, lift_elem, uh in M.quadratic_extensions(K, q1, q0):
                        Dp = [[lift_elem(x) for x in row] for row in D]; Lp = [lift_elem(x) for x in L]
                        e = (lift_elem(e0) + Kp.m(uh, lift_elem(ve))) % Kp.f; ff = (lift_elem(f0) + Kp.m(uh, lift_elem(vf))) % Kp.f
                        sp = M.spokes_from_coords(Kp, Dp, e, ff)
                        if not M.good_point(Kp, Dp, Lp, sp, b): continue
                        n3 += 1
                        D8 = [row[:] + [sp[i]] for i, row in enumerate(Dp)] + [sp[:] + [fmpq_poly([0])]]
                        L8 = X.table_colors(Kp, D8); b8 = budget - len(L8)
                        # a point with fewer than 3 new colours has three old spokes or three equal ones (type 1): it lies in the old
                        # field and is handled there; only the points with exactly 3 new colours (b8 = 0) remain here
                        if b8 != 0: continue
                        c8 = X.candidates(Kp, D8, L8, b8, min(8, 2 * b8 + 3))
                        t8 = X.subsets(Kp, D8, L8, c8, how_many - 1, budget) if len(c8) >= how_many - 1 else []
                        ext += [next_stage(Kp, T, budget2) for T in t8]
        return (f"type1={len(C1)} type2={len(C2)} tables_old_field={len(tab_list)} axes={len(visited)} equations={nq} points_type3={n3} tables_total={len(ext)}"
                + (" ext(colors,candidates)=" + ','.join(f"{a}:{c}" for a, c in ext) if ext else "")), ext

if __name__ == '__main__':
    R.configure(7)
    out_path, q, how_many, budget, budget2, num_parts, part_idx = sys.argv[1], *map(int, sys.argv[2:8])
    rig = []
    for l in open('results/dyadic/t7_catalog.txt'):
        p = l.split()
        if p[2] in ('ours:finitely_many', 'ours:excluded') and max(int(c) for c in p[1]) + 1 == q: rig.append((int(p[0]), p[1]))
    with open(out_path, 'w') as out:
        for n, (idx, word) in enumerate(rig):
            if n % num_parts == part_idx: process_pattern(idx, word, out, how_many, budget, budget2)
