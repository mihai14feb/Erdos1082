"""Test bench (round 5, topic 6): on all 647 tables with 12 points and at most 7 distances (rebuilt exactly as in
code/final12.py, the same loops, a different report) I compute the invariants of the double pairs:
  - the profiles delta_i(p), the "perfect" points (max delta <= 2);
  - mu_ab = |perpendicular bisector(ab) ∩ S|, K = #{mu = 2}, Z0 = #{mu = 0}, T = sum mu;
  - the mirror lines: two disjoint pairs {a,b}, {c,d} have the same perpendicular bisector <=> |ac| = |bd|, |bc| = |ad| and
    c + d != a + b (otherwise it is the half-turn about the midpoint of ab); |c+d-a-b|^2 = T_ac+T_ad+T_bc+T_bd-T_ab-T_cd;
  - for each mirror line l: mu(l) = the number of pairs, |l ∩ S|;
  - the 11-point deletions: the same invariants.
Everything is exact, in the field Q[t]/(f) of each table. The tables are also written to results/h1/tables12.txt.
usage (from the repository root): python code/h1/bench12.py results/h1/bench12.txt results/h1/tables12.txt
"""
import sys, glob, collections, itertools, json
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
import families7 as F7
import extend12_famK as FK
from flint import fmpq, fmpq_poly


def invariants(K, T, idx=None):
    """T: n x n table of field elements; idx: the subset of points (by default all)."""
    if idx is None: idx = list(range(len(T)))
    n = len(idx)
    ch = {}
    for a in idx:
        for b in idx:
            if a < b: ch[(a, b)] = ch[(b, a)] = K.elem_key(T[a][b])
    colors = sorted(set(ch[(a, b)] for a in idx for b in idx if a < b))
    q = len(colors)
    prof = {}
    for p in idx:
        c = collections.Counter(ch[(p, x)] for x in idx if x != p)
        prof[p] = sorted(c.values(), reverse=True) + [0] * (q - len(c))
    pairs = [(a, b) for a in idx for b in idx if a < b]
    mu = {}
    for a, b in pairs:
        mu[(a, b)] = sum(1 for c in idx if c != a and c != b and ch[(c, a)] == ch[(c, b)])
    Kd = sum(1 for e in pairs if mu[e] == 2); Z0 = sum(1 for e in pairs if mu[e] == 0)
    Tiso = sum(mu.values())
    # mirror lines (union-find on pairs)
    parent_map = {e: e for e in pairs}
    def rad(e):
        while parent_map[e] != e:
            parent_map[e] = parent_map[parent_map[e]]; e = parent_map[e]
        return e
    for i, (a, b) in enumerate(pairs):
        for (c, d) in pairs[i + 1:]:
            if len({a, b, c, d}) < 4: continue
            for (c1, d1) in ((c, d), (d, c)):
                if ch[(a, c1)] == ch[(b, d1)] and ch[(b, c1)] == ch[(a, d1)]:
                    v = (T[a][c1] + T[a][d1] + T[b][c1] + T[b][d1] - T[a][b] - T[c1][d1]) % K.f
                    if not v.is_zero():
                        parent_map[rad((a, b))] = rad((c, d))
                    break
    classes = collections.defaultdict(list)
    for e in pairs: classes[rad(e)].append(e)
    mirror_lines = []
    for cl in classes.values():
        m = {mu[e] for e in cl}
        assert len(m) == 1, ("mu differs on the same line", cl)
        # check: the pairs of a class are disjoint
        pts = [x for e in cl for x in e]
        assert len(pts) == len(set(pts)), ("non-disjoint pairs on one line", cl)
        mirror_lines.append((m.pop(), len(cl)))
    perfect_pts = sum(1 for p in idx if prof[p][0] <= 2)
    exc = sum(sum(v * (v - 1) // 2 for v in prof[p]) for p in idx)
    # total reflection symmetries: line with 2 mu + |l ∩ S| = n
    refl = sum(1 for (k, m) in mirror_lines if 2 * m + k == n)
    return dict(n=n, q=q, K=Kd, Z0=Z0, T=Tiso, perfect_pts=perfect_pts, iso=exc,
                prof=collections.Counter(tuple(prof[p]) for p in idx),
                mirror_lines=collections.Counter(mirror_lines), refl=refl)


def summary(d):
    dr = ' '.join(f"{k}:{m}x{c}" for (k, m), c in sorted(d['mirror_lines'].items()) if m >= 2)
    return (f"n={d['n']} q={d['q']} K={d['K']} Z0={d['Z0']} K-Z0={d['K'] - d['Z0']} T={d['T']} perfect_pts={d['perfect_pts']} "
            f"refl={d['refl']} mirror_lines(|l∩S|:mu x count, mu>=2)=[{dr}]")


def main():
    R.configure(7)
    words_by_id = {int(l.split()[0]): l.split()[1] for l in open('results/dyadic/t7_catalog.txt')}
    out = open(sys.argv[1], 'w', encoding='utf-8'); tab_out = open(sys.argv[2], 'w', encoding='utf-8')
    aggregate = collections.Counter(); aggregate11 = collections.Counter(); per_q = collections.defaultdict(list)
    seq_no = [0]

    def report(label, K, T):
        seq_no[0] += 1
        d = invariants(K, T)
        out.write(f"{label} | {summary(d)}\n")
        prof = ' '.join(f"{''.join(map(str, k))}x{v}" for k, v in sorted(d['prof'].items()))
        out.write(f"   profiles: {prof}\n")
        aggregate[(d['q'], d['K'], d['Z0'])] += 1
        per_q[d['q']].append(d)
        # the 11-point deletions
        s11 = []
        for p in range(len(T)):
            e = invariants(K, T, [x for x in range(len(T)) if x != p])
            s11.append(e)
            aggregate11[(e['q'], e['K'] - e['Z0'], e['perfect_pts'])] += 1
        out.write("   deletions 11: " + ' ; '.join(f"q={e['q']} K={e['K']} Z0={e['Z0']} perf={e['perfect_pts']}" for e in s11) + "\n")
        out.flush()
        tab_out.write(json.dumps(dict(label=label, f=[str(c) for c in K.f.coeffs()],
                                      T=[[[str(c) for c in x.coeffs()] for x in mono_row] for mono_row in T])) + "\n")

    # 1. rigid seeds
    for fn in sorted(glob.glob('results/dyadic/e12_[0-9].txt')):
        for l in open(fn):
            p = l.split()
            if l.startswith('  T') or 'no_components' in l or 'tables12=' not in l: continue
            d = dict(x.split('=', 1) for x in p[1:] if '=' in x)
            if int(d['tables12']) == 0: continue
            idx, ci = int(p[0]), int(d['comp'])
            comp = []; R.solve_pattern(words_by_id[idx], None, comp)
            f, L, real = comp[ci]
            K = X.NumberField(f); D = X.table_from_component(words_by_id[idx], L); b = 7 - len(L)
            cand = X.candidates(K, D, L, b, 2 * b + 3)
            tab_list = X.subsets(K, D, L, cand, 5, 7)
            assert len(tab_list) == int(d['tables12'])
            for n, T in enumerate(tab_list): report(f"rigid {idx} comp={ci} seq_no={n}", K, T)
    # 2. families over Q
    for fn in sorted(glob.glob('results/dyadic/f12_[0-9s].txt')):
        for l in open(fn):
            p = l.split()
            if not p or p[0] != 'R' or 'tables12=0' in l: continue
            idx = int(p[1])
            gtxt = l[l.index('g=[') + 3:l.index(']')]
            g = fmpq_poly([fmpq(*map(int, x.split('/'))) if '/' in x else fmpq(int(x)) for x in gtxt.split(',')])
            fam = F7.family(words_by_id[idx])
            L = [-c for c in fam['colors']] if fam is not None else F7.special_family(idx)
            K = X.NumberField(g); Lg = [x % g for x in L]
            D = X.table_from_component(words_by_id[idx], Lg); b = 7 - len(L)
            cand = X.candidates(K, D, Lg, b, 2 * b + 3)
            tab_list = X.subsets(K, D, Lg, cand, 5, 7)
            for n, T in enumerate(tab_list): report(f"family {idx} g={gtxt.replace(' ', '')} seq_no={n}", K, T)
    # 3. family 715 at t = -1
    for fn in sorted(glob.glob('results/dyadic/f12_K*.txt')):
        for l in open(fn):
            p = l.split()
            if not p or p[0] != 'R' or 'tables12=0' in l or 'elem_key=' not in l: continue
            idx = int(p[1]); elem_key = [x for x in p if x.startswith('elem_key=')][0][6:]
            assert idx == 715 and elem_key == 'x+1'
            mm, L = FK.family_K(idx); B = FK.BaseK()
            for h, uh, th in FK.decompose(fmpq_poly([1, 1])):
                K = X.NumberField(h); Lg = [B.project(x, h, uh, th) for x in L]
                D = X.table_from_component(words_by_id[idx], Lg)
                cand = X.candidates(K, D, Lg, 1, 5)
                tab_list = X.subsets(K, D, Lg, cand, 5, 7)
                for n, T in enumerate(tab_list): report(f"family 715 t=-1 seq_no={n}", K, T)
    # 4. the seedless models
    for h, f, removed_vertices in ((14, fmpq_poly([1, -2, -1, 1]), (1, 8)), (15, fmpq_poly([1, 4, -4, -1, 1]), (1, 6, 11))):
        K = X.NumberField(f); u = fmpq_poly([0, 1])
        Tj = [fmpq_poly([2]), u]
        for j in range(2, h): Tj.append((u * Tj[-1] - Tj[-2]) % f)
        vertex_list = [v for v in range(h) if v not in removed_vertices]
        T = [[(2 - Tj[abs(a - c)]) % f for c in vertex_list] for a in vertex_list]
        report(f"no_seed polygon={h}", K, T)

    out.write(f"\nTOTAL tables: {seq_no[0]}\n")
    for q in sorted(per_q):
        L = per_q[q]
        out.write(f"q={q}: {len(L)} tables; K: {collections.Counter(d['K'] for d in L).most_common()}\n")
        out.write(f"      Z0: {collections.Counter(d['Z0'] for d in L).most_common()}\n")
        out.write(f"      K-Z0: {sorted(collections.Counter(d['K'] - d['Z0'] for d in L).items())}\n")
        out.write(f"      perfect_pts: {sorted(collections.Counter(d['perfect_pts'] for d in L).items())}\n")
        out.write(f"      total reflections: {sorted(collections.Counter(d['refl'] for d in L).items())}\n")
        tot = collections.Counter()
        for d in L: tot.update(d['mirror_lines'])
        out.write(f"      mirror lines (|l∩S|, mu): {sorted(tot.items())}\n")
    out.write(f"11-point deletions (q, K-Z0, perfect points): {sorted(aggregate11.items())}\n")
    out.close(); tab_out.close()


if __name__ == '__main__':
    main()
