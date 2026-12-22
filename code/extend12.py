"""The extension search to 12 points (Zhou's note "Finite", sections "Adding points over a fixed field" and
"Twelve points with at most seven distances"), rewritten INDEPENDENTLY from the text of the note, with exact arithmetic
in the field Q[t]/(f) of each component (python-flint).

For each rigid pattern with 7 points and q = 5 or 6 colours and each algebraically valid component:
  - total budget 7 colours, so b = 7 - q new colours; 7 >= 2b + 3, hence every new point is the circumcentre
    of an anchor triangle or has three spokes with old colours (on the first 2b+3 anchors);
  - all candidates are enumerated (identified by their 7 spokes), then all sets of 5 compatible candidates
    (no three collinear, at most 7 colours in total);
  - every table with 12 points found is extended by ONE point at budget 10 and the candidates are counted.
usage: extend12.py out_path num_parts part_idx [polygon]
"""
import sys, itertools
sys.path.insert(0, 'code')
import patterns6_solve as R
from flint import fmpq, fmpq_poly

class NumberField:
    """Q[t]/(f), f irreducible; the elements are reduced fmpq_poly."""
    def __init__(s, f):
        s.f = f
        s.zero = fmpq_poly([0]); s.poly_one = fmpq_poly([1])
    def m(s, a, b): return (a * b) % s.f
    def inv(s, a):
        g, u, v = a.xgcd(s.f)
        assert g.is_one()
        return u % s.f
    def elem_key(s, a): return str(a)

def Heron(K, U, V, Z):
    w = U + V - Z
    return (4 * K.m(U, V) - K.m(w, w)) % K.f

def candidates(K, D, L, b, prefix):
    """all candidates for a new point over the anchors with table D (field elements), old colours L, b new colours.
    returns a list of spoke tuples (reduced elements)."""
    m = len(D)
    Lk = {K.elem_key(x) for x in L}
    found = {}
    def try_point(i, j, k, U, V, W, Hi, A, Bv, a):
        e = K.m(2 * K.m(V, A) - K.m(W, Bv), Hi)
        f = K.m(2 * K.m(U, Bv) - K.m(W, A), Hi)
        sp = []
        new_ones = set()
        for h in range(m):
            if h == i: v = a
            else:
                v = (a + D[i][h] - K.m(e, U + D[i][h] - D[j][h]) - K.m(f, V + D[i][h] - D[k][h])) % K.f
            if v.is_zero(): return
            c = K.elem_key(v)
            if c not in Lk:
                new_ones.add(c)
                if len(new_ones) > b: return
            sp.append(v)
        elem_key = tuple(K.elem_key(v) for v in sp)
        if elem_key in found: return
        # no collinearities with two anchors
        for g in range(m):
            for h in range(g + 1, m):
                if Heron(K, sp[g], sp[h], D[g][h]).is_zero(): return
        found[elem_key] = sp
    for i, j, k in itertools.combinations(range(m), 3):
        U, V, Z = D[i][j], D[i][k], D[j][k]
        W = U + V - Z
        H = (4 * K.m(U, V) - K.m(W, W)) % K.f
        Hi = K.inv(H)
        # the circumcentre (all triples)
        a = K.m(K.m(K.m(U, V), Z), Hi)
        try_point(i, j, k, U, V, W, Hi, U, V, a)
        if k >= prefix: continue
        # three old spokes (a, y, z) on the anchors i, j, k
        for a in L:
            Ha = K.m(H, a)
            for y in L:
                A = U + a - y
                VA2 = K.m(V, K.m(A, A)); WA = K.m(W, A)
                for z in L:
                    Bv = V + a - z
                    if ((VA2 + K.m(U, K.m(Bv, Bv)) - K.m(WA, Bv) - Ha) % K.f).is_zero():
                        try_point(i, j, k, U, V, W, Hi, A, Bv, a)
    return list(found.values())

def coords_of(K, D, sp):
    """the coordinates (e, f) of a point with spokes sp, in the basis p1-p0, p2-p0."""
    U, V, Z = D[0][1], D[0][2], D[1][2]
    W = U + V - Z
    Hi = K.inv((4 * K.m(U, V) - K.m(W, W)) % K.f)
    A = U + sp[0] - sp[1]; Bv = V + sp[0] - sp[2]
    return K.m(2 * K.m(V, A) - K.m(W, Bv), Hi), K.m(2 * K.m(U, Bv) - K.m(W, A), Hi)

def subsets(K, D, L, cand, how_many, budget):
    """all sets of `how_many` candidates which, together with the anchors, have at most `budget` colours and no three collinear points.
    returns the list of complete tables (matrices (m+how_many) x (m+how_many))."""
    m = len(D)
    U, V, Z = D[0][1], D[0][2], D[1][2]
    W = U + V - Z
    co = [coords_of(K, D, sp) for sp in cand]
    n = len(cand)
    dist = [[None] * n for _ in range(n)]
    for x in range(n):
        for y in range(x + 1, n):
            de = co[x][0] - co[y][0]; df = co[x][1] - co[y][1]
            dist[x][y] = dist[y][x] = (K.m(U, K.m(de, de)) + K.m(V, K.m(df, df)) + K.m(W, K.m(de, df))) % K.f
    Lk = {K.elem_key(x) for x in L}
    results_list = []
    def rec(start, chosen, colors):
        if len(chosen) == how_many:
            N = m + how_many
            T = [[fmpq_poly([0])] * N for _ in range(N)]
            for i in range(m):
                for j in range(m): T[i][j] = D[i][j]
            for a, x in enumerate(chosen):
                for h in range(m): T[m + a][h] = T[h][m + a] = cand[x][h]
                for c, y in enumerate(chosen):
                    if c != a: T[m + a][m + c] = dist[x][y]
            results_list.append(T); return
        for x in range(start, n):
            color_key = set(colors)
            ok = True
            for v in cand[x]: color_key.add(K.elem_key(v))
            for y in chosen:
                d = dist[x][y]
                if d.is_zero(): ok = False; break
                color_key.add(K.elem_key(d))
            if not ok or len(color_key) > budget: continue
            # new triangles: (x, anchor, chosen) and (x, chosen, chosen)
            for y in chosen:
                for h in range(m):
                    if Heron(K, cand[x][h], cand[y][h], dist[x][y]).is_zero(): ok = False; break
                if not ok: break
            if ok:
                for a in range(len(chosen)):
                    for c in range(a + 1, len(chosen)):
                        if Heron(K, dist[x][chosen[a]], dist[x][chosen[c]], dist[chosen[a]][chosen[c]]).is_zero(): ok = False; break
                    if not ok: break
            if ok: rec(x + 1, chosen + [x], color_key)
    rec(0, [], set(Lk))
    return results_list

def table_colors(K, T):
    visited = {}; L = []
    N = len(T)
    for i in range(N):
        for j in range(i + 1, N):
            c = K.elem_key(T[i][j])
            if c not in visited: visited[c] = len(L); L.append(T[i][j])
    return L

def word_of(K, T):
    visited = {}; w = []
    N = len(T)
    for i in range(N):
        for j in range(i + 1, N):
            c = K.elem_key(T[i][j])
            if c not in visited: visited[c] = len(visited)
            w.append(visited[c])
    return w

def table_from_component(word, L):
    M = 7
    D = [[fmpq_poly([0])] * M for _ in range(M)]
    for (i, j), ch in zip(itertools.combinations(range(M), 2), word):
        D[i][j] = D[j][i] = L[int(ch)]
    return D

def process_pattern(idx, word, out):
    comp = []
    st, r = R.solve_pattern(word, None, comp)
    q = max(int(c) for c in word) + 1
    for ci, (f, L, real) in enumerate(comp):
        text_line = f"{idx} comp={ci} q={q} fdegree={f.degree()} real={int(real)}"
        if q < 5:
            out.write(text_line + " (q<5: treated separately)\n"); continue
        K = NumberField(f)
        D = table_from_component(word, L)
        b = 7 - q
        cand = candidates(K, D, L, b, 2 * b + 3)
        table_list = subsets(K, D, L, cand, 5, 7)
        text_line += f" candidates={len(cand)} tables12={len(table_list)}"
        ext = []
        for T in table_list:
            L12 = table_colors(K, T)
            b2 = 10 - len(L12)
            c1 = candidates(K, T, L12, b2, 2 * b2 + 3)
            ext.append((len(L12), len(c1)))
        if ext: text_line += " ext(colors,candidates)=" + ','.join(f"{a}:{c}" for a, c in ext)
        out.write(text_line + "\n")
        for T in table_list:
            out.write(f"  T {idx} {ci} f={list(f.coeffs())} words_by_id={''.join(format(x, 'x') for x in word_of(K, T))}\n")
    if not comp:
        out.write(f"{idx} no_components status_tag={st}\n")
    out.flush()

if __name__ == '__main__':
    R.configure(7)
    out_path, num_parts, part_idx = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rigid_cases = []
    for l in open('results/dyadic/t7_catalog.txt'):
        p = l.split()
        if p[2] in ('ours:finitely_many', 'ours:excluded'): rigid_cases.append((int(p[0]), p[1]))
    if len(sys.argv) > 4: rigid_cases = [x for x in rigid_cases if x[0] in {int(v) for v in sys.argv[4].split(',')}]
    with open(out_path, 'w') as out:
        for n, (idx, word) in enumerate(rigid_cases):
            if n % num_parts != part_idx: continue
            process_pattern(idx, word, out)

def final_checks(K, T):
    """For a table with 12 points: (number of colours q, candidates for one point at budget 10, candidates at budget 7,
    sets of 4 points at budget 7 [order 16], candidates at budget 6, pairs at budget 6 [order 14])."""
    L12 = table_colors(K, T); q = len(L12)
    b10 = 10 - q
    assert len(T) >= 2 * b10 + 3
    c10 = candidates(K, T, L12, b10, 2 * b10 + 3)
    Lk = {K.elem_key(x) for x in L12}
    def new_ones(sp): return len({K.elem_key(v) for v in sp} - Lk)
    c7 = [sp for sp in c10 if new_ones(sp) <= 7 - q]
    n16 = len(subsets(K, T, L12, c7, 4, 7)) if len(c7) >= 4 else 0
    c6 = [sp for sp in c10 if new_ones(sp) <= 6 - q]
    n14 = len(subsets(K, T, L12, c6, 2, 6)) if len(c6) >= 2 else 0
    return q, len(c10), len(c7), n16, len(c6), n14
