"""Directions (slopes) on the 647 exact 12-point tables (results/h1/tables12.txt) and on the 11-point deletions.
Two disjoint segments ab, cd are parallel <=> |ab|^2 |cd|^2 = <b-a, d-c>^2, with <b-a, d-c> = (T_bc + T_ad - T_bd - T_ac)/2
(exactly, in the field Q[t]/(f)). For each table: the number of directions nu, the class sizes, how many distinct lengths
each class has (two equal parallel segments = parallelogram), how many mirror lines each class has.
usage: python code/h1/directions12.py results/h1/tables12.txt"""
import sys, json, collections
sys.path.insert(0, 'code'); sys.path.insert(0, 'code/h1')
from flint import fmpq, fmpq_poly
import extend12 as X
from bench12 import invariants

def read_record(l):
    d = json.loads(l)
    cv = lambda c: fmpq(*map(int, c.split('/'))) if '/' in c else fmpq(int(c))
    f = fmpq_poly([cv(c) for c in d['f']])
    T = [[fmpq_poly([cv(c) for c in x]) for x in r] for r in d['T']]
    return d['label'], X.NumberField(f), T

def direction_classes(K, T, idx):
    seg = [(a, b) for a in idx for b in idx if a < b]
    parent_map = {s: s for s in seg}
    def rad(s):
        while parent_map[s] != s:
            parent_map[s] = parent_map[parent_map[s]]; s = parent_map[s]
        return s
    for i, (a, b) in enumerate(seg):
        for (c, d) in seg[i + 1:]:
            if len({a, b, c, d}) < 4: continue
            if rad((a, b)) == rad((c, d)): continue
            sc = (T[b][c] + T[a][d] - T[b][d] - T[a][c]) * fmpq(1, 2)
            if (K.m(T[a][b], T[c][d]) - K.m(sc, sc)) % K.f == 0:
                parent_map[rad((a, b))] = rad((c, d))
    cl = collections.defaultdict(list)
    for s in seg: cl[rad(s)].append(s)
    return list(cl.values())

def describe(K, T, classes):
    ch = lambda a, b: K.elem_key(T[a][b])
    class_sizes = collections.Counter(len(c) for c in classes)
    parallelograms = 0; mirror_hist = collections.Counter(); latin_count = 0
    for c in classes:
        len_hist = collections.Counter(ch(a, b) for a, b in c)
        parallelograms += sum(v * (v - 1) // 2 for v in len_hist.values())
        if all(v == 1 for v in len_hist.values()): latin_count += 1
        # mirror lines within the class: two parallel segments with the same perpendicular bisector
        parent_map = {s: s for s in c}
        def rad(s):
            while parent_map[s] != s: s = parent_map[s]
            return s
        for i, (a, b) in enumerate(c):
            for (x, y) in c[i + 1:]:
                for (x1, y1) in ((x, y), (y, x)):
                    if ch(a, x1) == ch(b, y1) and ch(b, x1) == ch(a, y1):
                        v = (T[a][x1] + T[a][y1] + T[b][x1] + T[b][y1] - T[a][b] - T[x1][y1]) % K.f
                        if not v.is_zero(): parent_map[rad((a, b))] = rad((x, y))
                        break
        mirror_hist[len({rad(s) for s in c})] += 1
    return class_sizes, parallelograms, mirror_hist, latin_count

if __name__ == '__main__':
    visited = {}; st11 = collections.Counter()
    for l in open(sys.argv[1], encoding='utf-8'):
        et, K, T = read_record(l)
        n = len(T)
        classes = direction_classes(K, T, list(range(n)))
        inv = invariants(K, T)
        class_sizes, par, mirrored, latin_count = describe(K, T, classes)
        elem_key = (inv['q'], inv['K'], inv['Z0'], len(classes), tuple(sorted(class_sizes.items())))
        # deletions: restriction of the classes
        s11 = []
        for p in range(n):
            cl2 = [[s for s in c if p not in s] for c in classes]
            cl2 = [c for c in cl2 if c]
            idx = [x for x in range(n) if x != p]
            q11 = len({K.elem_key(T[a][b]) for a in idx for b in idx if a < b})
            s11.append((q11, len(cl2), tuple(sorted(collections.Counter(len(c) for c in cl2).items()))))
            st11[(q11, len(cl2))] += 1
        if elem_key not in visited:
            visited[elem_key] = 0
            print(f"{et}: q={inv['q']} K={inv['K']} Z0={inv['Z0']} perfect_pts={inv['perfect_pts']} nu={len(classes)} "
                  f"class_sizes={dict(sorted(class_sizes.items()))} parallelograms={par} latin_classes={latin_count} "
                  f"mirrors_per_class={dict(sorted(mirrored.items()))}")
            print("    deletions (q, nu, sizes):", sorted(collections.Counter(s11).items()))
        visited[elem_key] += 1
    print("fingerprints:", len(visited), {k[:4]: v for k, v in visited.items()})
    print("11-point deletions (q, nu): count", sorted(st11.items()))
