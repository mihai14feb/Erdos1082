"""Property (M) on the 647 tables with 12 points and on their deletions with 11 points (round 7).
(M): any two disjoint segments of the same length ab, cd are mirror images: |ad|=|bc| or |ac|=|bd|
(and they are not opposite sides of a parallelogram). Ratio rho = mirror pairs / disjoint equal pairs.
usage: python code/h1/mirrors_M.py results/h1/tables12.txt"""
import sys, collections
sys.path.insert(0, 'code'); sys.path.insert(0, 'code/h1')
from directions12 import read_record
from bench12 import invariants

def rho(K, T, idx):
    ch = lambda a, b: K.elem_key(T[a][b])
    seg = [(a, b) for a in idx for b in idx if a < b]
    tot = mirror_count = 0
    for i, (a, b) in enumerate(seg):
        for (c, d) in seg[i + 1:]:
            if len({a, b, c, d}) < 4 or ch(a, b) != ch(c, d): continue
            tot += 1
            ok = False
            for (x, y) in ((c, d), (d, c)):          # sigma: a->x, b->y  requires |a y| = |b x|
                if ch(a, y) == ch(b, x):
                    # the unique isometry a->x, b->y, y->b is a reflection or a half-turn;
                    # half-turn <=> a + x = b + y <=> |a+x-b-y|^2 = T_ab+T_xy+T_ay+T_bx-T_ax-T_by = 0
                    v = (T[a][b] + T[x][y] + T[a][y] + T[b][x] - T[a][x] - T[b][y]) % K.f
                    if not v.is_zero():
                        ok = True
            mirror_count += ok
    return tot, mirror_count

if __name__ == '__main__':
    visited = {}
    st = collections.Counter()
    for l in open(sys.argv[1], encoding='utf-8'):
        et, K, T = read_record(l)
        n = len(T); inv = invariants(K, T)
        tot, mirror_count = rho(K, T, list(range(n)))
        elem_key = (inv['q'], inv['perfect_pts'], tot, mirror_count)
        if elem_key not in visited:
            visited[elem_key] = et
            s11 = collections.Counter()
            for p in range(n):
                idx = [x for x in range(n) if x != p]
                q11 = len({K.elem_key(T[a][b]) for a in idx for b in idx if a < b})
                t2, o2 = rho(K, T, idx)
                s11[(q11, t2, o2)] += 1
            print(f"{et}: q={inv['q']} perfect_pts={inv['perfect_pts']} equal_disjoint={tot} mirror={mirror_count} rho={mirror_count/max(tot,1):.3f} | deletions (q,tot,mirrored): {dict(s11)}", flush=True)
        st[(inv['q'], round(mirror_count / max(tot, 1), 3))] += 1
    print("summary (q, rho): number of tables")
    for k in sorted(st): print(" ", k, st[k])
