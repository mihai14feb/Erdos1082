"""Rank tables of the diameter endpoints, solved directly with my solver (code/patterns6_solve.py, moved to
n points): from the rank table only the pattern of equalities is kept; for each algebraic component one searches for
the points that can be added at the given budget (all spokes in the existing colours plus the new ones allowed).
usage: endpoints_fixed.py n budget "r01 r02 ... " ["other table" ...]
"""
import sys, itertools
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
from flint import fmpq_poly

def dist_table(n, word, L):
    D = [[fmpq_poly([0])] * n for _ in range(n)]
    for (i, j), ch in zip(itertools.combinations(range(n), 2), word): D[i][j] = D[j][i] = L[int(ch)]
    return D

if __name__ == '__main__':
    n, budget = int(sys.argv[1]), int(sys.argv[2])
    R.configure(n)
    for txt in sys.argv[3:]:
        rank_val = [int(v) for v in txt.split()]
        assert len(rank_val) == n * (n - 1) // 2
        visited = {}; word = ''
        for v in rank_val:
            if v not in visited: visited[v] = len(visited)
            word += str(visited[v])
        comp = []
        st, r = R.solve_pattern(word, None, comp)
        print(f"pattern_word {word}: status_tag={st} dim_count={r} components={len(comp)}")
        for f, L, real in comp:
            K = X.NumberField(f); D = dist_table(n, word, L); b = budget - len(L)
            assert n >= 2 * b + 3
            c = X.candidates(K, D, L, b, 2 * b + 3)
            print(f"   f={list(f.coeffs())} fdegree={f.degree()} real={int(real)} colors={len(L)} points that can be added at budget {budget}: {len(c)}")
