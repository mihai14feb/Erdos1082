"""Corollary of the audit: the small odd equality configurations. For D = 4, 5, 6, 7 I determine ALL sets of 2D+1
points, with no three collinear, with at most D distances, and check that each is a regular polygon with 2D+1 vertices
(there is a cyclic order in which the squared distance depends only on the difference of the indices).
  D = 6, 7: any 12 points form a table from the list of 647 (results/dyadic/final12.txt); the candidates are added.
  D = 4, 5: any 7 points form a seed with at most D colours; 2, respectively 4, points are added at budget D.
usage: odd_equality.py out_path
"""
import sys, glob, itertools, collections
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
import families7 as F7
import extend12_fam as XF
import extend12_famK as FK
from flint import fmpq, fmpq_poly

def is_cyclic(K, T):
    """True if there is a colour whose graph is a single cycle through all points and along which
    T[i][j] depends only on the cyclic distance."""
    N = len(T)
    ch = [[K.elem_key(T[i][j]) for j in range(N)] for i in range(N)]
    for c in {ch[0][j] for j in range(1, N)}:
        vec = [[j for j in range(N) if j != i and ch[i][j] == c] for i in range(N)]
        if any(len(v) != 2 for v in vec): continue
        cycle_order = [0, vec[0][0]]
        while len(cycle_order) < N:
            a, b = vec[cycle_order[-1]]
            next_v = a if a != cycle_order[-2] else b
            if next_v in cycle_order: break
            cycle_order.append(next_v)
        if len(cycle_order) < N: continue
        if all(ch[cycle_order[i]][cycle_order[j]] == ch[cycle_order[0]][cycle_order[(j - i) % N]] for i in range(N) for j in range(N) if i != j):
            return True
    return False

def add_item(K, T, cand_idx, cand, m):
    """the table obtained by adding the chosen candidates (their spokes to the m anchors), with mutual distances from coordinates."""
    tab_list = X.subsets(K, T, X.table_colors(K, T), [cand[i] for i in cand_idx], len(cand_idx), 99)
    return tab_list

R.configure(7)
words_by_id = {int(l.split()[0]): l.split()[1] for l in open('results/dyadic/t7_catalog.txt')}
status_tag = {int(l.split()[0]): l.split()[2] for l in open('results/dyadic/t7_catalog.txt')}
out = open(sys.argv[1], 'w')
results_list = collections.Counter()

def from_12(D_target):
    """D = 6: tables with 6 colours + 1 candidate at budget 6;  D = 7: tables + 3 candidates at budget 7."""
    how_many = 2 * D_target + 1 - 12
    for l in open('results/dyadic/final12.txt'):
        p = l.split()
        if len(p) < 6 or not p[-1].startswith('pairs_at6='): continue
        d = dict(x.split('=', 1) for x in p if '=' in x)
        ncand = int(d['candidates6'] if D_target == 6 else d['candidates7'])
        if int(d['colors']) > D_target or ncand < how_many: continue
        # rebuild the table
        if p[0] == 'rigid':
            idx, ci, seq_no = int(p[1]), int(d['comp']), int(d['seq_no'])
            comp = []; R.solve_pattern(words_by_id[idx], None, comp); f, L, real = comp[ci]
            K = X.NumberField(f); Dm = X.table_from_component(words_by_id[idx], L)
        elif p[0] == 'family' and p[1] == '715':
            idx, seq_no = 715, int(d['seq_no'])
            mm, L = FK.family_K(715); B = FK.BaseK()
            (h, uh, th), = FK.decompose(fmpq_poly([1, 1]))
            K = X.NumberField(h); L = [B.project(x, h, uh, th) for x in L]; Dm = X.table_from_component(words_by_id[idx], L)
        elif p[0] == 'family':
            idx, seq_no = int(p[1]), int(d['seq_no'])
            g = fmpq_poly([fmpq(*map(int, x.split('/'))) if '/' in x else fmpq(int(x)) for x in d['g'].strip('[]').split(',')])
            fam = F7.family(words_by_id[idx]); L = [-c for c in fam['colors']] if fam is not None else F7.special_family(idx)
            K = X.NumberField(g); L = [x % g for x in L]; Dm = X.table_from_component(words_by_id[idx], L)
        else:
            h = int(d['polygon']); f = fmpq_poly([1, -2, -1, 1]) if h == 14 else fmpq_poly([1, 4, -4, -1, 1])
            K = X.NumberField(f); u = fmpq_poly([0, 1]); Tj = [fmpq_poly([2]), u]
            for j in range(2, h): Tj.append((u * Tj[-1] - Tj[-2]) % f)
            vertex_list = [v for v in range(h) if v not in ((1, 8) if h == 14 else (1, 6, 11))]
            T12 = [[(2 - Tj[abs(a - c)]) % f for c in vertex_list] for a in vertex_list]
            idx = None
        if idx is not None:
            b = 7 - len(L)
            cand = X.candidates(K, Dm, L, b, 2 * b + 3)
            T12 = X.subsets(K, Dm, L, cand, 5, 7)[seq_no]
        L12 = X.table_colors(K, T12); b = D_target - len(L12)
        c = X.candidates(K, T12, L12, b, 2 * b + 3)
        tab_list = X.subsets(K, T12, L12, c, how_many, D_target)
        for T in tab_list:
            ok = is_cyclic(K, T)
            results_list[(D_target, ok)] += 1
            out.write(f"D={D_target} from {' '.join(p[:4])}: {len(T)} points, {len(X.table_colors(K, T))} colours, regular_polygon={ok}\n"); out.flush()

def from_7(D_target):
    how_many = 2 * D_target + 1 - 7
    def test(K, T):
        ok = is_cyclic(K, T); results_list[(D_target, ok)] += 1
        return f"point_list={len(T)} colors={len(X.table_colors(K, T))} regular_polygon={ok}"
    for idx in sorted(words_by_id):
        q = max(int(ch) for ch in words_by_id[idx]) + 1
        if q > D_target: continue
        if status_tag[idx] in ('ours:finitely_many', 'ours:excluded'):
            comp = []; R.solve_pattern(words_by_id[idx], None, comp)
            for ci, (f, L, real) in enumerate(comp):
                K = X.NumberField(f); Dm = X.table_from_component(words_by_id[idx], L); b = D_target - q
                cand = X.candidates(K, Dm, L, b, 2 * b + 3)
                tab_list = X.subsets(K, Dm, L, cand, how_many, D_target) if len(cand) >= how_many else []
                out.write(f"D={D_target} seed_case {idx} comp={ci} q={q} candidates={len(cand)} subsets={len(tab_list)}" + ''.join(' [' + test(K, T) + ']' for T in tab_list) + "\n"); out.flush()
        elif status_tag[idx] == 'ours:flex':
            fam = F7.family(words_by_id[idx]); L = [-c for c in fam['colors']] if fam is not None else F7.special_family(idx)
            assert L is not None, 'family over a number field with few colours'
            out.write(f"D={D_target} family {idx} q={q}:\n")
            XF.sieve(idx, words_by_id[idx], L, out, how_many=how_many, budget=D_target, on_table=test)

from_7(4); from_7(5); from_12(6); from_12(7)
out.write("\nsummary (D, regular polygon) -> number of tables: " + str(dict(sorted(results_list.items()))) + "\n")
out.close()
print(open(sys.argv[1]).read()[-400:])
