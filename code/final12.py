"""The final checks on all the 12-point tables found by my searches (rigid seeds with 5-6 colours, one-parameter
families, the two seedless models). For each table:
  - candidates for ONE more point at budget 10 (the 12-point theorem: at most 4, hence |P| <= 16);
  - sets of 4 more points at budget 7 (order 16) and pairs at budget 6 (order 14): there must be none;
  - the number of colours (order 12: no table with at most 5 colours).
The tables are rebuilt from the components/roots marked in the result files (the same search, only there).
usage: final12.py output
"""
import sys, glob, collections, itertools
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X
import families7 as F7
import extend12_famK as FK
from flint import fmpq, fmpq_poly

R.configure(7)
words_by_id = {int(l.split()[0]): l.split()[1] for l in open('results/dyadic/t7_catalog.txt')}
out = open(sys.argv[1], 'w')
stat = collections.Counter(); hist10 = collections.Counter(); colors = collections.Counter(); bad_list = []

def report(label, K, T):
    q, n10, n7, n16, n6, n14 = X.final_checks(K, T)
    out.write(f"{label} colors={q} candidates10={n10} candidates7={n7} subsets4_at7={n16} candidates6={n6} pairs_at6={n14}\n"); out.flush()
    stat['table_list'] += 1; hist10[n10] += 1; colors[q] += 1
    if n10 > 4 or n16 > 0 or n14 > 0 or q < 6: bad_list.append(label)

# 1. rigid seeds (q = 5, 6)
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
stat['rigid_cases'] = stat['table_list']

# 2. families over Q (conics and special rational values)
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

# 3. family 715 at t = -1 (the only root with tables from the two families over number fields)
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
stat['families'] = stat['table_list'] - stat['rigid_cases']

# 4. the seedless models: the regular 14-gon without vertices 1, 8 and the regular 15-gon without 1, 6, 11
for h, f, removed_vertices in ((14, fmpq_poly([1, -2, -1, 1]), (1, 8)), (15, fmpq_poly([1, 4, -4, -1, 1]), (1, 6, 11))):
    K = X.NumberField(f); u = fmpq_poly([0, 1])
    Tj = [fmpq_poly([2]), u]
    for j in range(2, h): Tj.append((u * Tj[-1] - Tj[-2]) % f)
    assert (Tj[h - 1] - Tj[1]).is_zero() and (Tj[h // 2 + 1] - Tj[h - h // 2 - 1]).is_zero()      # u = 2cos(2 pi j0/h): T_j periodic
    vertex_list = [v for v in range(h) if v not in removed_vertices]
    T = [[(2 - Tj[abs(a - c)]) % f for c in vertex_list] for a in vertex_list]
    report(f"no_seed polygon={h}", K, T)

out.write(f"\ntotal tables: {stat['table_list']} (rigid {stat['rigid_cases']}, families {stat['families']}, without seed {stat['table_list'] - stat['rigid_cases'] - stat['families']})\n")
out.write(f"by number of colours: {dict(sorted(colors.items()))}\n")
out.write(f"by number of candidates at budget 10: {dict(sorted(hist10.items()))}\n")
out.write(f"tables violating some condition (candidates10 > 4, sets of 4 at budget 7, pairs at budget 6, fewer than 6 colours): {len(bad_list)} {bad_list[:5]}\n")
out.close()
print(open(sys.argv[1]).read()[-600:])
