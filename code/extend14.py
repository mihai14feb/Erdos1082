"""The "seeded" proposition, case I, rigid seeds with 6 colours (Zhou's note "Finite", section "Eliminating seven-point seeds
at the next two orders"): S of type (14, 8) inside a P of type (20, 9). Budget 8 in S, so b = 2 new colours and 7 >= 2b + 3:
the standard search. For each component: all candidates, all sets of 7 (tables with 14 points at budget 8), then
for each table the candidates for ONE more point at budget 9 (6 would be needed to reach 20 points).
usage: extend14.py out_path num_parts part_idx [indices]
"""
import sys, itertools, time
sys.path.insert(0, 'code')
import patterns6_solve as R
import extend12 as X

def process_pattern(idx, word, out):
    comp = []
    R.solve_pattern(word, None, comp)
    q = max(int(c) for c in word) + 1
    for ci, (f, L, real) in enumerate(comp):
        K = X.NumberField(f); D = X.table_from_component(word, L); b = 8 - q
        t0 = time.time()
        cand = X.candidates(K, D, L, b, 2 * b + 3)
        tab_list = X.subsets(K, D, L, cand, 7, 8) if len(cand) >= 7 else []
        text_line = f"{idx} comp={ci} q={q} fdegree={f.degree()} real={int(real)} candidates={len(cand)} tables14={len(tab_list)}"
        ext = []
        for T in tab_list:
            L14 = X.table_colors(K, T); b9 = 9 - len(L14)
            c = X.candidates(K, T, L14, b9, 2 * b9 + 3)
            ext.append((len(L14), len(c)))
        if ext: text_line += " ext(colors,candidates)=" + ','.join(f"{a}:{c}" for a, c in ext)
        out.write(text_line + f" sec={time.time() - t0:.1f}\n"); out.flush()

if __name__ == '__main__':
    R.configure(7)
    out_path, num_parts, part_idx = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rig = []
    for l in open('results/dyadic/t7_catalog.txt'):
        p = l.split()
        if p[2] in ('ours:finitely_many', 'ours:excluded') and max(int(c) for c in p[1]) + 1 == 6: rig.append((int(p[0]), p[1]))
    if len(sys.argv) > 4: rig = [x for x in rig if x[0] in {int(v) for v in sys.argv[4].split(',')}]
    with open(out_path, 'w') as out:
        for n, (idx, word) in enumerate(rig):
            if n % num_parts == part_idx: process_pattern(idx, word, out)
