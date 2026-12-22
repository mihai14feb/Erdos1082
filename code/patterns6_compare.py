"""Compare the verdict of my solver (code/patterns6_solve.py) with the list of patterns with 6 points kept by Zhou (six.json.gz).
Zhou's keys are brought to my canonical form (lexicographic minimum over all 720 permutations).
usage:     patterns6_compare.py sample_mode N1 N2 file        -> writes a sample: N1 keys of Zhou + N2 patterns excluded by them
           patterns6_compare.py verdict result_files...    -> compare"""
import sys, gzip, json, itertools, random
PER = list(itertools.combinations(range(6), 2)); IDX = {p: i for i, p in enumerate(PER)}
PERMS = list(itertools.permutations(range(6)))
TAB = [[IDX[(min(p[i], p[j]), max(p[i], p[j]))] for (i, j) in PER] for p in PERMS]
def canon(w):
    best = None
    for t in TAB:
        ren = {}; out = []
        for e in t:
            c = w[e]
            if c not in ren: ren[c] = str(len(ren))
            out.append(ren[c])
        s = ''.join(out)
        if best is None or s < best: best = s
    return best
zhou = json.load(gzip.open('external/zhou_repo/reproduction/through23/finite/next20/six.json.gz', 'rt', encoding='utf8'))
zc = {canon(k): v for k, v in zhou.items()}
assert len(zc) == len(zhou)
if sys.argv[1] == 'sample_mode':
    n1, n2, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    my_list = [l.strip() for l in open('results/dyadic/patterns6_list.txt')]
    ms = set(my_list)
    print("Zhou's keys are all in my list:", all(k in ms for k in zc), len(zc))
    random.seed(7)
    a = random.sample(sorted(zc), n1); b = random.sample([w for w in my_list if w not in zc], n2)
    open(out, 'w').write('\n'.join(a + b) + '\n')
else:
    from collections import Counter
    c = Counter(); bad_list = []
    for fn in sys.argv[2:]:
        for l in open(fn):
            w, st, r = l.split()
            in_zhou = w in zc
            zhou_status = None if not in_zhou else ('flex' if zc[w][1] is None else 'finitely_many')
            c[(('Zhou:' + zhou_status) if in_zhou else 'Zhou:excluded', 'ours:' + st)] += 1
            if not in_zhou and st in ('finitely_many', 'flex') or st.startswith('ERROR'): bad_list.append((w, st, r))
    for k, v in sorted(c.items()): print(k, v)
    print("patterns excluded by Zhou but kept by me (or errors):", len(bad_list), bad_list[:12])
