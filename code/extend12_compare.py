"""Compares my results (code/extend12.py) with Zhou's data (cases.json.gz, 'rigid'): for each rigid pattern with 5 or 6
colours, the multiset of components with (degree, no. of candidates, no. of 12-point tables, maximum of the candidates at the final extension).
usage: python -I extend12_compare.py files..."""
import sys, gzip, json, collections
cz = json.load(gzip.open('external/zhou_repo/reproduction/through23/finite/proof18/cases.json.gz', 'rt', encoding='utf8'))
ours = collections.defaultdict(list); q_of = {}; real_of = collections.defaultdict(list)
ext_hist = collections.Counter(); colors_hist = collections.Counter()
for fn in sys.argv[1:]:
    for l in open(fn):
        if l.startswith('  T') or 'no_components' in l: continue
        p = l.split()
        idx = int(p[0]); d = dict(x.split('=', 1) for x in p[1:] if '=' in x)
        q_of[idx] = int(d['q'])
        if int(d['q']) < 5: continue
        ext = []
        if 'ext(colors,candidates)' in d:
            for it in d['ext(colors,candidates)'].split(','):
                a, c = it.split(':'); ext.append(int(c)); ext_hist[int(c)] += 1; colors_hist[int(a)] += 1
        ours[idx].append((int(d['fdegree']), int(d['candidates']), int(d['tables12']), max(ext) if ext else 0))
        real_of[idx].append(int(d['real']))
num_comp = sum(len(v) for v in ours.values())
print('components (q=5,6) in mine:', num_comp, ' sum of degrees:', sum(c[0] for v in ours.values() for c in v))
print('maximum candidates:', max(c[1] for v in ours.values() for c in v))
print('components giving 12 points:', sum(1 for v in ours.values() for c in v if c[2] > 0), ' 12-point tables:', sum(c[2] for v in ours.values() for c in v))
print('tables by number of colours:', dict(colors_hist), ' by number of candidates at the final extension:', dict(sorted(ext_hist.items())))
diff_val = 0; nz = 0
for k, v in cz['rigid'].items():
    idx = int(k)
    if q_of.get(idx, 0) < 5: continue
    z = sorted((len(c[0][0]) - 1, c[1][0], c[1][1], c[1][2]) for c in v); nz += len(z)
    m = sorted(ours.get(idx, []))
    if z != m:
        diff_val += 1
        if diff_val <= 10: print('DIFFERENCE', idx, 'Zhou', z, 'ours', m)
print('components of Zhou (q=5,6):', nz, ' patterns with differences:', diff_val)
missing = [i for i in ours if str(i) not in cz['rigid']]
print('patterns in mine and not in the data of Zhou:', missing[:10])
print('components without a good real root (in mine):', sum(1 for v in real_of.values() for r in v if r == 0),
      ' of which with 12-point tables:', sum(1 for i, v in real_of.items() for r, c in zip(v, ours[i]) if r == 0 and c[2] > 0))
