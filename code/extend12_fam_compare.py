"""Compare, on each family, the results of my sieve (f12_* files) with Zhou's data (cases.json.gz, 'curves'):
the number of special components giving 12 points, the number of tables with 12 points, the generic candidates.
(The parametrizations differ, so the polynomials are not compared directly; degrees and counts are compared.)
usage: python -I extend12_fam_compare.py files..."""
import sys, gzip, json, collections
cz = json.load(gzip.open('external/zhou_repo/reproduction/through23/finite/proof18/cases.json.gz', 'rt', encoding='utf8'))
gen = {}; tab_list = collections.defaultdict(list); searched = collections.Counter(); maxc = 0; ext = collections.Counter(); colors = collections.Counter()
for fn in sys.argv[1:]:
    for l in open(fn):
        p = l.split()
        if not p: continue
        if p[0] == 'R':
            idx = int(p[1]); d = dict(x.split('=', 1) for x in p[2:] if '=' in x and not x.startswith(('g=', 'h=')))
            searched[idx] += 1; maxc = max(maxc, int(d['candidates']))
            if int(d['tables12']) > 0:
                e = [int(it.split(':')[1]) for it in d['ext(colors,candidates)'].split(',')]
                for it in d['ext(colors,candidates)'].split(','):
                    a, c = it.split(':'); ext[int(c)] += 1; colors[int(a)] += 1
                tab_list[idx].append((int(d['fdegree']), int(d['candidates']), int(d['tables12']), max(e)))
        elif p[0] not in ('T', 'G') and len(p) > 2 and p[1].startswith('q='):
            gen[int(p[0])] = int(p[2].split('=')[1])
print('families:', len(gen), ' roots searched:', sum(searched.values()), ' maximum candidates:', maxc)
print('components giving 12 points:', sum(len(v) for v in tab_list.values()), ' tables with 12 points:', sum(c[2] for v in tab_list.values() for c in v))
print('tables by number of colours:', dict(colors), ' by number of candidates at the final extension:', dict(sorted(ext.items())))
diff_val = 0
for k, v in cz['curves'].items():
    idx = int(k)
    if idx not in gen: continue
    z = sorted((len(c[0][0]) - 1, c[1][0], c[1][1], c[1][2]) for c in v['cases'] if c[1][1] > 0)
    m = sorted(tab_list.get(idx, []))
    diff_mark = '' if (z == m and v['generic'] == gen[idx]) else '   <-- DIFFERENT'
    if diff_mark: diff_val += 1
    if diff_mark or z: print(idx, 'generic Zhou/ours:', v['generic'], gen[idx], ' with 12 points Zhou:', z, ' ours:', m, diff_mark)
print('families compared:', sum(1 for k in cz['curves'] if int(k) in gen), ' different:', diff_val)
print('Zhou total on the compared families: components', sum(1 for k, v in cz['curves'].items() if int(k) in gen for c in v['cases'] if c[1][1] > 0), 'tables', sum(c[1][1] for k, v in cz['curves'].items() if int(k) in gen for c in v['cases']))
