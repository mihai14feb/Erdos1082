"""Groups the tables of results/h1/bench12.txt by fingerprint (q, K, Z0, T, perfect_pts, reflections, mirror_lines, profiles)
and writes the distinct configurations (as fingerprints) with their multiplicity and their 11-point deletions.
usage: python code/h1/bench12_summary.py results/h1/bench12.txt"""
import sys, collections
line_coeffs = open(sys.argv[1], encoding='utf-8').read().split('\n')
groups_by_key = collections.OrderedDict()
i = 0
while i < len(line_coeffs):
    l = line_coeffs[i]
    if '|' in l and l.split()[0] in ('rigid', 'family', 'no_seed'):
        et, results_list = l.split(' | ')
        prof = line_coeffs[i + 1].strip()
        st = line_coeffs[i + 2].strip()
        k = results_list + ' || ' + prof
        s11 = collections.Counter(x.strip() for x in st.split(':', 1)[1].split(';'))
        g = groups_by_key.setdefault(k, dict(seq_no=0, et=[], s11=collections.Counter()))
        g['seq_no'] += 1; g['et'].append(et)
        g['s11'] = s11
        i += 3
    else:
        i += 1
for n, (k, g) in enumerate(sorted(groups_by_key.items(), key=lambda x: -x[1]['seq_no'])):
    print(f"[{n}] x{g['seq_no']}  {k}")
    print(f"     example: {g['et'][0]}")
    print(f"     deletions: {dict(g['s11'])}")
print(f"fingerprints distinct_vals: {len(groups_by_key)}")
