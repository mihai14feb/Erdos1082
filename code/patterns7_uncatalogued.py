"""The 7-point patterns obtained by gluing (code/patterns7_merge.cpp) that are NOT in the catalogue L7.json must be
non-realizable: they are passed through my solver (code/patterns6_solve.py at 7 points). Expected: all 'zero' or 'excluded'.
usage: patterns7_uncatalogued.py in_path out_path num_parts part_idx"""
import sys
sys.path.insert(0, 'code')
import patterns6_solve as R
R.configure(7)
in_path, out_path, num_parts, part_idx = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
ws = [l.strip() for l in open(in_path) if l.strip()]
with open(out_path, 'w') as out:
    for i, w in enumerate(ws):
        if i % num_parts != part_idx: continue
        try: st, r = R.solve_pattern(w)
        except Exception as e: st, r = 'ERROR:' + type(e).__name__, -1
        out.write(f"{w} {st} {r}\n"); out.flush()
