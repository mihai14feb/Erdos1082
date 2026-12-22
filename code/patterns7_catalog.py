"""Independent check of the solution of the patterns with 7 points from the catalogue L7.json (Zhou's note "Finite", section
"Solving the seven-point patterns"), with my solver (code/patterns6_solve.py, switched to 7 points).
For each pattern of the catalogue I compare with Zhou's data (cases.json.gz): 'dimensions', 'rigid' (1887), 'curves' (45).
The direction that matters for correctness: every real solution found by me must be in Zhou's list, and a pattern
excluded by Zhou must be excluded by me as well.
usage: patterns7_catalog.py num_parts part_idx out_path"""
import sys, gzip, json, itertools
sys.path.insert(0, 'code')
import patterns6_solve as R
from flint import fmpq, fmpq_poly, fmpz_poly, arb, ctx
R.configure(7)
cat = json.load(open('external/amit_L7/L7.json'))['patterns']
cz = json.load(gzip.open('external/zhou_repo/reproduction/through23/finite/proof18/cases.json.gz', 'rt', encoding='utf8'))
def zhou_solutions(comp):
    """numerical values of the colours at the real roots of Zhou's component [f, L]."""
    f = [fmpq(x) for x in comp[0]]; L = [[fmpq(x) for x in l] for l in comp[1]]
    fp = fmpq_poly(f); fz = fmpz_poly([int(c) for c in (fp * fp.denom()).coeffs()])
    out = []
    ctx.prec = 128
    for rt, _ in fz.complex_roots():
        if rt.imag == 0:
            x = rt.real; vals = []
            for l in L:
                v = arb(0)
                for c in reversed(l): v = v * x + arb(c.p) / arb(c.q)
                vals.append(float(v.mid()))
            out.append(vals)
    return out
num_parts, part_idx, out_path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
with open(out_path, 'w') as out:
    for idx, pat in enumerate(cat):
        if idx % num_parts != part_idx: continue
        w = ''.join(map(str, pat))
        det = []
        try:
            st, r = R.solve_pattern(w, det)
        except Exception as e:
            st, r = 'ERROR:' + type(e).__name__, -1
        key = str(idx)
        zhou_status = 'rigid' if key in cz['rigid'] else ('on_curve' if key in cz['curves'] else 'excluded')
        coverage = ''
        if st == 'finitely_many' and zhou_status == 'rigid':
            zs = [v for comp in cz['rigid'][key] for v in zhou_solutions(comp[0])]
            missing = 0
            for v in det:
                if not any(len(z) == len(v) and max(abs(a - b) for a, b in zip(z, v)) < 1e-9 * max(1, max(abs(a) for a in v)) for z in zs): missing += 1
            coverage = f"my_solutions={len(det)} missing_from_Zhou={missing}"
        out.write(f"{idx} {w} ours:{st} r={r} Zhou:{zhou_status} zhou_dim={cz['dimensions'][idx]} {coverage}\n"); out.flush()
