"""The abstract model of hypothesis H1: the edges of K_N (N = 2D+1) coloured with exactly D colours (colour = distance),
with the local rules satisfied by every planar set with no three collinear points:
  (M) for every pair {a,b}: at most 2 points p with colour(a,p) = colour(b,p)   [the perpendicular bisector has at most 2 points];
  (W) for all a != b and colours (i,j): at most 2 points p with colour(a,p) = i and colour(b,p) = j   [two circles];
  (K4) no monochromatic K_4   [there are no 4 equidistant points in the plane].
Question: is there such a colouring with at most `maxperf` perfect vertices (all colour degrees equal to 2)?
usage: abstract_sat.py N maxperf [seconds] [rules: MWK by default]
"""
import sys, itertools, time
from ortools.sat.python import cp_model

N = int(sys.argv[1]); maxperf = int(sys.argv[2]); time_limit = float(sys.argv[3]) if len(sys.argv) > 3 else 600
rule_set = sys.argv[4] if len(sys.argv) > 4 else 'MWK'
D = (N - 1) // 2
M = cp_model.CpModel()
x = {}
for a, b in itertools.combinations(range(N), 2):
    for c in range(D): x[a, b, c] = x[b, a, c] = M.NewBoolVar(f"x{a}_{b}_{c}")
    M.AddExactlyOne(x[a, b, c] for c in range(D))
for c in range(D): M.AddBoolOr(x[a, b, c] for a, b in itertools.combinations(range(N), 2))      # exactly D colours
# colour symmetry breaking: the colours of the edges at vertex 0 appear in order of first occurrence
M.Add(x[0, 1, 0] == 1)
for k in range(2, N):
    for c in range(1, D):
        # colour c on (0,k) requires colour c-1 on some (0,j), j < k
        M.AddBoolOr([x[0, k, c].Not()] + [x[0, j, c - 1] for j in range(1, k)])
if 'W' in rule_set or 'M' in rule_set:
    for a, b in itertools.combinations(range(N), 2):
        rest = [p for p in range(N) if p not in (a, b)]
        z = {}
        for p in rest:
            for i in range(D):
                for j in range(D):
                    if ('W' in rule_set) or i == j:
                        v = M.NewBoolVar(""); z[p, i, j] = v
                        M.AddBoolAnd([x[a, p, i], x[b, p, j]]).OnlyEnforceIf(v)
                        M.AddBoolOr([x[a, p, i].Not(), x[b, p, j].Not(), v])
        if 'W' in rule_set:
            for i in range(D):
                for j in range(D): M.Add(sum(z[p, i, j] for p in rest) <= 2)
        if 'M' in rule_set:
            M.Add(sum(z[p, i, i] for p in rest for i in range(D)) <= 2)
if 'K' in rule_set:
    for q in itertools.combinations(range(N), 4):
        for c in range(D):
            M.AddBoolOr([x[a, b, c].Not() for a, b in itertools.combinations(q, 2)])
perf = []
for v in range(N):
    pv = M.NewBoolVar(f"perf{v}"); perf.append(pv)
    strong_items = []
    for c in range(D):
        g = M.NewBoolVar("")
        deg = sum(x[v, u, c] for u in range(N) if u != v)
        M.Add(deg >= 3).OnlyEnforceIf(g); M.Add(deg <= 2).OnlyEnforceIf(g.Not())
        strong_items.append(g)
        M.Add(deg == 2).OnlyEnforceIf(pv)
    M.AddBoolOr(strong_items + [pv])                 # not perfect => some degree >= 3
M.Add(sum(perf) <= maxperf)
S = cp_model.CpSolver(); S.parameters.max_time_in_seconds = time_limit; S.parameters.num_workers = 2
t0 = time.time(); st = S.Solve(M)
print(f"N={N} D={D} rule_set={rule_set} maxperf={maxperf}: {S.StatusName(st)} in {time.time() - t0:.1f}s")
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    col = [[next(c for c in range(D) if S.Value(x[a, b, c])) if a != b else '.' for b in range(N)] for a in range(N)]
    for r in col: print(' '.join(str(v) for v in r))
    print('perfect vertices:', [v for v in range(N) if S.Value(perf[v])])
    print('profiles:', [sorted((sum(1 for u in range(N) if u != v and col[v][u] == c) for c in range(D)), reverse=True) for v in range(N)])
