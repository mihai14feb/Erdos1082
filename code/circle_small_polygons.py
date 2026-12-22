"""Independent check of the case "Small regular polygons" (h = 2..10 and 12) from Zhou's note on circles.
The note works modulo a prime (a relaxation); here the search is done directly in real numbers, with cautious merging:
two distances closer than TOL are considered equal (this keeps more branches, so it cannot hide an example).
A = a subset of the vertices of the regular h-gon, |A| = t, J+1 <= t <= h, J = [h/2]; J <= k < t.
The observers lie on the lines of angle pi j/h; each has at least one radius equal to a chord.
We search for the maximum number a of points off the circle such that the total number of distances stays <= k.
The deficit 2k+2-t-a must be positive (otherwise there would exist |P| >= 2k+2).
usage: circle_small_polygons.py h1 h2 ..."""
import sys, math
from itertools import combinations
TOL = 1e-9
def add_item(D, v):
    for d in D:
        if abs(d - v) < TOL:
            return D
    return D + (v,)
def run_case(h):
    R = [2*math.cos(math.pi*i/h) for i in range(2*h)]
    J = h // 2
    squared_chords = ()
    for j in range(1, J+1):
        squared_chords = add_item(squared_chords, 2 - R[2*j])
    assert len(squared_chords) == J
    entry_count = 0; max_val = 0; deficit = 10**9
    for t in range(J+1, h+1):
        for rest in combinations(range(1, h), t-1):
            A = (0,) + rest
            if any(tuple(sorted((a-b) % h for a in A)) < A for b in A):
                continue
            for k in range(J, t):
                entry_count += 1
                rows_by_line = []; slots = []
                for j in range(h):
                    Xs = ()
                    for i in A:
                        Xs = add_item(Xs, R[(2*i-j) % (2*h)])
                    slots.append(2 - sum((2*i-j) % h == 0 for i in A))
                    radius_set = ()
                    for x in Xs:
                        for c in squared_chords:
                            disc = x*x + 4*c - 4
                            if disc < -1e-12:
                                continue
                            s = math.sqrt(max(disc, 0.0))
                            for r in ((x+s)/2, (x-s)/2):
                                if abs(r) < TOL or abs(abs(r)-1) < TOL:
                                    continue
                                radius_set = add_item(radius_set, r)
                    mono_row = []
                    for r in radius_set:
                        D = squared_chords
                        for x in Xs:
                            D = add_item(D, 1 + r*r - r*x)
                        if len(D) <= k:
                            mono_row.append((j, r, tuple(1 + r*r - r*x for x in Xs)))
                    rows_by_line.append(mono_row)
                def visit(j, point_list, D, c):
                    nonlocal max_val, deficit
                    if len(D) > k:
                        return
                    a = len(point_list) + c
                    max_val = max(max_val, a)
                    deficit = min(deficit, 2*k + 2 - len(A) - a)
                    if j >= h:
                        return
                    for seq_no in range(slots[j] - c + 1):
                        for chosen_pts in combinations(rows_by_line[j], seq_no):
                            pts = list(point_list); DD = D; ok = True
                            for (jj, r, sp) in chosen_pts:
                                for v in sp:
                                    DD = add_item(DD, v)
                                if c:
                                    DD = add_item(DD, r*r)
                                for (i2, s2) in pts:
                                    DD = add_item(DD, r*r + s2*s2 - r*s2*R[(jj-i2) % (2*h)])
                                if len(DD) > k:
                                    ok = False; break
                                pts.append((jj, r))
                            if ok:
                                visit(j+1, pts, DD, c)
                visit(0, [], squared_chords, 0)
                if min(slots) > 0:
                    visit(0, [], add_item(squared_chords, 1.0), 1)
    return entry_count, max_val, deficit
paper_vals = {2:(1,1),3:(3,1),4:(3,2),5:(7,1),6:(8,2),7:(18,1),8:(22,2),9:(55,1),10:(70,2),12:(244,2)}
for h in map(int, sys.argv[1:]):
    entry_count, max_val, deficit = run_case(h)
    print(f"h={h:2d}: entries (A,k) = {entry_count} (note: {paper_vals[h][0]}), maximum number of points outside = {max_val}, "
          f"minimum deficit = {deficit} (note, modulo p: {paper_vals[h][1]})  {'POSITIVE' if deficit > 0 else 'PROBLEM'}", flush=True)
