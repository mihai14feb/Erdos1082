"""The arithmetic condition of a complete mirror (round 7).
If S = {p} + D pairs symmetric with respect to a line, with distinct heights, then the palette P = {d_1<...<d_D} satisfies
      for every i != j :  d_i d_j = d_k^2 - d_l^2  with d_k, d_l in P.      (AL)
Rigorous exhaustive search (interval arithmetic, bisection) over all palettes with d_D = 1 for small D:
only small boxes around the solutions remain; they are grouped and compared with the palette of the regular polygon with 2D+1 sides.
usage: python code/h1/palette_products.py D [final_width]"""
import sys, itertools
import numpy as np

def box_filter(lo, hi, D):
    """lo, hi: (m, D) with column D-1 = 1. Keeps the boxes in which every product meets a difference of squares."""
    e = 1e-12
    m = lo.shape[0]
    ok = np.ones(m, bool)
    for i in range(D - 1):                      # strict order: d_i < d_{i+1} must be possible
        ok &= lo[:, i] < hi[:, i + 1] + e
    diff_val = [(lo[:, k] ** 2 - hi[:, l] ** 2, hi[:, k] ** 2 - lo[:, l] ** 2) for k in range(D) for l in range(k)]
    for i in range(D):
        for j in range(i):
            a = lo[:, i] * lo[:, j]; b = hi[:, i] * hi[:, j]
            g = np.zeros(m, bool)
            for (x, y) in diff_val:
                g |= (x <= b + e) & (y >= a - e)
            ok &= g
    return ok

def search(D, eps, eps0):
    """d_1 >= eps0 (the palettes with d_1 -> 0 are treated separately)"""
    lo = np.zeros((1, D)); hi = np.ones((1, D)); lo[:, D - 1] = 1; lo[:, 0] = eps0; lo[:, :] = np.maximum(lo, eps0)
    step_size = 0; final = []
    box_stack = [(lo, hi)]
    LIM = 400000
    while box_stack:
        lo, hi = box_stack.pop()
        ok = box_filter(lo, hi, D); lo = lo[ok]; hi = hi[ok]
        if len(lo) == 0: continue
        w = hi - lo
        large_mask = w.max(axis=1) > eps
        if (~large_mask).any(): final.append((lo[~large_mask], hi[~large_mask]))
        lo = lo[large_mask]; hi = hi[large_mask]; w = w[large_mask]
        if len(lo) == 0: continue
        ax = w.argmax(axis=1); r = np.arange(len(lo)); mid = (lo[r, ax] + hi[r, ax]) / 2
        h1 = hi.copy(); h1[r, ax] = mid; l2 = lo.copy(); l2[r, ax] = mid
        lo = np.concatenate([lo, l2]); hi = np.concatenate([h1, hi])
        step_size += 1
        for s in range(0, len(lo), LIM): box_stack.append((lo[s:s + LIM], hi[s:s + LIM]))
    return final

if __name__ == '__main__':
    D = int(sys.argv[1]); eps = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-4
    eps0 = float(sys.argv[3]) if len(sys.argv) > 3 else 0.02
    fin = search(D, eps, eps0)
    N = 2 * D + 1
    reg = sorted(np.sin(np.pi * i / N) for i in range(1, D + 1)); reg = np.array(reg) / reg[-1]
    print(f"D={D} eps={eps} d1>={eps0}; palette of the regular polygon with {N} sides:", np.round(reg, 5))
    if not fin: print("no box"); sys.exit()
    lo = np.concatenate([f[0] for f in fin]); hi = np.concatenate([f[1] for f in fin])
    c = (lo + hi) / 2
    print("final boxes:", len(c))
    group_list = []
    for x in c:
        for g in group_list:
            if np.abs(g[-1] - x).max() < 30 * eps: g.append(x); break
        else: group_list.append([x])
    for g in group_list[:60]:
        m = np.mean(g, axis=0)
        print("  solution ~", np.round(m, 5), "boxes", len(g), " = REGULAR" if np.abs(m - reg).max() < 30 * eps else "")
    print("group_list:", len(group_list))
