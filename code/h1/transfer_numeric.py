# Numerical tests for the fourth round (transfers). These are NOT proofs.
#
# (a) Hits on chords: V = regular polygon with h vertices on the unit circle, symmetric about the real axis,
#     b = t on the real axis (t != 0, |t| != 1). How many vertex classes {v_j, v_-j} are at a distance equal to a
#     chord of V? Maximum over all candidate t (t obtained from f(j) = c_l for some (j, l)).
# (b) Infinitesimal rigidity of the regular polygon as a coloured structure: the map
#     (x in R^{2N}, s in R^D) -> (|x_p - x_q|^2 - s_{c(pq)})_{p<q}. Rank of the Jacobian versus 2N + D - 4
#     (4 = rigid motions + scaling). Maximal rank = locally isolated up to similarity.
import sys, math
import numpy as np

def hits(hmax, hmin=5):
    results_list = {}
    for h in range(hmin, hmax + 1):
        L = h // 2
        chords = np.sort(2 - 2 * np.cos(2 * np.pi * np.arange(1, L + 1) / h))
        best = (0, None, None)
        for eps in ([0.0, 0.5] if h % 2 == 0 else [0.0]):
            ncl = (h // 2 + 1) if eps == 0 else h // 2
            phis = 2 * np.pi * (np.arange(ncl) + eps) / h
            c = np.cos(phis)
            disc = c[:, None] ** 2 - 1 + chords[None, :]
            ok = disc >= -1e-12
            r = np.sqrt(np.clip(disc, 0, None))
            ts = np.concatenate([(c[:, None] + r)[ok], (c[:, None] - r)[ok]])
            ts = ts[(np.abs(ts) > 1e-6) & (np.abs(np.abs(ts) - 1) > 1e-6)]
            ts = np.unique(np.round(ts, 10))
            for t in ts:
                f = t * t + 1 - 2 * t * c
                idx = np.searchsorted(chords, f)
                hit = np.zeros(ncl, dtype=bool)
                for d in (-1, 0):
                    k = np.clip(idx + d, 0, L - 1)
                    hit |= np.abs(chords[k] - f) < 1e-8
                nh = int(hit.sum())
                if nh > best[0]:
                    best = (nh, float(t), eps)
        results_list[h] = best
    return results_list

def rigidity_rank(N):
    D = (N - 1) // 2
    x = np.array([[math.cos(2 * math.pi * j / N), math.sin(2 * math.pi * j / N)] for j in range(N)])
    rows = []
    for p in range(N):
        for q in range(p + 1, N):
            row = np.zeros(2 * N + D)
            dvec = x[p] - x[q]
            row[2 * p:2 * p + 2] = 2 * dvec
            row[2 * q:2 * q + 2] = -2 * dvec
            k = min((q - p) % N, (p - q) % N)  # class 1..D
            row[2 * N + k - 1] = -1
            rows.append(row)
    J = np.array(rows)
    return np.linalg.matrix_rank(J, tol=1e-9), 2 * N + D - 4

if __name__ == "__main__":
    hmax = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    results_list = hits(hmax)
    mx = max(v[0] for v in results_list.values())
    print(f"(a) h <= {hmax}: maximum number of classes hit on chords = {mx}")
    for h, v in results_list.items():
        if v[0] >= mx - 1:
            print(f"    h={h}: {v[0]} classes, t={v[1]:.6f}, eps={v[2]}")
    # distribution of the maxima for large h
    large_ones = [v[0] for h, v in results_list.items() if h >= 60]
    if large_ones:
        print(f"    for 60 <= h <= {hmax}: maximum {max(large_ones)}, frequencies", {k: large_ones.count(k) for k in sorted(set(large_ones))})
    print("(b) infinitesimal rigidity of the regular polygon (rank, 2N+D-4):")
    for N in range(5, 42, 2):
        r, goal_val = rigidity_rank(N)
        print(f"    N={N}: rank {r}, maximum possible {goal_val}, {'isolated' if r == goal_val else 'NOT isolated'}")
