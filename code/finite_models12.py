"""Zhou's note "Finite", section "Twelve points with at most seven distances": the 8 rank tables found for
12 diameter endpoints with at most 7 distances (K = 7, s = 2) should be: 5 of the regular 14-gon without vertices 1 and 8
and 3 of the regular 15-gon without 1, 6, 11 (up to rotation and reflection). I check by comparing with the rank tables of the models."""
import math, itertools
found_set = {tuple(map(int, l.split()[1:])) for l in open('results/dyadic/finite_12_7.txt')}
def model_tables(N, removed_vertices):
    idx = [i for i in range(N) if i not in removed_vertices]
    n = len(idx)
    pts = [complex(math.cos(2*math.pi*i/N), math.sin(2*math.pi*i/N)) for i in idx]
    results_list = set()
    for rot in range(n):
        for mirrored in (1, -1):
            q = [pts[(rot + mirrored*t) % n] for t in range(n)]
            d = {(a, b): round(abs(q[a]-q[b]), 9) for a in range(n) for b in range(a+1, n)}
            val = sorted(set(d.values()))
            # the ranks: the order of the distances, with gaps allowed; the model has exactly len(val) distances
            if len(val) > 7: continue
            # all increasing injections of the len(val) distances into {1..7} with smallest = 1 and largest = 7
            for chosen in itertools.combinations(range(2, 7), len(val)-2):
                rank_val = dict(zip(val, (1,) + chosen + (7,)))
                t = tuple(rank_val[d[(a, b)]] for a in range(n) for b in range(a+1, n))
                if t[0] == 1: results_list.add(t)      # R(0,1) = 1
    return results_list
m14 = model_tables(14, {1, 8}); m15 = model_tables(15, {1, 6, 11})
print("tables found by the enumeration:", len(found_set))
print("among them, of the 14-gon without {1,8}:", len(found_set & m14), "  of the 15-gon without {1,6,11}:", len(found_set & m15),
      "  unexplained:", len(found_set - m14 - m15))
