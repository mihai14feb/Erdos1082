# Numerical check (sanity control, NOT a proof) of the key lemma of Theorem B
# and of the deletion identity of direction A.
#
# Lemma: V = regular polygon with h vertices on the unit circle, symmetric about the real axis
# (angles 2*pi*(j+eps)/h, eps in {0, 1/2}), b = t on the real axis, t != 0, |t| != 1.
# f(j) = |b - v_j|^2 = t^2 + 1 - 2 t cos(phi_j). The squared chords: c_l = 2 - 2 cos(2 pi l / h).
# Claim: there are no two "good steps" j->j+1 (both classes matched to chords, consecutive chord
# indices) with the same shift sigma = pi(j) - j (t>0) or tau = pi(j) + j (t<0).
# In particular there are no three consecutive classes with consecutive chords.
import math, itertools, random, sys

TOL = 1e-9

def verify_lemma(hmax):
    maxpot = 0
    counterexamples = []
    for h in range(5, hmax + 1):
        L = h // 2
        chords = [2 - 2 * math.cos(2 * math.pi * l / h) for l in range(1, L + 1)]
        for eps in ([0.0, 0.5] if h % 2 == 0 else [0.0]):
            num_classes = (h // 2 + 1) if eps == 0 else h // 2
            phis = [2 * math.pi * (j + eps) / h for j in range(num_classes)]
            cands = set()
            for ph in phis:
                c = math.cos(ph)
                for cl in chords:
                    disc = c * c - 1 + cl
                    if disc < -TOL:
                        continue
                    r = math.sqrt(max(disc, 0.0))
                    for t in (c + r, c - r):
                        if abs(t) > 1e-6 and abs(abs(t) - 1) > 1e-6:
                            cands.add(round(t, 12))
            for t in cands:
                pi = {}
                for j, ph in enumerate(phis):
                    fj = t * t + 1 - 2 * t * math.cos(ph)
                    for l, cl in enumerate(chords, start=1):
                        if abs(fj - cl) < 1e-8:
                            pi[j] = l
                maxpot = max(maxpot, len(pi))
                # good steps
                shifts = []
                for j in range(num_classes - 1):
                    if j in pi and j + 1 in pi:
                        if t > 0 and pi[j + 1] == pi[j] + 1:
                            shifts.append(pi[j] - j)
                        if t < 0 and pi[j + 1] == pi[j] - 1:
                            shifts.append(pi[j] + j)
                if len(shifts) != len(set(shifts)):
                    counterexamples.append((h, eps, t, pi))
    return maxpot, counterexamples

def collinear_count(a, b, c):
    return abs((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) < 1e-9

def m_med(P, a, b):
    cnt = 0
    for p in P:
        if p is a or p is b:
            continue
        if abs(math.dist(p, a) - math.dist(p, b)) < 1e-9:
            cnt += 1
    return cnt

def k2_k0(P):
    k2 = k0 = 0
    for a, b in itertools.combinations(P, 2):
        m = m_med(P, a, b)
        assert m <= 2
        if m == 2:
            k2 += 1
        elif m == 0:
            k0 += 1
    return k2 - k0

def verify_identity_A(num_tests, seed=1):
    rnd = random.Random(seed)
    for _ in range(num_tests):
        N = rnd.choice([9, 11, 13, 15])
        V = [(math.cos(2 * math.pi * j / N), math.sin(2 * math.pi * j / N)) for j in range(N)]
        # subset of the odd polygon plus a few points on a rotated concentric circle
        P = rnd.sample(V, rnd.randint(N - 3, N))
        M = rnd.choice([N, 2 * N])
        rho = rnd.choice([0.5, 0.7, 1.3])
        W = [(rho * math.cos(2 * math.pi * (j + 0.5) / M), rho * math.sin(2 * math.pi * (j + 0.5) / M))
             for j in range(M)]
        for w in rnd.sample(W, 3):
            if all(not collinear_count(x, y, w) for x, y in itertools.combinations(P, 2)):
                P.append(w)
        n = len(P)
        left_side = sum(k2_k0([x for x in P if x is not q]) for q in P)
        right_side = (n - 3) * k2_k0(P) - n * (n - 1) // 2
        assert left_side == right_side, (n, left_side, right_side)
    return True

if __name__ == "__main__":
    hmax = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    maxpot, counterexamples = verify_lemma(hmax)
    print("h <=", hmax, ": max classes matched to chords for one t =", maxpot)
    print("pairs of good steps with the same shift:", len(counterexamples))
    for c in counterexamples[:5]:
        print("  ", c)
    print("deletion identity (A):", verify_identity_A(40))
