# NUMERICAL (not a proof): how large Bhowmick's constant (HAL hal-05864246) can become by
# optimising the thresholds and the parameters pointwise in y, keeping exactly the lemmas of 2.4, 3.2, 4.2, 4.3.
# asymptotic gain: D > (1/3 + beta/(3(1+a1))) n
import numpy as np, sys, time
C4 = (333823/626175, 395776/626175); C20 = (0.53269, 0.6340)
hs = np.linspace(.01, .24, 30)[:, None]; fr = np.linspace(.02, 1, 40)[:, None]
def margin_of(a, b, y, C=C4, use_three=False):
    y = np.atleast_1d(y); eta = np.maximum((b-(a-b)*y)*(1+y), 1e-12); H = a*(1+y)+y/2; t0 = .25-H; R = .25-2*H; E = eta+y/2
    bad = R <= 1e-3; R = np.where(bad, 1e-3, R); t0 = np.maximum(t0, 1e-3); kap = 1+np.sqrt(1/(4*R))
    V = 1+(1+E/R)/(4*t0)+2*E/t0*(kap-1)
    def J(s):
        vm = (s-kap*y)/(2*np.maximum(y, 1e-12)); ok = vm > 0; vm = np.clip(vm, 1e-9, 6); v = fr*vm
        return np.where(ok, ((s*V+v*v*(s-2*y*v))/(2*v*(s-y*v)**2)).min(0), np.inf)
    def basis_obj(k):
        lim = R/(t0*4.0**k)-2*hs**2/(2-hs**2); M = np.where(lim > 0, np.ceil(np.sqrt(1936*(1+hs)/(49*np.maximum(lim, 1e-12)))), np.inf); M = np.maximum(M, 3)
        w = hs*t0-y/2; f = np.where(w > 0, np.maximum(1-eta/np.maximum(w, 1e-12), 0), 0); return (f*f/(M-1)).max(0)
    J0, J1 = J(R), J(R/4); L = 5/9*(1-eta-3*y)-eta*(J0+2/3*J1)+4/9*basis_obj(2)
    if use_three: L = np.fmax(L, 19/27*(1-eta-3*y)-eta*(J0+2/3*J1+4/9*J(R/16))+8/27*basis_obj(3))
    m = L-C[0]-C[1]*(E/t0)**2/(1+np.sqrt(R/t0))**2; return np.where(bad, -1, m)
def reaches(a, b, y0, **k):
    ym = b/(a-b)
    if ym <= y0: return ym, True
    y = np.linspace(y0, ym, 90); m = margin_of(a, b, y, **k); r = np.nonzero(~(m > 0))[0]
    return (ym, True) if len(r) == 0 else (y[max(r[0]-1, 0)], False)
def succeeds(b, a1, thresholds, **k):
    Y, ok = reaches(a1, b, 0., **k); a = a1; a_sequence = [a1]
    for _ in range(thresholds-1):
        if ok or Y <= 0: break
        best = None
        for a2 in np.linspace(.2, .98, 40)*a:
            b2 = b-(a-a2)*Y/(1+Y)
            if not 0 < b2 < a2: continue
            Y2, ok2 = reaches(a2, b2, Y, **k); c = (ok2, Y2 if not ok2 else 1, a2, b2)
            if best is None or c > best: best = c
        if best is None or (not best[0] and best[1] <= Y): return False, a_sequence
        ok, Y, a, b = best; a_sequence.append(round(float(a), 4))
    return ok, a_sequence
if __name__ == '__main__':
    print("control: the margins from the paper, cases A and B (must be > 0):", margin_of(1/19, 189/250000, np.linspace(0, 1/121, 200)).min(), margin_of(1/27, 4914377/7823250000, np.linspace(1/121, 4914377/284835623, 200)).min())
    for name_str, k in (("degree 4, 2 steps", {}), ("degree 20, 2 steps", dict(C=C20)), ("degree 20, 2 or 3 steps", dict(C=C20, use_three=True))):
        for p in (1, 2, 4):
            b0 = (0, None); t = time.time()
            for a1 in np.linspace(.02, .1, 33):
                lo, hi = b0[0]*3*(1+a1), .01
                if not succeeds(lo+1e-9, a1, p, **k)[0]: continue
                for _ in range(11):
                    mid = (lo+hi)/2
                    if succeeds(mid, a1, p, **k)[0]: lo = mid
                    else: hi = mid
                c = lo/(3*(1+a1))
                if c > b0[0]: b0 = (c, succeeds(lo, a1, p, **k)[1])
            print(f"{name_str}, {p} thresholds: gain ~ {b0[0]:.6f} = 1/{1/b0[0]:.0f}  thresholds={b0[1]}  ({time.time()-t:.0f}s)" if b0[0] else f"{name_str}, {p}: nothing", flush=True)
