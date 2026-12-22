"""Exact check of the reflection identity (round 5, topic 3):
   4 * sum_i m_i^2 = 4 * sum_l mu(l)^2 + 4 T + G,   G = sum over the glide symmetries gamma of k_gamma (k_gamma - 1) >= 0,
where m_i = number of pairs in class i, mu(l) = number of pairs with bisector l, T = sum_pairs |bisector ∩ S|.
I count independently the ordered quadruples (a,b,c,d), |ab| = |cd|, a != b, c != d, and classify the INDIRECT isometry
h (h(a) = c, h(b) = d): it is a reflection <=> it has a fixed point or sigma_{med(ac)}(b) = d (tested from the table only:
|da| = |bc| and b + d != a + c). The reflection counter R must be exactly 4 sum mu^2 + 4T.
usage: python code/h1/mirrors_identity.py results/h1/tables12.txt"""
import sys, json, collections
sys.path.insert(0, 'code'); sys.path.insert(0, 'code/h1')
from flint import fmpq, fmpq_poly
import extend12 as X
from bench12 import invariants

def read_record(l):
    d = json.loads(l)
    f = fmpq_poly([fmpq(*map(int, c.split('/'))) if '/' in c else fmpq(int(c)) for c in d['f']])
    T = [[fmpq_poly([fmpq(*map(int, c.split('/'))) if '/' in c else fmpq(int(c)) for c in x]) for x in r] for r in d['T']]
    return d['label'], X.NumberField(f), T

def verify_case(K, T):
    n = len(T)
    ch = [[K.elem_key(T[a][b]) for b in range(n)] for a in range(n)]
    def zero(v): return (v % K.f).is_zero()
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    by_color = collections.defaultdict(list)
    for a, b in pairs: by_color[ch[a][b]].append((a, b))
    R = 0; tot = 0
    for color_key, L in by_color.items():
        for (a, b) in L:
            for (c, d) in L:
                tot += 1
                if a == c or b == d: R += 1; continue           # fixed point -> reflection
                if a == d and b == c: R += 1; continue          # swaps a, b -> reflection in the bisector
                if ch[d][a] == ch[b][c]:
                    v = T[b][a] + T[b][c] + T[d][a] + T[d][c] - T[b][d] - T[a][c]
                    if not zero(v): R += 1
    sm2 = sum((len(L) // 2) ** 2 for L in by_color.values())
    inv = invariants(K, T)
    # sum mu(l)^2 from the mirror lines
    smu2 = sum(m * m * c for (k, m), c in inv['mirror_lines'].items())
    G = 4 * sm2 - R
    ok = (R == 4 * smu2 + 4 * inv['T']) and tot == 4 * sm2
    return ok, sm2, smu2, inv['T'], G, inv

if __name__ == '__main__':
    bad_list = 0; seq_no = 0; visited = set()
    for l in open(sys.argv[1], encoding='utf-8'):
        et, K, T = read_record(l)
        ok, sm2, smu2, Ti, G, inv = verify_case(K, T)
        seq_no += 1; bad_list += (not ok)
        elem_key = (inv['q'], inv['K'], inv['Z0'], sm2, smu2, Ti, G)
        if elem_key not in visited:
            visited.add(elem_key)
            print(f"{et}: ok={ok} q={inv['q']} sum m^2={sm2} sum mu^2={smu2} T={Ti} G={G} K={inv['K']} Z0={inv['Z0']}")
    print(f"tables: {seq_no}, identity violated: {bad_list}")
