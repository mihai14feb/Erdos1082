// Condition (AL): P = {d_1<...<d_D=1}, for all i != j  d_i d_j = d_k^2 - d_l^2 with d_k,d_l in P.
// Exhaustive search with intervals (contraction + bisection); safety margin 1e-13 for rounding.
// usage: palette_products D eps d1min gapmin [maxNoduri]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
int D; double eps, d1min, gapmin; const double E = 1e-13;
long long node_count = 0, maxN = 4000000000LL;
struct B { double lo[16], hi[16]; };
vector<vector<double>> sol;
bool contract(B &b) {
  for (int it = 0; it < 6; it++) {
    double width_before = 0; for (int i = 0; i < D; i++) width_before += b.hi[i] - b.lo[i];
    for (int i = 0; i + 1 < D; i++) { b.hi[i] = min(b.hi[i], b.hi[i + 1] - gapmin + E); }
    for (int i = D - 2; i >= 0; i--) { b.hi[i] = min(b.hi[i], b.hi[i + 1] - gapmin + E); }
    for (int i = 1; i < D; i++) b.lo[i] = max(b.lo[i], b.lo[i - 1] + gapmin - E);
    for (int i = 0; i < D; i++) if (b.lo[i] > b.hi[i]) return false;
    double q0[16], q1[16];
    for (int i = 0; i < D; i++) { q0[i] = b.lo[i] * b.lo[i]; q1[i] = b.hi[i] * b.hi[i]; }
    for (int i = D - 1; i > 0; i--) for (int j = i - 1; j >= 0; j--) {
      double a = b.lo[i] * b.lo[j] - E, c = b.hi[i] * b.hi[j] + E, L = 9, H = -9;
      for (int k = j + 1; k < D; k++) for (int l = 0; l < k; l++) {
        double x = q0[k] - q1[l] - E, y = q1[k] - q0[l] + E;
        if (x < 0) x = 0;
        if (y < a || x > c) continue;
        L = min(L, x); H = max(H, y);
      }
      if (H < 0) return false;
      L = max(L, a); H = min(H, c);
      if (L > H) return false;
      // d_j in [L/hi_i, H/lo_i], d_i in [L/hi_j, H/lo_j]
      b.lo[j] = max(b.lo[j], L / b.hi[i] - E); b.hi[j] = min(b.hi[j], H / b.lo[i] + E);
      b.lo[i] = max(b.lo[i], L / b.hi[j] - E); if (b.lo[j] > 0) b.hi[i] = min(b.hi[i], H / b.lo[j] + E);
      if (b.lo[i] > b.hi[i] || b.lo[j] > b.hi[j]) return false;
    }
    double width_after = 0; for (int i = 0; i < D; i++) width_after += b.hi[i] - b.lo[i];
    if (width_after > 0.9 * width_before) break;
  }
  return true;
}
void rec(B b) {
  if (++node_count > maxN) { printf("STOPPED: too many nodes\n"); exit(1); }
  if (!contract(b)) return;
  int w = 0; double m = -1;
  for (int i = 0; i < D; i++) if (b.hi[i] - b.lo[i] > m) { m = b.hi[i] - b.lo[i]; w = i; }
  if (m <= eps) { vector<double> c(D); for (int i = 0; i < D; i++) c[i] = (b.lo[i] + b.hi[i]) / 2; sol.push_back(c); return; }
  B x = b, y = b; double mid = (b.lo[w] + b.hi[w]) / 2; x.hi[w] = mid; y.lo[w] = mid; rec(y); rec(x);
}
int main(int c, char **v) {
  D = atoi(v[1]); eps = atof(v[2]); d1min = atof(v[3]); gapmin = atof(v[4]); if (c > 5) maxN = atoll(v[5]);
  B b; for (int i = 0; i < D; i++) { b.lo[i] = d1min; b.hi[i] = 1; } b.lo[D - 1] = 1;
  rec(b);
  int N = 2 * D + 1; vector<double> reg(D);
  for (int i = 0; i < D; i++) reg[i] = sin(M_PI * (i + 1) / N) / sin(M_PI * D / N);
  vector<vector<double>> g;
  for (auto &s : sol) { bool is_new = true; for (auto &t : g) { double m = 0; for (int i = 0; i < D; i++) m = max(m, fabs(s[i] - t[i])); if (m < 50 * eps) is_new = false; } if (is_new) g.push_back(s); }
  printf("D=%d eps=%g d1>=%g gap>=%g: node_count=%lld boxes=%zu group_list=%zu\n", D, eps, d1min, gapmin, node_count, sol.size(), g.size());
  for (size_t r = 0; r < g.size() && r < 40; r++) { double m = 0; for (int i = 0; i < D; i++) m = max(m, fabs(g[r][i] - reg[i])); printf("  "); for (double x : g[r]) printf("%.5f ", x); printf("%s\n", m < 50 * eps ? "= REGULAR" : ""); }
}
