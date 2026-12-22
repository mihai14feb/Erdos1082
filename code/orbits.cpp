// Orbit search for Erdos #1082(i). NUMERICAL SCREEN ONLY: nothing here is a proof.
//
// A state is a union of orbits of the group C_N (or D_N, with reflection) about the origin.
// The new orbit is placed at the points p where two coincidence conditions meet:
//   - |p-x|^2 = d       with x an existing point and d an existing distance (circle)
//   - |p-g p|^2 = d     with g a rotation of the group (circle about O)
//   - |p-x| = |p-y|     (perpendicular bisector)
//   - p on a reflection axis
// So the phases are free, not just 0 or pi/N.
// The best W states are kept for each n (number of points); score = D - floor(n/2).
// Numerical counterexample: score < 0 and no collinear triple.
//
// Usage: orbit_count N mirror W nmax seconds circlecap
//   circlecap: maximum number of points on a circle centred at O (0 = no limit). It is only diversification.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef complex<double> C;
static const double PI = acos(-1.0), EPS = 1e-8;
static int N, MIR, W, NMAX, CAP;
static double TLIM;
static chrono::steady_clock::time_point T0;
static double el() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }

struct St {
  vector<C> p;          // all the points
  vector<C> rep;        // the orbit representatives
  vector<double> d;     // squares of the distinct distances, sorted
  uint64_t key;
  int maxc;             // points on the richest circle centred at O
  int score() const { return (int)d.size() - (int)p.size() / 2; }
};
static vector<C> rot;

static vector<C> orbit(C z) {
  vector<C> o;
  if (norm(z) < 1e-14) { o.push_back(0); return o; }
  for (auto &g : rot) o.push_back(z * g);
  if (MIR) {
    C w = conj(z);
    bool on = false;
    for (auto &q : o) if (norm(q - w) < 1e-14 * (1 + norm(z))) { on = true; break; }
    if (!on) for (auto &g : rot) o.push_back(w * g);
  }
  return o;
}
static inline bool has(const vector<double> &d, double v) {
  double t = EPS * (1 + v);
  auto it = lower_bound(d.begin(), d.end(), v - t);
  return it != d.end() && *it <= v + t;
}
static void uniq(vector<double> &v) {
  sort(v.begin(), v.end());
  size_t k = 0;
  for (size_t i = 0; i < v.size(); i++)
    if (k == 0 || v[i] - v[k - 1] > EPS * (1 + v[i])) v[k++] = v[i];
  v.resize(k);
}
// new distances brought by the orbit of z; -1 if it overlaps an existing point
static int newd(const St &s, C z, const vector<C> &o, int lim, vector<double> &nw) {
  nw.clear();
  for (auto &q : s.p) {
    double v = norm(z - q);
    if (v < 1e-9) return -1;
    if (!has(s.d, v)) nw.push_back(v);
  }
  for (size_t i = 1; i < o.size(); i++) {
    double v = norm(o[i] - o[0]);
    if (v < 1e-9) return -1;
    if (!has(s.d, v)) nw.push_back(v);
  }
  uniq(nw);
  return (int)nw.size() > lim ? -2 : (int)nw.size();
}
static bool collinear(const St &s, const vector<C> &o) {
  vector<double> a;
  C z = o[0];
  auto add = [&](C q) { double t = arg(q - z); if (t < 0) t += PI; if (t >= PI) t -= PI; a.push_back(t); };
  for (auto &q : s.p) add(q);
  for (size_t i = 1; i < o.size(); i++) add(o[i]);
  sort(a.begin(), a.end());
  for (size_t i = 1; i < a.size(); i++) if (a[i] - a[i - 1] < 1e-8) return true;
  return a.size() > 1 && a[0] + PI - a.back() < 1e-8;
}
static uint64_t mkkey(const vector<C> &p) {
  vector<double> v;
  for (size_t i = 0; i < p.size(); i++) for (size_t j = 0; j < i; j++) v.push_back(norm(p[i] - p[j]));
  sort(v.begin(), v.end());
  double m = v.empty() ? 1 : v.back(), s1 = 0, s2 = 0, s3 = 0;
  for (double x : v) { x /= m; s1 += x; s2 += x * x * x; s3 += sqrt(x); }
  uint64_t h = 1469598103934665603ull;
  for (double x : {s1, s2, s3}) { h ^= (uint64_t)llround(x * 1e5); h *= 1099511628211ull; }
  return h ^ p.size();
}
static int maxcirc(const vector<C> &p) {
  vector<double> r;
  for (auto &q : p) r.push_back(norm(q));
  sort(r.begin(), r.end());
  int b = 0, c = 0;
  for (size_t i = 0; i < r.size(); i++) { c = (i && r[i] - r[i - 1] < EPS * (1 + r[i])) ? c + 1 : 1; b = max(b, c); }
  return b;
}

// the richest arbitrary circle through the point z=o[0] (for small groups, where O is not a natural centre)
static int anycirc(const vector<C> &p, C z) {
  int b = 0;
  vector<C> w; for (auto &q : p) if (norm(q - z) > 1e-12) w.push_back(1.0 / (q - z));   // inversion: circles -> lines
  for (size_t i = 0; i < w.size(); i++) {
    vector<double> a;
    for (size_t j = 0; j < w.size(); j++) if (j != i) { double t = arg(w[j] - w[i]); if (t < 0) t += PI; if (t >= PI - 1e-9) t -= PI; a.push_back(t); }
    sort(a.begin(), a.end());
    int c = 0; for (size_t j = 0; j < a.size(); j++) { c = (j && a[j] - a[j - 1] < 1e-8) ? c + 1 : 1; b = max(b, c + 2); }
  }
  return b;
}
static map<int, vector<St>> beam;
static map<int, unordered_set<uint64_t>> seen;
static map<int, int> best;
static map<int, vector<St>> bestSt;

static int worst(int n) { auto &b = beam[n]; return (int)b.size() < W ? 1000 : b.back().score(); }
static void put(const St &s, C z, const vector<C> &o, const vector<double> &nw) {
  int n = s.p.size() + o.size();
  St t;
  t.p = s.p; t.p.insert(t.p.end(), o.begin(), o.end());
  t.maxc = maxcirc(t.p);
  if (N <= 2 && n >= 6) t.maxc = max({s.rep.size() ? s.maxc : 0, anycirc(t.p, z)});
  else if (N <= 2) t.maxc = 0;
  if (CAP > 0 && t.maxc > CAP) return;
  // CAP=-1: removes the regular-polygon trap (almost concyclic sets, where the bound is known)
  if (CAP == -1 && t.maxc > max({(MIR ? 2 : 1) * N, n / 2, N <= 2 ? 5 : 0})) return;
  bool ratio_list = CAP != -1 || t.maxc <= n / 2;
  t.rep = s.rep; t.rep.push_back(z);
  t.d = s.d; t.d.insert(t.d.end(), nw.begin(), nw.end());
  sort(t.d.begin(), t.d.end());
  t.key = mkkey(t.p);
  if (!seen[n].insert(t.key).second) return;
  int sc = t.score();
  if (ratio_list && (!best.count(n) || sc < best[n])) { best[n] = sc; bestSt[n].clear(); }
  if (ratio_list && sc == best[n] && bestSt[n].size() < 3) bestSt[n].push_back(t);
  if (sc < 0) {   // every candidate is reported, regardless of the circle
    printf("CANDIDATE n=%d D=%d max_on_circle=%d rep:", n, (int)t.d.size(), t.maxc);
    for (auto &q : t.rep) printf(" (%.15g,%.15g)", q.real(), q.imag());
    printf("\n"); fflush(stdout);
  }
  auto &b = beam[n];
  auto it = upper_bound(b.begin(), b.end(), sc, [](int a, const St &x) { return a < x.score(); });
  b.insert(it, t);
  if ((int)b.size() > W) b.pop_back();
}
struct Circ { C c; double r2; };
static void isect(const Circ &a, const Circ &b, vector<C> &out) {
  C u = b.c - a.c; double L2 = norm(u);
  if (L2 < 1e-12) return;
  double t = (L2 + a.r2 - b.r2) / (2 * L2), h2 = a.r2 / L2 - t * t;
  if (h2 < -1e-10) return;
  double h = h2 > 0 ? sqrt(h2) : 0;
  out.push_back(a.c + u * C(t, h));
  if (h > 1e-9) out.push_back(a.c + u * C(t, -h));
}
static void lineC(C q, C dir, const Circ &k, vector<C> &out) {  // dir is a unit vector
  C w = q - k.c; double b = real(w * conj(dir)), c = norm(w) - k.r2, D = b * b - c;
  if (D < -1e-11) return;
  double s = D > 0 ? sqrt(D) : 0;
  out.push_back(q + dir * (-b + s));
  if (s > 1e-9) out.push_back(q + dir * (-b - s));
}
static void expand(const St &s, bool bis) {
  int n = s.p.size();
  vector<Circ> K, R;
  for (double d : s.d) {
    for (auto &q : s.rep) R.push_back({q, d});
    for (auto &q : s.p) K.push_back({q, d});
  }
  vector<Circ> OO;
  for (int j = 1; j <= N / 2; j++) {
    double ch = 4 * pow(sin(PI * j / N), 2);
    for (double d : s.d) OO.push_back({0, d / ch});
  }
  vector<C> cand;
  cand.push_back(0);
  // the circles of a whole orbit intersect: representatives x all is enough
  for (auto &a : R) for (auto &b : K) isect(a, b, cand);
  for (auto &a : R) for (auto &b : OO) isect(a, b, cand);
  if (MIR) for (int j = 0; j < 2 * N; j++) {
    C dir = polar(1.0, PI * j / N);
    if (j >= N) break;
    for (auto &a : R) lineC(0, dir, a, cand);
    for (auto &b : OO) { cand.push_back(dir * sqrt(b.r2)); cand.push_back(-dir * sqrt(b.r2)); }
  }
  if (bis) for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) {
    C m = (s.p[i] + s.p[j]) * 0.5, u = s.p[i] - s.p[j]; u /= abs(u);
    C dir = u * C(0, 1);
    for (auto &a : R) lineC(m, dir, a, cand);
    for (auto &b : OO) lineC(m, dir, b, cand);
  }
  // reduction to the fundamental domain + removal of duplicates
  for (auto &z : cand) {
    double r = abs(z), t = r < 1e-9 ? 0 : arg(z), h = 2 * PI / N;
    t -= h * floor(t / h + 1e-9);
    if (MIR && t > h / 2 + 1e-10) t = h - t;
    z = polar(r, t);
  }
  sort(cand.begin(), cand.end(), [](const C &a, const C &b) {
    double x = floor(a.real() * 1e7 + .5), y = floor(b.real() * 1e7 + .5);
    return x != y ? x < y : a.imag() < b.imag(); });
  vector<double> nw;
  C prev(1e9, 1e9);
  double Rmax = 0; for (auto &q : s.p) Rmax = max(Rmax, abs(q));
  for (auto &z : cand) {
    if (abs(z - prev) < 3e-7) continue;
    prev = z;
    if (abs(z) > 6 * Rmax + 1e-9) continue;
    auto o = orbit(z);
    int nn = n + o.size();
    if (nn > NMAX) continue;
    int lim = worst(nn) + nn / 2 - (int)s.d.size();   // how many new distances still fit
    if (lim < 0) continue;
    int k = newd(s, z, o, lim, nw);
    if (k < 0 || collinear(s, o)) continue;
    put(s, z, o, nw);
  }
}
int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "orbit_count N mirror W nmax seconds circlecap\n"); return 1; }
  N = atoi(argv[1]); MIR = atoi(argv[2]); W = atoi(argv[3]); NMAX = atoi(argv[4]); TLIM = atof(argv[5]); CAP = atoi(argv[6]);
  T0 = chrono::steady_clock::now();
  for (int j = 0; j < N; j++) rot.push_back(polar(1.0, 2 * PI * j / N));
  St e; e.maxc = 0; e.key = 0;
  vector<double> nw;
  if (N >= 3) {                              // one orbit on the axis
    auto o = orbit(1.0); newd(e, 1.0, o, 1000, nw); put(e, 1.0, o, nw);
  } else if (N == 2) { auto o = orbit(1.0); newd(e, 1.0, o, 1000, nw); put(e, 1.0, o, nw); }
  else { St a; a.p = {C(-.5, 0), C(.5, 0)}; a.rep = a.p; a.d = {1.0}; a.key = 1; a.maxc = 2; beam[2].push_back(a);
         MIR = 0; }
  if (MIR && N >= 2) for (int k = 2; k <= 12; k++) for (int a = 1; a < k; a++) {   // double orbits, rational phases
    C z = polar(1.0, PI / N * a / k); auto o = orbit(z);
    if ((int)o.size() == 2 * N && newd(e, z, o, 1000, nw) >= 0) put(e, z, o, nw);
  }
  // the second ring: r from equations in one unknown, rational phase
  if (N >= 3) {
    St s0 = beam[N].front();
    vector<double> ch; for (int j = 1; j <= N / 2; j++) ch.push_back(4 * pow(sin(PI * j / N), 2));
    int den = 12;
    for (int a = 0; a <= den; a++) {
      double ph = PI / N * a / den;
      vector<double> rs;
      vector<double> cs; for (int j = 0; j < N; j++) cs.push_back(cos(ph + 2 * PI * j / N));
      for (double x : ch) for (double y : ch) rs.push_back(sqrt(x / y));
      for (double c : cs) for (double x : ch) {
        double q = c * c - 1 + x; if (q >= 0) { rs.push_back(c + sqrt(q)); rs.push_back(c - sqrt(q)); }
        double A = 1 - x; // 1+r^2-2rc = x r^2
        if (fabs(A) < 1e-12) { if (fabs(c) > 1e-12) rs.push_back(1 / (2 * c)); }
        else { double Q = c * c - A; if (Q >= 0) { rs.push_back((c + sqrt(Q)) / A); rs.push_back((c - sqrt(Q)) / A); } }
      }
      for (double r : rs) if (r > 0.05 && r < 20) {
        C z = polar(r, ph); auto o = orbit(z);
        if ((int)(N + o.size()) > NMAX) continue;
        int k = newd(s0, z, o, 1000, nw);
        if (k >= 0 && !collinear(s0, o)) put(s0, z, o, nw);
      }
    }
  }
  long long ex = 0; bool full = true;
  for (int n = 1; n < NMAX; n++) {
    if (!beam.count(n)) continue;
    // time budget per level, so that all levels are reached
    double share = (TLIM - el()) / max(1.0, (NMAX - n) / (double)(N >= 3 ? N : 1) * 0.6 + 1), t1 = el() + share;
    auto cur = beam[n]; size_t done = 0;
    for (auto &s : cur) { if (el() > t1) { full = false; break; } expand(s, n <= 26); ex++; done++; }
    if (getenv("V")) fprintf(stderr, "n=%d state_count=%zu expanded=%zu score_val=%d t=%.1f\n", n, cur.size(), done, best.count(n) ? best[n] : 99, el());
  }
  printf("RESULT N=%d mirror=%d W=%d cap=%d expanded=%lld complete_in_beam=%d t=%.1fs | n:D-n/2 ", N, MIR, W, CAP, ex, (int)full, el());
  for (auto &b : best) if (b.first >= 6) printf(" %d:%+d", b.first, b.second);
  printf("\n");
  int cnt = 0;
  for (auto &b : best) if (b.first >= 6 && (b.second <= 0 || CAP == -1)) for (auto &t : bestSt[b.first]) {
    if (cnt++ > 40) break;
    printf("  GOOD n=%d D=%d max_on_circle=%d rep:", b.first, (int)t.d.size(), t.maxc);
    for (auto &q : t.rep) printf(" (%.12g,%.12g)", q.real(), q.imag());
    printf("\n");
  }
}
