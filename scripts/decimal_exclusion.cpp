// Independent replay of open growth windows. Input only selects time
// intervals and prefix lengths. No GPU masks or vertex counts are trusted.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using U = uint32_t;
using B = uint64_t;
using Masks = vector<U>;
constexpr U all = (1u << 19) - 1, labels = 26, bound = 1u << 29;
constexpr U code_mask = bound - 1;
void require(bool ok, const char *message) {
  if (!ok)
    throw runtime_error(message);
}
int read_number() {
  int n;
  require(bool(cin >> n), "incomplete plan");
  return n;
}
// Word sums are implicit in vertex names. Pack local names at the two
// ends of a transition separately. There are 4+22 possible gate labels.
struct Arc {
  B data;
  Arc(U i, U k, U label) : data((B(i) << 35) | (B(k) << 6) | label) {}
  U from() const { return data >> 35; }
  U to() const { return (data >> 6) & code_mask; }
  U tag() const { return data & 63; }
};
struct Row {
  U count = 1;
  vector<Arc> arcs;
  Masks left, right;
};
struct Image {
  U small[1024]{}, large[512]{};
  void add(U x, U y) {
    for (U i = 0; i < (x < 10 ? 1024 : 512); i++)
      if ((i >> (x < 10 ? x : x - 10)) & 1)
        (x < 10 ? small[i] : large[i]) |= 1u << y;
  }
  U operator()(U x) const { return small[x & 1023] | large[x >> 10]; }
};
struct Rule {
  Image forward, backward;
  U next[19]{};
  U label[19][19]{};
  void add(U x, U y, U tag) {
    if ((next[x] >> y) & 1) {
      require(label[x][y] == tag, "ambiguous step");
      return;
    }
    forward.add(x, y);
    backward.add(y, x);
    next[x] |= 1u << y;
    label[x][y] = tag;
  }
};
U id(int d, int b, int e) { return (d == 1 ? 0 : 4) + 2 * (b + 1) + e; }
using Table = array<Rule, labels>;
array<Table, 4> tables;
void init() {
  // Guess the carry into the mirrored high digit. Enumerate both
  // values even at the original width, to permit zero padding.
  for (int d : {1, 10})
    for (int a = -1; a < d; ++a)
      for (int c : {0, 1})
        for (int q = 0; q <= 18; ++q)
          for (int r : {0, 1}) {
            int z = q + 10 * a + r;
            if (z < 0 || z >= 10 * d)
              continue;
            int h = z / d, b = z % d - r, l = (q + c) % 10;
            for (int f = 0; f < 4; f++) {
              if ((f & 1) && h != l)
                continue;
              if ((f & 2) && (q == 0 || h == 0))
                continue;
              tables[f][id(d, a, c)].add(q, h + l, id(d, b, (q + c) / 10));
            }
          }
}
void show() {
  for (int f = 0; f < 4; f++)
    for (U g = 0; g < labels; g++) {
      auto &a = tables[f][g];
      for (int q = 0; q <= 18; q++)
        for (int v = 0; v <= 18; v++)
          if (a.next[q] >> v & 1)
            cout << f << ' ' << g << ' ' << q << ' ' << v << ' '
                 << a.label[q][v] << '\n';
    }
}

using Words = vector<string>;
// The admissible words come only from the preceding round in this run.
// They are projected at its last column and ordered lexicographically.
struct History {
  Words accepted;
  Words live;
  bool enabled;
  Masks allow(int width) const {
    Masks a(live.size(), all);
    if (accepted.empty() || width > int(accepted.front().size()))
      return a;
    for (size_t i = 0; i < live.size(); ++i) {
      a[i] = 0;
      auto it = lower_bound(accepted.begin(), accepted.end(), live[i]);
      for (; it != accepted.end() && it->starts_with(live[i]); ++it)
        a[i] |= 1u << ((*it)[width - 1] - '0');
    }
    return a;
  }
  void expand(const Masks &keep) {
    require(live.size() == keep.size(), "bad center indexing");
    Words fresh;
    for (size_t i = 0; i < keep.size(); ++i)
      for (int q = 0; q < 19; q++)
        if (keep[i] >> q & 1) {
          require(q <= 9, "feedback requires a flat row");
          fresh.push_back(live[i] + char('0' + q));
        }
    live.swap(fresh);
  }
  void project(int k) {
    require(!live.empty() && k > 0 && size_t(k) <= live[0].size(),
            "invalid feedback");
    require(accepted.empty() || size_t(k) >= accepted[0].size(),
            "decreasing feedback");
    for (auto &w : live)
      w.resize(k);
    require(is_sorted(live.begin(), live.end()), "unsorted prefixes");
    live.erase(unique(live.begin(), live.end()), live.end());
    accepted = move(live);
    cout << "keep " << k << " " << accepted.size() << " " << accepted.front()
         << " " << accepted.back() << endl;
  }
};
struct Window {
  int start;
  bool marked;
  int gap;
  vector<Row> data;
  int end() const { return start + int(data.size()) - 1; }
  Row &at(int t) { return data[t - start]; }
  Window(int a, int b, bool mark, int second) : start(a), marked(mark), gap(second), data(b - a + 1) {}
  void seed(const string &w, int p) {
    int period = int(w.size());
    for (int t = start; t < end(); t++) {
      int i = ((p + t) % period + period) % period;
      at(t).arcs.emplace_back(0, 0, id(w[i] == '0' ? 1 : 10, 0, 0));
    }
  }
  void forward(int f, const Masks &limit) {
    for (int t = start; t < end(); t++) {
      const auto &r = tables[f + (marked && (t == 0 || t == gap))];
      auto &u = at(t).left;
      if (t == 0 && !limit.empty())
        for (size_t i = 0; i < u.size(); i++)
          u[i] &= limit[i];
      auto &v = at(t + 1).left;
      for (auto arc : at(t).arcs) {
        U x = u[arc.from()];
        if (x)
          v[arc.to()] |= r[arc.tag()].forward(x);
      }
    }
  }
  void backward(int f, const Masks &limit) {
    for (int t = end(); t-- > start;) {
      const auto &r = tables[f + (marked && (t == 0 || t == gap))];
      auto &u = at(t).right;
      const auto &v = at(t + 1).right;
      for (auto arc : at(t).arcs) {
        U y = v[arc.to()];
        if (y)
          u[arc.from()] |= r[arc.tag()].backward(y);
      }
      if (t == 0 && !limit.empty())
        for (size_t i = 0; i < u.size(); i++)
          u[i] &= limit[i];
    }
  }
  // Build the new incidence relation by testing supported pairs against
  // bit sets. Each set bit names one output, with one new gate.
  void emit(int t, Window &next, int f) {
    const auto &r = tables[f + (marked && (t == 0 || t == gap))];
    const Row &a = at(t), &b = at(t + 1);
    vector<Arc> &out = next.at(t).arcs;
    for (auto arc : a.arcs) {
      U i = arc.from(), k = arc.to(), x = a.left[i], y = b.left[k];
      if (!x || !y)
        continue;
      const Rule &rule = r[arc.tag()];
      U u = a.right[i];
      for (; x; x &= x - 1, ++u) {
        int q = countr_zero(x);
        for (U z = rule.next[q] & y; z; z &= z - 1) {
          int v = countr_zero(z);
          U dst = b.right[k] + popcount(y & ((1u << v) - 1));
          out.emplace_back(u, dst, rule.label[q][v]);
        }
      }
    }
  }
  bool lift(int p, int width, int lo, int hi, History &h) {
    require(start <= lo && lo <= 0 && hi > 0 && hi <= end(),
            "losing the marked row");
    int f = width == 1 ? 2 : 0;
    Masks limit;
    if (h.enabled) {
      limit = h.allow(width);
      require(limit.size() == at(0).count, "bad history mask");
    }
    for (int t = start; t <= end(); t++) {
      auto &a = at(t);
      a.left.resize(a.count, t == start ? all : 0);
      a.right.resize(a.count, t == end() ? all : 0);
    }
#pragma omp parallel sections num_threads(2)
    {
#pragma omp section
      forward(f, limit);
#pragma omp section
      backward(f, limit);
    }
    // Test for emptiness at the marked row. Every surviving temporal
    // path crosses this row. The unrestricted ends are included.
    bool any = false;
    for (U i = 0; i < at(0).count; i++)
      any |= bool(at(0).left[i] & at(0).right[i]);
    if (!any)
      return false;
    Window next(lo, hi, marked, gap);
// Reuse the right pass for individual row prefix offsets.
#pragma omp parallel for schedule(dynamic, 1)
    for (int t = lo; t <= hi; t++) {
      auto &a = at(t);
      B sum = 0;
      for (U i = 0; i < a.count; ++i) {
        a.left[i] &= a.right[i];
        a.right[i] = U(sum);
        sum += popcount(a.left[i]);
      }
      next.at(t).count = min<B>(sum, bound);
    }
    B nv = 0, ne = 0;
    for (auto &r : next.data) {
      require(r.count > 0 && r.count < bound, "invalid vertex count");
      nv += r.count;
    }
    require(nv < bound, "replay vertex budget exceeded");
    if (h.enabled) {
      h.expand(at(0).left);
      require(h.live.size() == next.at(0).count, "lost a history");
    }
    // Reserve an estimate only. No arc is discarded when it is too small.
    for (int t = lo; t < hi; t++)
      next.at(t).arcs.reserve(
          (next.at(t).count + next.at(t + 1).count) * 3ull / 4 + 1);
#pragma omp parallel for schedule(dynamic, 1)
    for (int t = lo; t < hi; ++t)
      emit(t, next, f);
    for (int t = lo; t < hi; ++t) {
      const auto &arcs = next.at(t).arcs;
      require(!arcs.empty(), "inconsistent temporal support");
      ne += arcs.size();
    }
    cout << p << ' ' << width << ' ' << lo << ' ' << hi << ' '
         << next.at(0).count << ' ' << next.at(0).arcs.size() << ' ' << nv
         << ' ' << ne << endl;
    data.swap(next.data);
    start = lo;
    return true;
  }
};

void replay(const string &w, int p, bool marked, int gap) {
  int count = read_number();
  require(p >= 0 && p < int(w.size()) && count >= 1 && count <= 1000,
          "invalid phase or round count");
  History h;
  h.enabled = count > 1;
  require(!h.enabled || (marked && w[p] == '0'), "feedback on a growing step");
  for (int r = 0; r < count; r++) {
    int a = read_number(), b = read_number(), depth = read_number(),
        k = read_number();
    require(-30000 <= a && a <= 0 && 1 <= b && b <= 30000 && depth >= 0 &&
                depth <= 500,
            "invalid interval");
    require((r + 1 == count) ? (k == 0) : (k >= 1 && k <= depth),
            "invalid round");
    require(gap < b, "second mark outside window");
    Window g(a, b, marked, gap);
    g.seed(w, p);
    h.live = {""};
    for (int j = 1; j <= depth; j++) {
      int l = read_number(), u = read_number();
      require(g.lift(p, j, l, u, h), "path vanished earlier than claimed");
    }
    if (k)
      h.project(k);
    else {
      require(!g.lift(p, depth + 1, 0, 1, h), "a path remains");
      cout << p << ' ' << depth + 1 << " empty" << endl;
    }
  }
}
} // namespace
int main(int argc, char **argv) try {
  init();
  if (argc == 2 && string(argv[1]) == "rules") {
    show();
    return 0;
  }
  bool pair = argc == 3 && string(argv[1]) == "pair";
  int gap = pair ? stoi(argv[2]) : 0;
  require(!pair || gap > 0, "positive separation required");
  bool marked = argc == 1 || pair;
  require(marked || (argc == 2 && string(argv[1]) == "runs"), "expected a plan on standard input");
  string w;
  cin >> w;
  require(!w.empty() && w.size() <= 1024u && w.find_first_not_of("01") == string::npos,
          "bad growth word");
  int n = read_number();
  require(n >= 1 && n <= int(w.size()), "invalid number of phase plans");
  for (int i = 0; i < n; i++)
    replay(w, read_number(), marked, gap);
  string rest;
  require(!(cin >> rest), "trailing data");
  return 0;
} catch (const exception &e) {
  cerr << e.what() << '\n';
  return 1;
}
