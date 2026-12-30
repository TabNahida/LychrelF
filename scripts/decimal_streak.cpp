// A strict improvement on the decimal 1/11 bound. Read the unpacked
// preorder price tree on stdin. All pruning retains path endpoint costs.
// See docs/decimal-frequency.md for the graph invariant.
#include "decimal_image.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using namespace std;
using decimal::Word;
using U = uint32_t;
using B = uint64_t;
using Byte = uint8_t;
constexpr U countNodes = 577276716, sign = 1u << 31;
// Include the root and the dummy slot for q[0]=0 in countNodes.
void require(bool ok, const char *message) {
  if (!ok)
    throw runtime_error(message);
}
template <class T> void release(vector<T> &v) { vector<T>().swap(v); }
void increase(Byte &x, U b) {
  require(b < 255, "path score overflow");
  if (x < b)
    x = Byte(b);
}

struct Money {
  Byte left = 0, right = 0;
};
struct Trim {
  U left, right;
};
struct Stats {
  U best = 0;
  void score(U x) { best = max(best, x); }
};

// Accept a graph with nonnegative point and edge weights. A path earns
// the left bonus at its first vertex and the right bonus at its last.
// Removing a source/sink preserves the bound even for a one-vertex path.
// Thresholds only choose which vertices to leave for the next column.
template <class Next, class Point, class Cost>
vector<Byte> trim(vector<Money> &money, U begin, Trim cut, Stats &report,
                  Next next, Point point, Cost cost) {
  const U n = money.size();
  vector<Byte> removed(n);
  vector<U> degree(n), work;
  work.reserve(n);

  for (U i = begin; i < n; i++)
    next(i, [&](U j) { degree[j]++; });
  for (U i = begin; i < n; i++)
    if (!degree[i] && money[i].left < cut.left)
      work.push_back(i);
  for (U k = 0; k < work.size(); k++) {
    U i = work[k];
    removed[i] = 1;
    U val = money[i].left + point(i);
    report.score(val + money[i].right);
    next(i, [&](U j) {
      increase(money[j].left, val + cost(i, j));
      if (!--degree[j] && money[j].left < cut.left)
        work.push_back(j);
    });
  }
  work.clear();
  vector<U> offset(n + 1);
  for (U i = begin; i < n; i++)
    if (!removed[i]) {
      degree[i] = 0;
      next(i, [&](U j) {
        require(!removed[j], "arc into deleted source");
        offset[j]++;
        degree[i]++;
      });
      if (!degree[i] && money[i].right < cut.right)
        work.push_back(i);
    }
  B total = 0;
  for (auto &v : offset) {
    total += v;
    require(total < sign, "reverse edge limit");
    v = U(total);
  }
  vector<U> pred(total);
  for (U i = begin; i < n; i++)
    if (!removed[i])
      next(i, [&](U j) { pred[--offset[j]] = i; });
  for (U k = 0; k < work.size(); k++) {
    U i = work[k];
    removed[i] = 1;
    U val = money[i].right + point(i);
    report.score(val + money[i].left);
    for (U p = offset[i]; p < offset[i + 1]; p++) {
      U j = pred[p];
      increase(money[j].right, val + cost(j, i));
      if (!--degree[j] && money[j].right < cut.right)
        work.push_back(j);
    }
  }
  return removed;
}

constexpr U gates = 44;
// State 2*c+e if flat. For a gain, add 4+4*h where h is the
// displaced high digit. The mark 128 requires equal digit outputs.
struct Rules {
  B possible[256]{};
  U result[256][38]{}, code[256][38]{};
  B dest[256][19]{};
  static U state(bool grow, U h, U c, U e) {
    return (grow ? 4 + 4 * h : 0) + 2 * c + e;
  }
  Rules() {
    for (U flag : {0u, 128u})
      for (U g = 0; g < gates; g++) {
        bool grow = g >= 4;
        U h = grow ? (g - 4) / 4 : 0, c = (g >> 1) & 1, e = g & 1;
        for (U q = 0; q < 19; q++)
          for (U f : {0u, 1u}) {
            if ((q + f >= 10) != bool(e))
              continue;
            U d = (q + f) % 10, hi = grow ? h : d, lo = (q + c) % 10;
            if (flag && lo != hi)
              continue;
            U a = 2 * q + f, r = hi + lo, id = g + flag;
            U next = state(grow, d, q + c >= 10, f);
            possible[id] |= B(1) << a;
            result[id][a] = r;
            code[id][a] = sign | flag | next;
            dest[id][r] |= B(1) << next;
          }
      }
  }
  B extend(B active, U r, bool marked) const {
    B next = 0;
    for (; active; active &= active - 1)
      next |= dest[128 * marked + countr_zero(active)][r];
    return next;
  }
} const rules;

struct Pair {
  Word in, out;
};
struct Layer {
  vector<Pair> fixed;
  vector<U> tags;
  vector<U> start, to, label;
  vector<Money> pay;
  U tag(U x) const { return x & sign ? x & 255 : tags[x] & 255; }
  U depth(U x) const { return x & sign ? 0 : tags[x] >> 8; }
  U mark(U i) const { return (tag(label[i]) >> 7) & 1; }

  void reduce(U d, Trim cut, Stats &stats) {
    U n = pay.size();
    auto dead = trim(
        pay, 0, cut, stats,
        [&](U i, auto visit) {
          for (U j = start[i]; j < start[i + 1]; j++)
            visit(to[j]);
        },
        [&](U i) { return mark(i); }, [](U, U) { return 0u; });
    vector<U> map(n);
    U kept = 0, arcs = 0;
    for (U i = 0; i < n; i++)
      if (!dead[i])
        map[i] = kept++;
    kept = 0;
    for (U i = 0; i < n; i++)
      if (!dead[i]) {
        U first = start[i], last = start[i + 1];
        start[kept] = arcs;
        label[kept] = label[i];
        pay[kept] = pay[i];
        kept++;
        for (U j = first; j < last; j++)
          if (!dead[to[j]])
            to[arcs++] = map[to[j]];
      }
    cout << "layer " << d << " " << cut.left << " " << cut.right << " " << n
         << " " << to.size() << " " << kept << " " << arcs << " " << stats.best
         << endl;
    start[kept] = arcs;
    start.resize(kept + 1);
    label.resize(kept);
    pay.resize(kept);
    to.resize(arcs);
  }
  struct Choices {
    B bits;
    U type, base;
    bool known() const { return type >= 256; }
    U output(U a) const { return known() ? type - 256 : rules.result[type][a]; }
  };

  // A vertex still inside its original leaf has only one continuation.
  // Otherwise use a bit for each possible (input sum, next high carry).
  void lift(U d) {
    vector<Choices> options(label.size());
#pragma omp parallel for schedule(static)
    for (U i = 0; i < label.size(); i++) {
      U x = label[i];
      auto &v = options[i];
      if (depth(x) > d) {
        U q = (fixed[x].in >> (5 * d)) & 31;
        U r = (fixed[x].out >> (5 * d)) & 31;
        v.bits = B(1) << (2 * q);
        v.type = 256 + r;
      } else {
        v.type = tag(x);
        v.bits = rules.possible[v.type];
      }
    }
    B n = 0;
    for (auto &v : options) {
      v.base = U(n);
      n += popcount(v.bits);
      require(n <= 600000000, "vertex limit");
    }
    vector<U> fresh(n), ptr(n + 1);
    vector<Money> score(n);
#pragma omp parallel for schedule(dynamic, 32768)
    for (U i = 0; i < label.size(); i++) {
      auto a = options[i];
      U p = a.base;
      for (B g = a.bits; g; g &= g - 1, ++p) {
        U k = countr_zero(g), r = a.output(k);
        fresh[p] = a.known() ? label[i] : rules.code[a.type][k];
        score[p] = pay[i];
        U degree = 0;
        for (U e = start[i]; e < start[i + 1]; e++)
          degree += popcount((options[to[e]].bits >> (2 * r)) & 3);
        ptr[p + 1] = degree;
      }
    }
    B total = 0;
    for (U &x : ptr) {
      total += x;
      require(total < sign, "layer edge limit");
      x = U(total);
    }
    vector<U> arcs(total);
    bool valid = true;
#pragma omp parallel for schedule(dynamic, 32768) reduction(&& : valid)
    for (U i = 0; i < label.size(); i++) {
      auto a = options[i];
      U p = a.base;
      for (B g = a.bits; g; g &= g - 1, ++p) {
        U shift = 2 * a.output(countr_zero(g)), k = ptr[p];
        for (U e = start[i]; e < start[i + 1]; e++) {
          auto b = options[to[e]];
          B hit = b.bits & (B(3) << shift);
          if (!hit)
            continue;
          U y = b.base + popcount(b.bits & ((B(1) << shift) - 1));
          arcs[k++] = y;
          if (hit & (hit - 1))
            arcs[k++] = y + 1;
        }
        valid &= k == ptr[p + 1];
      }
    }
    require(valid, "column edge count");
    start.swap(ptr);
    to.swap(arcs);
    label.swap(fresh);
    pay.swap(score);
  }
};

// A real path enters each leaf through structural (equal price) arcs.
// A time arc is recorded once per inward carry, even when its endpoint
// coincides with that for the other bit.
struct Tree {
  struct Cell {
    U first = 0;
    Byte depth = 0, price = 0;
  };
  vector<Cell> nodes;
  vector<Word> prefix;
  vector<array<U, 2>> target;
  vector<U> core, index;
  vector<Money> money;

  int read(U i, U k, Word q) {
    int p = getchar_unlocked();
    require(p >= 0 && k <= decimal::depth_limit, "truncated or too deep");
    auto &a = nodes[i];
    a.depth = k;
    if (p == 255) {
      require(nodes.size() + 19 <= countNodes && k < decimal::depth_limit,
              "branch limit");
      a.first = nodes.size();
      nodes.resize(nodes.size() + 19);
      prefix.push_back(q);
      p = 0;
      for (U d = !i; d < 19; d++)
        p = max(p, read(a.first + d, k + 1, q | (Word(d) << (5 * k))));
    }
    require(p <= 103, "price out of range");
    a.price = p;
    return p;
  }
  Word input(U i) const {
    return prefix[(i - 1) / 19] |
           (Word((i - 1) % 19) << (5 * (nodes[i].depth - 1)));
  }
  U gate(U i, U e) const {
    U k = nodes[i].depth;
    Word q = input(i);
    U carry = e, c = 0;
    for (U j = 0; j < k; j++) {
      carry = ((q >> (5 * (k - 1 - j))) & 31) + carry >= 10;
      c = ((q >> (5 * j)) & 31) + c >= 10;
    }
    return Rules::state(carry, ((q >> (5 * (k - 1))) + e) % 10, c, e);
  }
  void load() {
    nodes.reserve(countNodes);
    nodes.resize(1);
    prefix.reserve(countNodes / 19);
    require(read(0, 0, 0) == 103 && nodes.size() == countNodes &&
                getchar() == EOF && !ferror(stdin),
            "expected one weight-11 tree");
    target.resize(countNodes);
    B tight = 0, marks = 0;
    bool valid = true;
#pragma omp parallel for schedule(dynamic, 65536) reduction(+ : tight, marks)  \
    reduction(&& : valid)
    for (U i = 2; i < countNodes; i++) {
      auto a = nodes[i];
      if (a.first)
        continue;
      Word q = input(i);
      for (U b = 0; b < 2; b++) {
        auto im = decimal::image(q, a.depth, b);
        Word w = im.sums;
        U j = 0;
        for (U d = 0; d < a.depth && nodes[j].first; d++) {
          j = nodes[j].first + (w & 31);
          w >>= 5;
        }
        int slack = 1 + a.price - 11 * im.match - nodes[j].price;
        valid &= slack >= 0 && j >= 2;
        if (!slack) {
          target[i][b] = j;
          tight++;
          marks += im.match;
        }
      }
    }
    require(valid, "invalid weight-11 inequality");
    cout << "tree " << prefix.size() << " "
         << countNodes - 2 - prefix.size() + 1 << " " << tight << " " << marks
         << endl;
  }
  template <class F> void children(U i, F fn) const {
    auto a = nodes[i];
    if (a.first)
      for (U j = a.first; j < a.first + 19; j++)
        if (nodes[j].price == a.price)
          fn(j);
  }
  U hit(U i, U j) const { return nodes[i].price > nodes[j].price; }
  void prepare(Stats &stats) {
    money.resize(countNodes);
    auto dead = trim(
        money, 2, {5, 5}, stats,
        [&](U i, auto visit) {
          if (nodes[i].first)
            children(i, visit);
          else {
            auto [x, y] = target[i];
            if (x)
              visit(x);
            if (y && y != x)
              visit(y);
          }
        },
        [](U) { return 0u; }, [&](U i, U j) { return hit(i, j); });
    index.resize(countNodes);
    // In this numbering every child has a larger index. Propagate
    // bonuses through surviving structural arcs in both directions.
    for (U i = 2; i < countNodes; i++)
      if (!dead[i]) {
        children(i, [&](U j) {
          if (!dead[j])
            increase(money[j].left, money[i].left);
        });
        core.push_back(i);
        index[i] = core.size();
      }
    for (auto it = core.rbegin(); it != core.rend(); it++) {
      U i = *it;
      children(i, [&](U j) {
        if (!dead[j])
          increase(money[i].right, money[j].right);
      });
      stats.score(money[i].left + money[i].right);
    }
    require(2 * core.size() < sign, "action limit");
    cout << "core " << core.size() << " " << stats.best << endl;
  }
  template <bool restrictCore, class Add>
  void descend(U j, B active, bool marked, Add &add) const {
    if (!nodes[j].first) {
      add(j, 3u);
      return;
    }
    children(j, [&](U y) {
      if (restrictCore && !index[y])
        return;
      B out = rules.extend(active, (y - 1) % 19, marked);
      if (out)
        descend<restrictCore>(y, out, marked, add);
    });
  }
  template <bool restrictCore, class Add>
  void follow(U i, U b, U j, Add add) const {
    if (nodes[j].first) {
      descend<restrictCore>(j, B(1) << gate(i, b), hit(i, j), add);
      return;
    }
    U bits = 3;
    // A longer known output forces the next high carry at a shorter
    // leaf unless all surplus sums are nines.
    if (nodes[j].depth < nodes[i].depth) {
      Word r = decimal::image(input(i), nodes[i].depth, b).sums;
      for (U k = nodes[j].depth; k < nodes[i].depth; k++) {
        U d = (r >> (5 * k)) & 31;
        if (d != 9) {
          bits = 1u << (d > 9);
          break;
        }
      }
    }
    add(j, bits);
  }

  // At 103 the first tight edge hits and gives even sums of price
  // 93. Chase the next eleven hits. The final test asks only for a
  // possible 13th hit, even if that last action would NOT be tight.
  // A route from the first level to such an action would earn at least
  // two bonuses of 30. All internal actions must be tight.
  void peak() const {
    vector<U> active;
    for (U i = 2; i < countNodes; i++)
      if (!nodes[i].first && nodes[i].price == 93 &&
          !(input(i) & decimal::masks[nodes[i].depth])) {
        active.push_back(2 * i);
        active.push_back(2 * i + 1);
      }
    U initial = active.size(), length = 0, end29 = 0, peakHits = 0;
    Layer g;
    g.start.push_back(0);
    for (U t = 1; !active.empty(); t++) {
      require(t <= 101, "long peak prefix");
      U offset = g.to.size();
      vector<U> next;
      for (U x : active) {
        U i = x / 2, b = x % 2, j = target[i][b], n = nodes[i].depth;
        U earned = 103 + t - nodes[i].price;
        require(earned % 11 == 0 && n >= 2, "inconsistent peak prefix");
        U h = earned / 11;
        if (t == 29)
          end29 = max(end29, h);
        peakHits = max(peakHits, h);
        auto z = decimal::image(input(i), n, b);
        bool last = h == 12 && z.match;
        g.label.push_back(g.label.size());
        g.fixed.push_back({input(i), z.sums});
        g.tags.push_back((n << 8) | (z.match << 7) | gate(i, b));
        g.pay.push_back({Byte(t == 1 ? 30 : 0), Byte(last ? 30 : 0)});
        if (j && !last) {
          follow<false>(i, b, j, [&](U y, U bits) {
            for (; bits; bits &= bits - 1) {
              U move = 2 * y + countr_zero(bits);
              next.push_back(move);
              g.to.push_back(move);
            }
          });
        }
        g.start.push_back(g.to.size());
      }
      length = t;
      sort(next.begin(), next.end());
      next.erase(unique(next.begin(), next.end()), next.end());
      for (U k = offset; k < g.to.size(); k++) {
        auto it = lower_bound(next.begin(), next.end(), g.to[k]);
        require(it != next.end() && *it == g.to[k], "missing peak move");
        g.to[k] = g.label.size() + (it - next.begin());
      }
      active.swap(next);
    }
    require(end29 < 12 && peakHits <= 12, "peak hits");
    cout << "peak " << initial << " " << g.label.size() << " " << length << " "
         << end29 << " " << peakHits << endl;
    Stats stats;
    g.reduce(0, {30, 30}, stats);
    for (U d = 2; d < 14 && !g.pay.empty(); d++) {
      g.lift(d);
      g.reduce(d + 1, {30, 30}, stats);
    }
    require(g.pay.empty() && stats.best < 60, "peak endpoint unresolved");
  }
  template <class Add> void actions(U x, Add add) const {
    U i = core[x / 2], b = x & 1, j = target[i][b];
    if (!j || !index[j])
      return;
    follow<true>(i, b, j, [&](U y, U bits) {
      U base = 2 * (index[y] - 1);
      for (; bits; bits &= bits - 1)
        add(base + countr_zero(bits));
    });
  }
  Layer rows(Stats &stats) {
    Layer g;
    U n = core.size() * 2;
    g.start.resize(n + 1);
    g.label.resize(n);
    g.pay.resize(n);
    // Rows carry a one-bit mark until the first trim. Dummy slots for
    // nonexistent actions are unmarked sinks with no bonuses.
    g.tags.resize(n);
#pragma omp parallel for schedule(dynamic, 65536)
    for (U x = 0; x < n; x++) {
      g.label[x] = x;
      U i = core[x / 2], b = x & 1, j = target[i][b];
      if (!j || !index[j])
        continue;
      g.tags[x] = hit(i, j) << 7;
      g.pay[x] = {money[i].left, money[j].right};
      U count = 0;
      actions(x, [&](U) { count++; });
      g.start[x + 1] = count;
    }
    B total = 0;
    for (auto &x : g.start) {
      total += x;
      require(total < sign, "action edge limit");
      x = U(total);
    }
    g.to.resize(total);
    bool valid = true;
#pragma omp parallel for schedule(dynamic, 65536) reduction(&& : valid)
    for (U x = 0; x < n; x++)
      if (g.start[x] != g.start[x + 1]) {
        U p = g.start[x];
        actions(x, [&](U y) { g.to[p++] = y; });
        valid &= p == g.start[x + 1];
      }
    require(valid, "action edge count");
    release(money);
    g.reduce(0, {5, 5}, stats);
    U m = g.label.size();
    g.fixed.resize(m);
    g.tags.resize(m);
#pragma omp parallel for schedule(dynamic, 65536) reduction(&& : valid)
    for (U t = 0; t < m; t++) {
      U x = g.label[t], i = core[x / 2], b = x & 1, j = target[i][b];
      if (!j || !index[j] || nodes[i].depth < 3) {
        valid = false;
        continue;
      }
      auto z = decimal::image(input(i), nodes[i].depth, b);
      g.fixed[t] = {input(i), z.sums};
      g.tags[t] = (U(nodes[i].depth) << 8) | (U(z.match) << 7) | gate(i, b);
      g.label[t] = t;
    }
    require(valid, "invalid survivor or short prefix");
    return g;
  }
};

} // namespace
int main() try {
  Stats stats;
  Layer layer;
  {
    Tree tree;
    tree.load();
    tree.peak();
    tree.prepare(stats);
    layer = tree.rows(stats);
  }
  // At entry all retained leaves already specify at least three columns.
  constexpr U cuts[] = {5, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11};
  U d = 3;
  for (U threshold : cuts) {
    if (layer.pay.empty())
      break;
    layer.lift(d);
    d++;
    layer.reduce(d, {threshold, threshold}, stats);
  }
  require(layer.pay.empty(), "unresolved paths");
  require(stats.best <= 22, "unproved visit budget");
  cout << "bound " << stats.best << endl;
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
