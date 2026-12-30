// Independent replay of the decimal frequency bound. No packed carry,
// bit-lane expansion or graph code is shared with decimal_streak.cpp.
// The audit checks local inequalities for every discarded edge.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <unordered_map>
#include <vector>
using namespace std;
namespace {
using U = uint32_t;
using B = uint64_t;
using D = uint8_t;
using Digits = array<D, 25>;
constexpr U highBit = U(1) << 31, mask = highBit - 1;
constexpr U nodes = 577276716;
void check(bool b, const char *s) {
  if (!b)
    throw runtime_error(s);
}
template <class T> void clearMemory(vector<T> &x) { vector<T>().swap(x); }
void scan(vector<U> &a) {
  B n = 0;
  for (auto &x : a) {
    n += x;
    check(n < highBit, "oversize graph");
    x = U(n);
  }
}
struct Bound {
  D before = 0, after = 0, point = 0, zone = 1;
  U cost() const { return U(before) + point + after; }
};
void raise(D &x, U y) {
  check(y <= 200, "oversize charge");
  if (x < y)
    x = D(y);
}
struct Graph {
  vector<U> p, edge;
  vector<Bound> b;
  Graph(U n = 0) : p(n + 1), b(n) {}
  // The high bit is the cost of this edge. Zones in path order are
  // 0 (discarded prefix), 1 (retained), 2 (discarded suffix).
  void certify(U threshold, U &answer) {
    U n = b.size();
    check(p.size() == n + 1 && p.front() == 0 && p.back() == edge.size(),
          "bad offsets");
    vector<U> stack, degree(n);
    stack.reserve(n);
    {
      vector<U> pos(n + 1);
      for (U v : edge) {
        check((v & mask) < n, "bad destination");
        pos[v & mask]++;
      }
      scan(pos);
      vector<U> back(edge.size());
      for (U x = 0; x < n; x++) {
        check(p[x] <= p[x + 1] && b[x].zone == 1, "bad row");
        degree[x] = p[x + 1] - p[x];
        if (!degree[x] && b[x].after < threshold)
          stack.push_back(x);
        for (U j = p[x]; j < p[x + 1]; j++) {
          U v = edge[j];
          back[--pos[v & mask]] = x | (v & highBit);
        }
      }
      // Sinks first, using a stack and explicit reverse adjacency.
      while (!stack.empty()) {
        U x = stack.back();
        stack.pop_back();
        auto &c = b[x];
        c.zone = 2;
        for (U j = pos[x]; j < pos[x + 1]; j++) {
          U v = back[j], y = v & mask;
          raise(b[y].after, c.after + c.point + (v >> 31));
          if (!--degree[y] && b[y].after < threshold)
            stack.push_back(y);
        }
      }
    }
    fill(degree.begin(), degree.end(), 0);
    for (U x = 0; x < n; x++)
      if (b[x].zone == 1)
        for (U j = p[x]; j < p[x + 1]; j++)
          degree[edge[j] & mask]++;
    for (U x = 0; x < n; x++)
      if (b[x].zone == 1 && !degree[x] && b[x].before < threshold)
        stack.push_back(x);
    while (!stack.empty()) {
      U x = stack.back();
      stack.pop_back();
      auto &c = b[x];
      c.zone = 0;
      for (U j = p[x]; j < p[x + 1]; j++) {
        U v = edge[j], y = v & mask;
        if (b[y].zone == 2)
          continue;
        raise(b[y].before, c.before + c.point + (v >> 31));
        if (!--degree[y] && b[y].before < threshold)
          stack.push_back(y);
      }
    }
    // These facts alone suffice. Along a path the zone cannot go back.
    // The score of a path without a live vertex is covered at its
    // last vertex in zone 0 or at the first vertex if all are in zone 2.
    for (U x = 0; x < n; x++) {
      auto a = b[x];
      if (a.zone != 1)
        answer = max(answer, a.cost());
      for (U j = p[x]; j < p[x + 1]; j++) {
        U v = edge[j];
        auto c = b[v & mask];
        U w = v >> 31;
        check(a.zone <= c.zone, "nonmonotone zones");
        if (c.zone == 2)
          check(a.after >= w + c.after + c.point, "suffix deficit");
        else if (a.zone == 0)
          check(c.before >= w + a.before + a.point, "prefix deficit");
      }
    }
  }
  // Keep just zone 1. Point marks on time rows are vertex weights.
  void compact(vector<U> &labels, U d, U threshold, U &best) {
    certify(threshold, best);
    vector<U> map(b.size(), highBit);
    U count = 0, used = 0;
    for (U x = 0; x < b.size(); x++)
      if (b[x].zone == 1)
        map[x] = count++;
    for (U x = 0; x < b.size(); x++)
      if (b[x].zone == 1) {
        U k = map[x], a = p[x], z = p[x + 1];
        p[k] = used;
        b[k] = b[x];
        labels[k] = labels[x];
        for (U j = a; j < z; j++)
          if (map[edge[j]] != highBit)
            edge[used++] = map[edge[j]];
      }
    cout << "audit " << d << " " << threshold << " " << b.size() << " "
         << edge.size() << " " << count << " " << used << " " << best << endl;
    p[count] = used;
    p.resize(count + 1);
    b.resize(count);
    labels.resize(count);
    edge.resize(used);
  }
};

// Gate numbers and the order of choices differ from the packed generator.
// A gate stores the high-offset a and a low carry. At a gain it also
// records which high carry was used to calculate the preceding prefix.
struct Boundary {
  int grow, c, e, h;
  int offset() const { return h - e; }
  U id() const { return grow ? 4 + 10 * (2 * e + c) + h : 2 * e + c; }
};
Boundary decode(U x) {
  if (x < 4)
    return {0, int(x % 2), int(x / 2), 0};
  int y = x - 4;
  return {1, y / 10 % 2, y / 20, y % 10};
}
struct Option {
  D in, out, gate;
};
struct Choices {
  array<Option, 38> choice{};
  array<D, 20> at{};
  D n = 0;
};
array<Choices, 88> table;
void initialize() {
  for (U id = 0; id < 88; id++) {
    Boundary s = decode(id % 44);
    auto &t = table[id];
    int d = s.grow ? 10 : 1;
    for (int q = 0; q < 19; q++) {
      t.at[q] = t.n;
      // Enumerate the high digit by the two cut equations, with a
      // in [-1,d-1]. At a gain the current high digit is already known.
      for (int h = 0; h < 10; h++) {
        if (s.grow && s.h != h)
          continue;
        int a = q + 10 * s.offset() - d * h;
        int c = (q + s.c) / 10, l = (q + s.c) % 10;
        if (a < -1 || a >= d || (id >= 44 && l != h))
          continue;
        for (int f = 0; f <= 1; f++) {
          int next = a + f;
          if (next < 0 || next > 9 || (!s.grow && next))
            continue;
          U g = Boundary{s.grow, c, f, next}.id();
          check(t.n < 38 && g < 44, "bad cut");
          t.choice[t.n++] = {D(q), D(h + l), D(g)};
        }
      }
    }
    t.at[19] = t.n;
  }
}

struct Result {
  Digits r{};
  U gate;
  bool marked;
};
Result calculate(const Digits &q, int n, int e) {
  array<int, 26> top{};
  int c = 0;
  top[n] = e;
  for (int i = n - 1; i >= 0; i--) {
    top[i + 1] += q[i];
    top[i] = top[i + 1] / 10;
    top[i + 1] %= 10;
  }
  Result r;
  r.marked = true;
  for (int i = 0; i < n; i++) {
    int h = top[i + 1 - top[0]], l = (q[i] + c) % 10;
    c = (q[i] + c) / 10;
    r.r[i] = h + l;
    r.marked &= h == l;
  }
  r.gate = Boundary{top[0], c, e, top[0] ? top[n] : 0}.id();
  return r;
}
struct Known {
  Digits q, r;
  D n, gate;
};
struct Records {
  Graph g;
  vector<U> labels;
  vector<Known> fixed;
  // Labels either index the old, longer input pair or are raw gates.
  void next(U d) {
    vector<U> first(labels.size() + 1);
    auto rule = [&](U i) -> const Choices & {
      U x = labels[i];
      U gate = x & highBit ? x & mask : fixed[x].gate;
      return table[gate + 44 * g.b[i].point];
    };
    auto known = [&](U x) { return !(x & highBit) && fixed[x].n > d; };
    for (U i = 0; i < labels.size(); i++)
      first[i + 1] = known(labels[i]) ? 1 : rule(i).n;
    scan(first);
    check(first.back() <= 600000000, "layer too large");
    Graph fresh(first.back());
    vector<U> ids(first.back());
    // Adjacent time rows are joined by a range lookup on the
    // successor's input digit. No bit masks or packed sums are used.
    auto visit = [&](U i, bool emit) {
      U x = labels[i];
      bool k = known(x);
      for (U u = first[i]; u < first[i + 1]; u++) {
        Option op = k ? Option{fixed[x].q[d], fixed[x].r[d], 0}
                      : rule(i).choice[u - first[i]];
        U write = emit ? fresh.p[u] : 0;
        if (!emit) {
          ids[u] = k ? x : highBit | op.gate;
          fresh.b[u] = g.b[i];
        }
        for (U p = g.p[i]; p < g.p[i + 1]; p++) {
          U j = g.edge[p], y = labels[j];
          if (known(y)) {
            if (fixed[y].q[d] != op.out)
              continue;
            if (emit)
              fresh.edge[write] = first[j];
            write++;
          } else {
            auto &a = rule(j).at;
            U from = first[j] + a[op.out], end = first[j] + a[op.out + 1];
            if (emit)
              for (; from < end; from++)
                fresh.edge[write++] = from;
            else
              write += end - from;
          }
        }
        if (!emit)
          fresh.p[u + 1] = write;
        else if (write != fresh.p[u + 1])
          return false;
      }
      return true;
    };
#pragma omp parallel for schedule(dynamic, 32768)
    for (U i = 0; i < labels.size(); i++)
      visit(i, false);
    scan(fresh.p);
    fresh.edge.resize(fresh.p.back());
    bool ok = true;
#pragma omp parallel for schedule(dynamic, 32768) reduction(&& : ok)
    for (U i = 0; i < labels.size(); i++)
      ok &= visit(i, true);
    check(ok, "layer size disagreement");
    labels.swap(ids);
    g = move(fresh);
  }
};
struct Reader {
  struct Entry {
    U link = 0;
    D n = 0, cost = 0;
  };
  vector<Entry> v;
  vector<Digits> parents;
  vector<U> slots;
  Graph g;
  U load(U i, Digits q, U depth) {
    D ceiling = 103;
    int t = getchar_unlocked();
    check(t >= 0 && depth <= 25, "truncated price table");
    v[i].n = depth;
    if (t != 255) {
      check(depth && t <= ceiling, "invalid price");
      return v[i].cost = t;
    }
    check(depth < 25 && v.size() + 19 <= nodes, "invalid branch");
    U start = v.size();
    v[i].link = start;
    v.resize(start + 19);
    parents.push_back(q);
    U best = 0;
    for (U x = (i == 0); x <= 18; x++) {
      q[depth] = x;
      best = max(best, load(start + x, q, depth + 1));
    }
    return v[i].cost = best;
  }
  Digits input(U i) const {
    Digits q = parents[(i - 1) / 19];
    q[v[i].n - 1] = (i - 1) % 19;
    return q;
  }
  U locate(Result const &z, U k) const {
    U j = 0;
    for (U m = 0; m < k && v[j].link; m++)
      j = v[j].link + z.r[m];
    return j;
  }
  int loss(U i, U j, Result const &z) const {
    return 1 + v[i].cost - v[j].cost - 11 * z.marked;
  }
  void read() {
    v.resize(1);
    v.reserve(nodes);
    parents.reserve(nodes / 19);
    check(load(0, {}, 0) == 103 && v.size() == nodes && getchar() == EOF &&
              !ferror(stdin),
          "wrong input");
    g = Graph(nodes);
    auto row = [&](U i, bool save) {
      U used = 0;
      auto add = [&](U y) {
        if (save)
          g.edge[g.p[i] + used] = y;
        used++;
      };
      U first = v[i].link;
      if (first) {
        for (U j = first; j < first + 19; j++)
          if (v[j].cost == v[i].cost)
            add(j);
      } else {
        auto q = input(i);
        for (int bit = 0; bit < 2; bit++) {
          Result z = calculate(q, v[i].n, bit);
          U j = locate(z, v[i].n);
          int gap = loss(i, j, z);
          if (gap < 0 || j < 2)
            return false;
          if (!gap)
            add(j | (U(z.marked) << 31));
        }
      }
      if (!save)
        g.p[i + 1] = used;
      return !save || used == g.p[i + 1] - g.p[i];
    };
    bool ok = true;
#pragma omp parallel for schedule(dynamic, 65536) reduction(&& : ok)
    for (U i = 2; i < nodes; i++)
      ok &= row(i, false);
    check(ok, "bad inequality");
    scan(g.p);
    g.edge.resize(g.p.back());
#pragma omp parallel for schedule(dynamic, 65536) reduction(&& : ok)
    for (U i = 2; i < nodes; i++)
      ok &= row(i, true);
    check(ok, "bad tree edge count");
    B count = 0, hits = 0;
    for (U i = 2; i < nodes; i++)
      if (!v[i].link) {
        count += g.p[i + 1] - g.p[i];
        for (U p = g.p[i]; p < g.p[i + 1]; p++)
          hits += g.edge[p] >> 31;
      }
    cout << "tree " << parents.size() << " " << nodes - 1 - parents.size()
         << " " << count << " " << hits << endl;
  }

  // Test all inward extensions producing an output digit. Carry sets
  // are formed from the integer cut equations, independently of the
  // transition used in the short-target case below.
  template <class F>
  void longer(U j, bitset<44> reach, bool pal, F &emit) const {
    if (!v[j].link) {
      emit(j, 3u);
      return;
    }
    array<bitset<44>, 19> byDigit{};
    for (U u = 0; u < 44; u++)
      if (reach[u]) {
        const auto &line = table[u + 44 * pal];
        for (U k = 0; k < line.n; k++) {
          auto o = line.choice[k];
          byDigit[o.out].set(o.gate);
        }
      }
    for (U r = 0; r < 19; r++)
      if (byDigit[r].any()) {
        U k = v[j].link + r;
        if (v[k].cost != v[j].cost || (!slots.empty() && !slots[k]))
          continue;
        longer(k, byDigit[r], pal, emit);
      }
  }
  template <class F> void follow(U n, U j, const Result &z, F emit) const {
    if (v[j].link) {
      bitset<44> reach;
      reach.set(z.gate);
      longer(j, reach, z.marked, emit);
    } else {
      U options = 0;
      for (U inward = 0; inward < 2; inward++) {
        U e = inward;
        for (U k = n; k > v[j].n; k--)
          e = (z.r[k - 1] + e) / 10;
        options |= 1u << e;
      }
      emit(j, options);
    }
  }
  // The time-ordered search uses two endpoint payments. A path
  // crossing both endpoints must have total score at least 60.
  void peak() const {
    vector<U> level;
    for (U i = 2; i < nodes; i++)
      if (v[i].cost == 93 && !v[i].link) {
        auto q = input(i);
        bool even = true;
        for (U j = 0; j < v[i].n; j++)
          even &= q[j] % 2 == 0;
        if (even) {
          level.push_back(2 * i);
          level.push_back(2 * i + 1);
        }
      }
    U head = level.size(), t = 0, at29 = 0, hits = 0;
    Records paths;
    auto &data = paths.g;
    while (!level.empty()) {
      check(++t <= 101, "long run from peak");
      vector<U> next;
      // Use a fresh dictionary per time. Its numbers are indices
      // into the full layered graph, including all previous levels.
      unordered_map<U, U> seen;
      U base = data.b.size() + level.size();
      for (U r : level) {
        U i = r / 2;
        D n = v[i].n;
        U m = 103 + t - v[i].cost;
        check(m % 11 == 0 && n >= 2, "peak residue or depth");
        m /= 11;
        if (t == 29)
          at29 = max(at29, m);
        hits = max(hits, m);
        Digits q = input(i);
        auto z = calculate(q, n, r % 2);
        U j = locate(z, n);
        bool goal = m == 12 && z.marked;
        paths.labels.push_back(data.b.size());
        paths.fixed.push_back({q, z.r, n, D(z.gate)});
        data.b.push_back(
            {D(t == 1 ? 30 : 0), D(goal ? 30 : 0), D(z.marked), 1});
        if (!goal && !loss(i, j, z))
          follow(n, j, z, [&](U x, U bits) {
            for (U k = 0; k < 2; k++)
              if ((bits >> k) & 1) {
                U move = 2 * x + k;
                auto [it, newKey] = seen.emplace(move, base + next.size());
                if (newKey)
                  next.push_back(move);
                data.edge.push_back(it->second);
              }
          });
        data.p.push_back(data.edge.size());
      }
      level.swap(next);
    }
    check(at29 <= 11 && hits <= 12, "peak budget");
    cout << "peak " << head << " " << data.b.size() << " " << t << " " << at29
         << " " << hits << endl;
    U top = 0;
    data.compact(paths.labels, 0, 30, top);
    for (U d = 3; d <= 14 && !paths.labels.empty(); d++) {
      paths.next(d - 1);
      data.compact(paths.labels, d, 30, top);
    }
    check(paths.labels.empty() && top < 60, "peak join");
  }
  Records begin(U &answer) {
    g.certify(5, answer);
    // Propagate across in-tree structural arcs, checked in both
    // directions. The core itself contains no dummy slots.
    U total = 0;
    for (U x = 2; x < nodes; x++)
      if (g.b[x].zone == 1) {
        total++;
        if (v[x].link)
          for (U k = g.p[x]; k < g.p[x + 1]; k++) {
            U y = g.edge[k];
            if (g.b[y].zone == 1)
              raise(g.b[y].before, g.b[x].before);
          }
      }
    for (U x = nodes - 1; x >= 2; x--)
      if (g.b[x].zone == 1) {
        if (v[x].link)
          for (U k = g.p[x]; k < g.p[x + 1]; k++) {
            U y = g.edge[k];
            if (g.b[y].zone != 1)
              continue;
            check(g.b[y].before >= g.b[x].before, "entry cost");
            raise(g.b[x].after, g.b[y].after);
          }
        answer = max(answer, g.b[x].cost());
      }
    cout << "core " << total << " " << answer << endl;
    clearMemory(g.p);
    clearMemory(g.edge);
    slots.resize(nodes);
    // Use dense numbers only for genuine time moves. No padded sinks.
    vector<U> moves;
    moves.reserve(2 * total);
    for (U i = 2; i < nodes; i++)
      if (g.b[i].zone == 1) {
        check(moves.size() < highBit / 4, "action limit");
        slots[i] = highBit | (U(moves.size()) << 2);
        if (v[i].link)
          continue;
        auto q = input(i);
        for (U bit = 0; bit < 2; bit++) {
          auto z = calculate(q, v[i].n, bit);
          U y = locate(z, v[i].n);
          if (!loss(i, y, z) && g.b[y].zone == 1) {
            moves.push_back(i * 2 + bit);
            slots[i] |= 1u << bit;
          }
        }
      }
    U m = moves.size();
    Records out;
    out.g = Graph(m);
    out.labels = move(moves);
    auto edges = [&](U x, bool emit) {
      U r = out.labels[x], i = r / 2, n = v[i].n;
      auto z = calculate(input(i), n, r % 2);
      U y = locate(z, n);
      U write = 0;
      if (!emit)
        out.g.b[x] = {g.b[i].before, g.b[y].after, D(z.marked), 1};
      follow(n, y, z, [&](U target, U bits) {
        U tag = slots[target], id = (tag & mask) >> 2;
        for (U bit = 1; bit <= 2; bit *= 2)
          if (tag & bit) {
            if (bits & bit) {
              if (emit)
                out.g.edge[out.g.p[x] + write] = id;
              write++;
            }
            id++;
          }
      });
      if (!emit)
        out.g.p[x + 1] = write;
      return !emit || write == out.g.p[x + 1] - out.g.p[x];
    };
#pragma omp parallel for schedule(dynamic, 65536)
    for (U i = 0; i < m; i++)
      edges(i, false);
    clearMemory(g.b);
    scan(out.g.p);
    out.g.edge.resize(out.g.p.back());
    bool ok = true;
#pragma omp parallel for schedule(dynamic, 65536) reduction(&& : ok)
    for (U i = 0; i < m; i++)
      ok &= edges(i, true);
    check(ok, "action count");
    clearMemory(slots);
    out.g.compact(out.labels, 0, 5, answer);
    out.fixed.resize(out.labels.size());
#pragma omp parallel for schedule(dynamic, 32768) reduction(&& : ok)
    for (U i = 0; i < out.labels.size(); i++) {
      U a = out.labels[i];
      U x = a / 2;
      D n = v[x].n;
      Digits q = input(x);
      auto z = calculate(q, n, a % 2);
      ok &= n >= 3 && z.marked == out.g.b[i].point;
      out.fixed[i] = {q, z.r, n, D(z.gate)};
      out.labels[i] = i;
    }
    check(ok, "small depth or wrong mark");
    return out;
  }
};
void dump() {
  for (U i = 0; i < 88; i++) {
    auto &t = table[i];
    auto a = decode(i % 44);
    for (U j = 0; j < t.n; j++) {
      auto x = t.choice[j];
      auto v = decode(x.gate);
      cout << (i / 44) << " " << a.grow << " " << a.h << " " << a.c << " "
           << a.e << " " << int(x.in) << " " << int(x.out) << " " << v.h << " "
           << v.c << " " << v.e << "\n";
    }
  }
}
} // namespace
int main(int argc, char **argv) try {
  initialize();
  if (argc == 2 && string_view(argv[1]) == "rules") {
    dump();
    return 0;
  }
  check(argc == 1, "unexpected arguments");
  U best = 0;
  Records r;
  {
    Reader a;
    a.read();
    a.peak();
    r = a.begin(best);
  }
  U thresholds[] = {5, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 9, 9, 10, 10, 11};
  U d = 3;
  for (U n : thresholds) {
    if (r.labels.empty())
      break;
    r.next(d++);
    r.g.compact(r.labels, d, n, best);
  }
  check(r.labels.empty() && best <= 22, "unresolved bound");
  cout << "bound " << best << endl;
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
