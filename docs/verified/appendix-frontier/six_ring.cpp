// Period 48, base six. Outward lift, simultaneous source/sink deletion,
// and exact Boolean products over two trips around the ten phases.
// No search limit yields a positive conclusion.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
constexpr int groups = 10;
constexpr const char *halfWord = "000101001010101001010011";
struct Hop {
  int a, b, v;
};
vector<Hop> tbl[5][1024];
struct Link {
  int a, b, v, phase;
  bool bad;
};

void check(bool ok) {
  if (!ok)
    throw logic_error("inconsistent data");
}

// Enumerate the images of every possible outer cut working forward in time.
void generate(int length, int outer, int start, int q, int j, int partial) {
  int bit = outer >> (2 * j), lo = q + (bit & 1);
  int x = lo % 6, carry = lo / 6;
  for (int h = 0; h <= 1; ++h) {
    if (j + 1 < length) {
      int y = q + h - 6 * ((bit >> 1) & 1);
      if (y >= 0 && y < 6)
        generate(length, outer, start, x + y, j + 1,
                 partial + ((carry + 2 * h) << (2 * j)));
    } else {
      int z = q - 6 * h, y = (bit >> 1) - 1 + h;
      if (z >= -1 && z <= 5 && y >= 0 && y < 6) {
        int code = partial + ((carry + 2 * (z + 1)) << (2 * j));
        tbl[length][code].push_back({start, x + y, outer});
      }
    }
  }
}
int width(const vector<Link> &g) {
  int n = 0;
  for (auto e : g)
    n = max(n, max(e.a, e.b) + 1);
  return n;
}
void trim(vector<Link> &g) {
  while (!g.empty()) {
    vector<int> markers(width(g));
    for (auto &h : g) {
      markers[h.a] |= 1;
      markers[h.b] |= 2;
    }
    int id = 0;
    for (int &x : markers) {
      if (x == 3)
        x = id++;
      else
        x = -1;
    }
    size_t old = g.size(), k = 0;
    for (auto h : g) {
      h.a = markers[h.a];
      h.b = markers[h.b];
      if (h.a >= 0 && h.b >= 0)
        g[k++] = h;
    }
    g.resize(k);
    if (k == old)
      break;
  }
}

// Keep the union of all edges on 20-step closed walks that use at least
// one marked edge. Choose such an edge as the first one. The two visits
// to a phase have separate rows in f, even if their vertices coincide.
void ring(vector<Link> &g, int span) {
  using U = uint64_t;
  int n = width(g);
  vector<vector<int>> bucket(span), src(span);
  vector<int> which(n, -1);
  for (int j = 0; j < (int)g.size(); ++j) {
    auto &h = g[j];
    bucket[h.phase].push_back(j);
    if (h.bad && which[h.a] < 0) {
      which[h.a] = 1;
      src[h.phase].push_back(h.a);
    }
  }
  if (!n)
    return;
  int found = 0;
  vector<bool> keep(g.size());
  vector<U> f(2 * n), b(n);

  for (int p = 0; p < span; ++p) {

    for (int start = 0; start < (int)src[p].size(); start += 64) {
      fill(f.begin(), f.end(), 0);
      fill(b.begin(), b.end(), 0);
      for (int j = 0; j < 64 && start + j < (int)src[p].size(); ++j)
        f[src[p][start + j]] = b[src[p][start + j]] = U(1) << j;
      // Push the 64 starting identities up to the last edge.
      for (int t = 0; t < 2 * span - 1; t++) {
        int off = t >= span ? n : 0, off2 = t + 1 >= span ? n : 0;
        for (int j : bucket[(t + p) % span]) {
          auto &h = g[j];
          if (!t && !h.bad)
            continue;
          f[off2 + h.b] |= f[off + h.a];
        }
      }
      // Pull them back from exactly the same starting vertices.
      for (int t = 2 * span - 1; t >= 0; --t) {
        int off = t >= span ? n : 0;
        const auto &slice = bucket[(p + t) % span];
        for (int j : slice)
          b[g[j].a] = 0;
        for (int j : slice) {
          auto &h = g[j];
          if (!t && !h.bad)
            continue;
          U ok = f[off + h.a] & b[h.b];
          if (ok) {
            b[h.a] |= ok;
            if (!keep[j]) {
              keep[j] = true;
              ++found;
            }
          }
        }
      }
      if (found == (int)g.size())
        break;
    }
    if (found == (int)g.size())
      break;
  }

  int j = 0;
  for (int i = 0; i < (int)g.size(); ++i)
    if (keep[i])
      g[j++] = g[i];
  g.resize(j);
}

int exterior(int length) { return 1 << (2 * length - 1); }

// Matrix ranks at each of the 19 contiguous cuts in one marked walk.
// Row paths and column paths distinguish individual edges, even if two
// labels coincide. A fixed pair of boundary vertices gives rank 0, 1 or 2.
struct Reach {
  uint64_t plain = 0, changed = 0;
};
void send(Reach &v, Reach u, bool mark) {
  v.changed |= u.changed;
  if (mark)
    v.changed |= u.plain;
  else
    v.plain |= u.plain;
}

void ranks(int seed, int depth, const vector<Link> &layer) {
  constexpr int P = 2 * groups;
  int n = width(layer);
  vector<vector<Link>> cols(groups);
  vector<int> coord(n, -1), count(groups);
  for (auto h : layer) {
    if (coord[h.a] < 0)
      coord[h.a] = count[h.phase]++;
  }
  for (auto h : layer) {
    check(coord[h.a] >= 0 && coord[h.b] >= 0);
    h.a = coord[h.a];
    h.b = coord[h.b];
    cols[h.phase].push_back(h);
  }
  vector<vector<Reach>> prefix(P);
  vector<Reach> back, prev;
  array<uint64_t, P> positive{}, two{};
  for (int a = 0; a < count[0]; a += 64) {
    for (int t = 0; t < P; ++t)
      prefix[t].assign(count[t % groups], {});
    for (int i = a; i < count[0] && i < a + 64; ++i)
      prefix[0][i].plain = uint64_t(1) << (i - a);
    back = prefix[0];
    for (int t = 0; t < P - 1; ++t)
      for (auto h : cols[t % groups])
        send(prefix[t + 1][h.b], prefix[t][h.a], h.bad);
    for (int t = P - 1; t >= 1; --t) {
      int j = t % groups;
      prev.assign(count[j], {});
      for (auto h : cols[j])
        send(prev[h.a], back[h.b], h.bad);
      back.swap(prev);
      for (int v = 0; v < count[j]; ++v) {
        auto [x, y] = prefix[t][v];
        auto [u, w] = back[v];
        positive[t] += popcount((x & w) | (y & (u | w)));
        two[t] += popcount(x & y & u & w);
      }
    }
  }
  cout << seed << ' ' << depth;
  for (int j = 1; j < P; j++)
    cout << ' ' << positive[j] << ' ' << two[j];
  cout << endl;
}
bool showRanks = false;

void solve(int seed) {
  vector<Link> layer;
  vector<int> span;
  int l = 0, u = 0, d = seed;
  for (char bit : string(halfWord)) {
    int c = 2 * d / 6, x = 2 * d % 6;
    d = x + c;
    u |= (c + 2 * (bit == '1' ? x + 1 : c)) << (2 * l);
    ++l;
    if (bit == '1') {
      int j = span.size();
      span.push_back(l);
      layer.push_back({j, j + 1, u, j, false});
      l = u = 0;
    }
  }
  check(d == seed && span.size() == groups && l == 0);
  layer.back().b = 0;
  check(any_of(layer.begin(), layer.end(),
               [&](Link e) { return e.v != exterior(span[e.phase]); }));
  for (int depth = 1; !layer.empty(); ++depth) {
    check(depth <= 500 && layer.size() <= 3000000 && width(layer) < 5000000);
    vector<Link> next;
    for (auto h : layer)
      for (auto z : tbl[span[h.phase]][h.v]) {
        bool mark = depth == 1 ? h.v != z.v : h.bad;
        next.push_back({11 * h.a + z.a, 11 * h.b + z.b, z.v, h.phase, mark});
      }
    trim(next);
    ring(next, groups);
    layer.swap(next);

    int bad = 0;
    vector<Link> out;
    vector<int> seen(width(layer));
    for (auto h : layer) {
      bad += h.bad;
      seen[h.a] = 1;
      if (h.v == exterior(span[h.phase]))
        out.push_back(h);
    }
    auto count = out.size();
    trim(out);
    // Even a single exceptional outer path would invalidate the exclusion.
    if (!out.empty())
      ring(out, groups);
    check(out.empty());
    if (showRanks)
      ranks(seed, depth, layer);
    else
      cout << seed << ' ' << depth << ' ' << layer.size() << ' '
           << std::count(seen.begin(), seen.end(), 1) << ' ' << bad << ' '
           << count << ' ' << out.size() << endl;
  }
}
int main(int argc, char **argv) {
  bool dump = argc == 2 && string(argv[1]) == "--table";
  showRanks = argc == 2 && string(argv[1]) == "--ranks";
  check(argc == 1 || dump || showRanks);
  for (int l = 1; l <= 4; l++) {
    int end = 7 * exterior(l);
    for (int o = 0; o < end; ++o)
      for (int q = 0; q < 11; q++)
        generate(l, o, q, q, 0, 0);
    if (dump)
      for (int i = 0; i < end; i++)
        for (auto [a, b, o] : tbl[l][i])
          cout << l << ' ' << i << ' ' << a << ' ' << b << ' ' << o << '\n';
  }
  if (!dump)
    for (int d = 1; d <= 4; d++)
      solve(d);
  return 0;
}
