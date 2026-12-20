// Independent period-48 audit. Keep all twenty time coordinates, invert
// the four types of column groups, and filter with two reachability flags.
// A flag records whether at least one first-layer label has changed.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int G = 20;
using Word = std::uint64_t;
struct Pair {
  int left, right, boundary;
};
std::vector<Pair> table[5][896];
int unit(int size) { return 2 * (1 << (2 * (size - 1))); }
void require(bool ok) {
  if (!ok)
    throw std::runtime_error("audit failed");
}

// Work backwards from the innermost cut and the last incoming carry.
// Every ordinary step has 2q+c predetermined once the high carry is fixed.
void ordinary(int j, int inner, int t, int next, int packed,
              std::vector<Pair> &store) {
  if (j < 0) {
    store.push_back({t, next, packed});
    return;
  }
  int known = (inner >> (2 * j)) & 3;
  int C = known % 2, H = known / 2;
  for (int h : {0, 1}) {
    int k = t + 6 * (C + h) - H;
    if (k < 0)
      continue;
    int q = k / 2, c = k % 2, low = q + c - 6 * C, high = q + H - 6 * h;
    if (q > 10 || low < 0 || low > 5 || high < 0 || high > 5)
      continue;
    ordinary(j - 1, inner, q, next, packed + ((c + 2 * h) << (2 * j)), store);
  }
}
void build(int l, int inner) {
  int end = unit(l);
  int W = inner / end, C = (inner / (end / 2)) % 2;
  for (int h : {1, 0})
    for (int c : {1, 0}) {
      int q = W + 6 * h - 1, x = q + c - 6 * C;
      if (q < 0 || q > 10 || x < 0 || x > 5)
        continue;
      for (int y = 5; y >= 0; y--)
        ordinary(l - 2, inner, q, x + y, (y + 1 - h) * end + c * (end / 2),
                 table[l][inner]);
    }
}

struct Arc {
  int src, dst, label;
  bool mark, keep;
};
using Stage = std::vector<Arc>;
using Levels = std::array<Stage, G>;
using Size = std::array<int, G>;

Size compact(Levels &links, Size n) {
  for (;;) {
    std::array<std::vector<int>, G> f;
    for (int i = 0; i < G; ++i)
      f[i].resize(n[i], 0);
    for (int i = 0; i < G; ++i)
      for (auto e : links[i]) {
        f[i][e.src] |= 1;
        f[(i + 1) % G][e.dst] |= 2;
      }
    std::fill(n.begin(), n.end(), 0);
    for (int i = 0; i < G; ++i)
      for (int &x : f[i])
        x = x == 3 ? n[i]++ : -1;
    bool done = true;
    for (int i = 0; i < G; ++i) {
      for (Arc &e : links[i]) {
        e.src = f[i][e.src];
        e.dst = f[(i + 1) % G][e.dst];
      }
      if (std::erase_if(links[i], [](Arc e) { return e.src < 0 || e.dst < 0; }))
        done = false;
    }
    if (done)
      return n;
  }
}

struct Flag {
  Word any = 0, marked = 0;
};
void extend(Flag &b, Flag a, bool mark) {
  b.any |= a.any;
  b.marked |= mark ? a.any : a.marked;
}

// Prefixes and suffixes around a fixed time origin. The start vertex
// is the same on both sides, while the midpoint is unrestricted.
void support(Levels &z, const Size &n) {
  int k = int(std::min_element(n.begin(), n.end()) - n.begin());
  int m = *std::max_element(n.begin(), n.end());
  std::array<std::vector<Flag>, G + 1> f;
  for (int i = 0; i <= G; i++)
    f[i].resize(n[(k + i) % G]);
  std::vector<Flag> back(m), prev(m);
  for (int first = 0; first < n[k]; first += 64) {
    for (auto &row : f)
      std::fill(row.begin(), row.end(), Flag{});
    for (int r = first; r < std::min(first + 64, n[k]); ++r)
      f[0][r].any = Word(1) << (r - first);
    for (int i = 0; i < G; ++i) {
      for (const auto &e : z[(k + i) % G])
        extend(f[i + 1][e.dst], f[i][e.src], e.mark);
    }
    std::fill(back.begin(), back.end(), Flag{});
    bool active = false;
    for (int r = first; r < std::min(first + 64, n[k]); ++r) {
      back[r].any = f[0][r].any & f[G][r].marked;
      if (back[r].any)
        active = true;
    }
    if (!active)
      continue;
    for (int i = G - 1; i >= 0; --i) {
      int j = (k + i) % G;
      std::fill(prev.begin(), prev.begin() + n[j], Flag{});
      for (auto &e : z[j]) {
        Flag src = f[i][e.src], dst = back[e.dst];
        if ((e.mark && (src.any & dst.any)) || (src.marked & dst.any) ||
            (src.any & dst.marked))
          e.keep = true;
        extend(prev[e.src], dst, e.mark);
      }
      back.swap(prev);
    }
  }
  for (auto &row : z)
    std::erase_if(row, [](auto e) { return !e.keep; });
}

// Test the exterior separately with the same marked-walk semantics.
void audit(const Size &length, const Levels &z, const Size &n) {
  Levels outer;
  for (int i = 0; i < G; i++) {
    for (auto e : z[i])
      if (e.label == unit(length[i]))
        outer[i].push_back({e.src, e.dst, e.label, e.mark, false});
    if (outer[i].empty())
      return;
  }
  Size ext = compact(outer, n);
  support(outer, ext);
  for (auto &row : outer)
    require(row.empty());
}

void solve(int seed) {
  const std::string schedule =
      "000101001010101001010011000101001010101001010011";
  Levels z;
  Size length{}, n{};
  n.fill(1);
  int d = seed, k = 0, packed = 0;
  for (char c : schedule) {
    int bit = d >= 3;
    d = (2 * d) % 5;
    packed += (bit + 2 * (c == '1' ? d + 1 - bit : bit)) << (2 * length[k]++);
    if (c == '1') {
      require(length[k] >= 1 && length[k] <= 4);
      z[k].push_back({0, 0, packed, false, false});
      k++;
      packed = 0;
    }
  }
  require(k == G && d == seed);
  bool start = true;
  for (int j = 0; j < G; j++)
    start &= z[j].front().label == unit(length[j]);
  require(!start);
  for (int depth = 1;; depth++) {
    require(depth <= 500);
    Levels next;
    for (int i = 0; i < G; ++i) {
      require(n[i] <= 3000000);
      for (const auto &e : z[i])
        for (auto m : table[length[i]][e.label])
          next[i].push_back(
              {m.left * n[i] + e.src, m.right * n[(i + 1) % G] + e.dst,
               m.boundary, depth == 1 ? e.label != m.boundary : e.mark, false});
    }
    z.swap(next);
    for (int &x : n)
      x *= 11;
    n = compact(z, n);
    support(z, n);
    n = compact(z, n);
    audit(length, z, n);
    int total = 0, marked = 0, outer = 0;
    for (int j = 0; j < G; j++)
      for (auto e : z[j]) {
        ++total;
        marked += e.mark;
        outer += e.label == unit(length[j]);
      }
    std::cout << seed << ' ' << depth << ' ' << total << ' '
              << std::accumulate(n.begin(), n.end(), 0) << ' ' << marked << ' '
              << outer << " 0" << std::endl;
    if (total == 0)
      break;
  }
}
} // namespace
int main(int argc, char **argv) {
  bool dump = argc == 2 && std::string(argv[1]) == "--table";
  require(argc == 1 || dump);
  for (int l = 4; l >= 1; l--)
    for (int i = 0; i < 7 * unit(l); i++) {
      build(l, i);
      if (dump)
        for (auto z : table[l][i])
          std::cout << l << ' ' << i << ' ' << z.left << ' ' << z.right << ' '
                    << z.boundary << '\n';
    }
  if (!dump)
    for (int d = 4; d >= 1; d--)
      solve(d);
}
