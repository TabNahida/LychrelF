// Complete normalized temporal-ring graphs with explicit resource caps.
// Direct reduced columns, breadth-first discovery, and reverse sink ranks.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <vector>
using U = unsigned __int128;
using I = uint32_t;
constexpr I LIVE = UINT32_MAX;
struct Hash {
  size_t operator()(U x) const {
    uint64_t a = uint64_t(x), b = uint64_t(x >> 64);
    a ^= b * 0x9e3779b97f4a7c15ULL;
    a ^= a >> 30;
    a *= 0xbf58476d1ce4e5b9ULL;
    a ^= a >> 27;
    return a;
  }
};
struct Step {
  I y, q;
};
struct Edge {
  I a, b;
  U word;
  I r;
};
void put(std::ostream &f, U x, int n) {
  for (int i = 0; i < n; i++) {
    f.put(char(x & 255));
    x >>= 8;
  }
}
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  int p = std::stoi(argv[1]);
  I cap = std::stoul(argv[2]);
  if (p < 1 || p > 12)
    return 2;
  std::vector<std::vector<Step>> tab(992 * 243);
  for (int q = 0; q < 992; q++) {
    int a = q & 1, d = q >> 1 & 1, e = q >> 2 & 1, r = (q >> 3) - 1;
    for (int x = 0; x < 243; x++) {
      int A = (x + a) / 122, u = (x + a) % 122;
      for (int D = 0; D < 2; D++) {
        int v = x + D - 122 * d;
        if (v < 0 || v >= 122)
          continue;
        int s = u + v, E = (s + e) / 122, lo = (s + e) % 122;
        for (int f = 0; f < 2; f++) {
          int k = r - e + f, rn = s + E - 122 * f;
          if (k < 0 || k >= 122 || rn < -1 || rn > 122)
            continue;
          bool ok = false;
          for (int F = 0; F < 2; F++)
            if (rn - E + F >= 0 && rn - E + F < 122)
              ok = true;
          if (!ok)
            continue;
          tab[q * 243 + x].push_back(
              {I(242 - lo - k), I(A + 2 * D + 4 * E + 8 * (rn + 1))});
        }
      }
    }
  }
  auto canonical = [&](U q) {
    U best = q, mask = (U(1) << (10 * p)) - 1;
    I rotation = 0;
    for (int j = 1; j < p; j++) {
      U z = ((q >> (10 * j)) | (q << (10 * (p - j)))) & mask;
      if (z < best) {
        best = z;
        rotation = j;
      }
    }
    return std::make_pair(best, rotation);
  };
  U root = 0;
  for (int t = 0; t < p; t++)
    root |= U(83) << (10 * t);
  std::vector<U> states{root};
  std::unordered_map<U, I, Hash> ix;
  ix.reserve(1000000);
  ix.emplace(root, 0);
  std::vector<Edge> edges;
  auto start = std::chrono::steady_clock::now();
  for (I source = 0; source < states.size(); source++) {
    U q = states[source];
    I rows[12];
    for (int t = 0; t < p; t++)
      rows[t] = I(q >> (10 * t) & 1023);
    auto walk = [&](auto &&self, int t, int x, int first, U target,
                    U word) -> void {
      if (t == p) {
        if (x != first)
          return;
        auto z = canonical(target);
        auto it = ix.emplace(z.first, states.size());
        if (it.second)
          states.push_back(z.first);
        edges.push_back({source, it.first->second, word, z.second});
        return;
      }
      for (auto n : tab[rows[t] * 243 + x])
        self(self, t + 1, n.y, first, target | (U(n.q) << (10 * t)),
             word | (U(x) << (8 * t)));
    };
    for (int x = 0; x < 243; x++)
      walk(walk, 0, x, x, 0, 0);
    if ((source + 1) % 100000 == 0)
      std::cout << "processed=" << source + 1 << " vertices=" << states.size()
                << " edges=" << edges.size() << " seconds="
                << std::chrono::duration<double>(
                       std::chrono::steady_clock::now() - start)
                       .count()
                << std::endl;
    if (states.size() > cap) {
      std::cout << "status=cap period=" << p << " cap=" << cap
                << " processed=" << source + 1 << " vertices=" << states.size()
                << " edges=" << edges.size() << std::endl;
      return 3;
    }
  }
  I n = states.size(), m = edges.size();
  std::vector<I> rank(n), deg(n), back(n + 1), queue;
  for (auto &e : edges) {
    deg[e.a]++;
    back[e.b + 1]++;
  }
  for (I i = 1; i <= n; i++)
    back[i] += back[i - 1];
  auto at = back;
  std::vector<I> incoming(m);
  for (auto &e : edges)
    incoming[at[e.b]++] = e.a;
  for (I i = 0; i < n; i++)
    if (!deg[i])
      queue.push_back(i);
  for (I i = 0; i < queue.size(); i++) {
    I v = queue[i];
    for (I j = back[v]; j < back[v + 1]; j++) {
      I u = incoming[j];
      rank[u] = std::max(rank[u], rank[v] + 1);
      if (!--deg[u])
        queue.push_back(u);
    }
  }
  I live = 0, D = 0;
  for (I i = 0; i < n; i++) {
    if (deg[i]) {
      rank[i] = LIVE;
      live++;
    } else
      D = std::max(D, rank[i]);
  }
  std::vector<I> order(n), remap(n);
  std::iota(order.begin(), order.end(), 0);
  std::sort(order.begin(), order.end(),
            [&](I a, I b) { return states[a] < states[b]; });
  for (I i = 0; i < n; i++)
    remap[order[i]] = i;
  for (auto &e : edges) {
    e.a = remap[e.a];
    e.b = remap[e.b];
  }
  std::sort(edges.begin(), edges.end(), [](const Edge &a, const Edge &b) {
    return std::tie(a.a, a.b, a.word, a.r) < std::tie(b.a, b.b, b.word, b.r);
  });
  std::ofstream out(argv[3], std::ios::binary);
  out.write("B122NT1\0", 8);
  for (I x : {I(p), n, m, remap[0]})
    put(out, x, 4);
  for (I i : order) {
    put(out, states[i], 16);
    put(out, rank[i], 4);
  }
  for (auto &e : edges) {
    put(out, e.a, 4);
    put(out, e.b, 4);
    put(out, e.word, 16);
    put(out, e.r, 4);
  }
  if (!out)
    return 4;
  std::cout << "status=complete period=" << p << " vertices=" << n
            << " edges=" << m << " live=" << live << " D=" << D << " seconds="
            << std::chrono::duration<double>(std::chrono::steady_clock::now() -
                                             start)
                   .count()
            << std::endl;
}
