// Natural-order middle flattenings and two-anchor interval matrices.
// Order rows by degree, reducing over Z with unit pivots. This proves
// the same rank in every characteristic. All indices are offsets from
// the high end; the low half is read in reverse order.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Mask = __uint128_t;
using Term = pair<int, int>;
using Row = vector<Term>;
struct Hash {
  size_t operator()(Mask s) const {
    return (uint64_t(s) ^ (uint64_t(s >> 64) * 1273465471ull)) * 1198217;
  }
};
bool ok(int d) { return d == 24 || d >= 26; }
struct Op {
  int width;
  bool anchored;
  uint64_t placements = 0;
  unordered_map<Mask, int, Hash> ix;
  vector<Row> M;
  size_t sz = 0;
  int id(Mask x) {
    auto [p, f] = ix.try_emplace(x, int(ix.size()));
    if (f)
      M.emplace_back();
    return p->second;
  }
  void place(Mask support) {
    ++placements;
    Mask sub = support;
    while (true) {
      int i = id(sub), j = id(sub ^ support);
      M[i].push_back({j, 1});
      ++sz;
      if (!sub)
        break;
      sub = (sub - 1) & support;
    }
  }
  // Positions before offset 24 belong to the first fixed block or
  // are forced zero. The mask never needs more than 128 bits.
  void expand(int at, Mask support) {
    if (!ok(width - at))
      return;
    place(support);
    for (int x = at + 24; x <= width - 24; ++x)
      if (x != at + 25)
        expand(x, support | (Mask(17) << (x - 24)));
  }
  void half(int at, Mask support) {
    int d = width - 2 * at - 5;
    if (!d) {
      place(at ? support | (Mask(1) << (at - 24)) : 0);
      return;
    }
    if (!ok(d))
      return;
    if (at)
      support |= Mask(17) << (at - 24);
    place(support);
    for (int i = at + 24; 2 * i + 5 <= width; ++i)
      if (i != at + 25)
        half(i, support);
  }
  void run() {
    if (anchored)
      expand(0, 0);
    else
      half(0, 0);
    int n = ix.size();
    vector<int> ord(n), rank(n), size(n);
    for (int i = 0; i < n; i++) {
      ord[i] = i;
      size[i] = M[i].size();
    }
    sort(ord.begin(), ord.end(), [&](int x, int y) {
      return size[x] < size[y] || (size[x] == size[y] && x < y);
    });
    for (int i = 0; i < n; i++)
      rank[ord[i]] = i;
    int used = 0;
    vector<Row> P(n);
    size_t work = 0;
    for (int r : ord) {
      Row &v = M[r];
      for (auto &[c, x] : v)
        c = rank[c];
      sort(v.begin(), v.end());
      if (adjacent_find(v.begin(), v.end()) != v.end())
        throw logic_error("duplicate");
      // All omitted columns are zero. A completed row is discarded
      // only if it reduces to zero or supplies a fresh unit pivot.
      while (!v.empty()) {
        auto [p, a] = v[0];
        Row &b = P[p];
        if (!b.size()) {
          if (abs(a) != 1)
            throw logic_error("nonunit pivot");
          ++used;
          b.swap(v);
          break;
        }
        int mul = -a * b[0].second;
        work += b.size() + v.size();
        if (work > 4000000000ull)
          throw length_error("too large");
        Row w;
        int i = 1, j = 1;
        while (i < int(v.size()) || j < int(b.size())) {
          int x = i == int(v.size()) ? n : v[i].first;
          int y = j == int(b.size()) ? n : b[j].first;
          auto a = 0LL;
          if (x <= y)
            a += v[i++].second;
          if (y <= x)
            a += int64_t(mul) * b[j++].second;
          if (abs(a) > 1000000)
            throw range_error("coeff");
          if (a)
            w.push_back({min(x, y), int(a)});
        }
        v.swap(w);
      }
    }
    // For natural widths other than five the bit at offset four may
    // be supplied by either half. Its local anti-diagonal has rank two.
    int m = anchored || width == 5 ? 1 : 2;
    cout << (anchored ? "anchors" : "natural") << ',' << width << ','
         << placements << ',' << m * n << ',' << m * sz << ',' << m * used
         << '\n';
  }
};
int main() try {
  cout << "geometry,length,placements,rows,nonzeros,rank\n";
  for (int phase = 0; phase <= 1; ++phase) {
    for (int d = 1; d <= (phase ? 154 : 256); ++d) {
      Op a;
      a.width = d;
      a.anchored = phase;
      a.run();
      if (d % 20 == 0)
        cerr << phase << ' ' << d << endl;
    }
  }
  if (!cout)
    throw runtime_error("write failed");
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
