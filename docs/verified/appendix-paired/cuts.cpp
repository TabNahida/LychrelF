// Exact ranks of paired cuts. The prefix and suffix sets are
// iterated until fixed. Row and column operations use only unit
// pivots over Z. A failed reduction is an error, never a rank guess.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask = uint32_t;
constexpr int reject = 26;
using Row = vector<int>;
using Table = vector<Row>;
using Words = set<Mask>;

int step(int s, bool one) {
  if (s < 22) {
    if (!one)
      return min(21, s + 1);
    return (s == 19 || s == 21) ? 22 : reject;
  }
  if (s == 26)
    return 26;
  if (s == 25)
    return one ? 0 : reject;
  return one ? reject : s + 1;
}
bool finish(int s, bool odd) {
  return (s >= (odd ? 9 : 11) && s < 22) || (odd && s == 23);
}
int cross(int mode, int s, int x, int y) {
  if (mode == 0)
    return s;
  if (mode == 1)
    return x == y ? step(s, x) : reject;
  return (x && y) ? reject : step(s, x || y);
}

vector<Mask> prefix_sets() {
  // Index zero is a placeholder. The initial pair is prescribed.
  vector<Mask> u = {0, 1u << 22};
  while (true) {
    Mask next = 0;
    for (int i = 0; i < 26; ++i)
      if ((u.back() >> i) & 1u)
        for (int x = 0; x < 2; ++x)
          next |= (1u << step(i, x));
    next &= (1u << 26) - 1;
    if (next == u.back())
      return u;
    if (u.size() > 100)
      throw logic_error("prefix");
    u.push_back(next);
  }
}
vector<Words> suffix_sets(bool odd) {
  Mask accept = 0;
  for (int i = 0; i < 26; ++i)
    if (finish(i, odd))
      accept |= 1u << i;
  vector<Words> u = {{accept}};
  while (true) {
    Words more;
    for (auto w : u.back())
      for (int y = 0; y < 2; ++y) {
        Mask t = 0;
        for (int i = 0; i < 26; ++i)
          if ((w >> step(i, y)) & 1u)
            t |= 1u << i;
        more.insert(t);
      }
    if (more == u.back())
      return u;
    if (u.size() > 100)
      throw logic_error("suffix");
    u.push_back(more);
  }
}
int integral_rank(Table rows) {
  const int h = rows.size(), w = rows.at(0).size();
  int k = 0;
  while (k < h && k < w) {
    int r = -1, c = -1;
    bool any = false;
    for (int i = k; i < h && c < 0; ++i)
      for (int j = k; j < w; ++j) {
        any |= rows[i][j] != 0;
        if (abs(rows[i][j]) == 1) {
          r = i;
          c = j;
          break;
        }
      }
    if (c < 0) {
      if (any)
        throw logic_error("nonunit remainder");
      break;
    }
    swap(rows[r], rows[k]);
    for (int i = k; i < h; ++i)
      swap(rows[i][k], rows[i][c]);
    for (int i = k + 1; i < h; ++i) {
      int f = rows[i][k] * rows[k][k];
      if (f == 0)
        continue;
      for (int j = k; j < w; ++j) {
        int v = rows[i][j] - f * rows[k][j];
        if (abs(v) > 1000)
          throw logic_error("coefficient bound");
        rows[i][j] = v;
      }
    }
    ++k;
  }
  return k;
}

int dimension(int mode, Mask left, const Words &right) {
  Table rows;
  for (int s = 0; s < 26; ++s)
    if ((left >> s) & 1u)
      for (int x = 0; x < 1 + (mode != 0); ++x) {
        Row a;
        for (int y = 0; y < 1 + (mode != 0); ++y) {
          int t = cross(mode, s, x, y);
          for (auto w : right)
            a.push_back((w >> t) & 1u);
        }
        rows.push_back(a);
      }
  return integral_rank(rows);
}
int main() try {
  auto left = prefix_sets();
  cout << "odd,full_pairs_left,full_pairs_right,between,split_equal,split_"
          "disjoint\n";
  for (int odd = 0; odd < 2; ++odd) {
    auto right = suffix_sets(odd);
    cerr << "odd=" << odd << " left=" << left.size() - 1
         << " right=" << right.size() - 1 << "\n";
    for (size_t i = 1; i < left.size(); ++i)
      for (size_t j = 0; j < right.size(); ++j) {
        cout << odd << ',' << i << ',' << j;
        for (int mode = 0; mode < 3; ++mode)
          cout << ',' << dimension(mode, left[i], right[j]);
        cout << '\n';
      }
  }
  if (!cout)
    throw runtime_error("write failed");
} catch (const exception &e) {
  cerr << e.what() << '\n';
  return 1;
}
