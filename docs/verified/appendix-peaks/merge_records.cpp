// Merge the shapes of the twelve prefix trees and recompute every
// price, including prices of unused intermediate prefixes. Each state
// now carries all twelve prices. The incoming prices are discarded.
#include <algorithm>
#include <array>
#include <deque>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Word = __uint128_t;
constexpr int T = 53, N = 12;
using V = array<unsigned char, N + 1>;
constexpr V init{T, 52, 51, 50, 49, 47, 45, 43, 42, 41, 37, 35, 0};
struct Edge {
  int to;
  bool match;
};
struct Node {
  Word digits;
  int k;
  int kids = 0;
  Edge e[2]{};
  V price{}, limit{};
  bool split = false, queued = false;
};
vector<Node> u;
void extend(int s) {
  if (u[s].kids)
    return;
  if (u.size() > 40000000)
    throw length_error("capacity");
  int n = u.size();
  u[s].kids = n;
  for (int j = s == 0; j < 19; ++j)
    u.push_back({u[s].digits * 19 + j, u[s].k + 1});
}
string word(Word w) {
  string s;
  do {
    s += 'a' + (w % 19);
    w /= 19;
  } while (w);
  reverse(s.begin(), s.end());
  return s;
}
void read() {
  u.push_back({0, 0});
  int h, p;
  string w;
  while (cin >> h >> w >> p) {
    if (p < 0 || p > T || h < 1 || h > N || int(w.size()) > 29 || w[0] == 'a')
      throw logic_error("row");
    int s = 0;
    for (char a : w) {
      if (a < 'a' || a > 's')
        throw logic_error("code");
      extend(s);
      s = u[s].kids + (a - 'a') - (s == 0);
    }
  }
}
Edge image(int i, int h, int *path = nullptr) {
  auto &a = u[i];
  int q[30], y[30], k = a.k;
  Word d = a.digits;
  for (int j = k - 1; j >= 0; --j) {
    q[j] = d % 19;
    d /= 19;
    int v = q[j] + h;
    y[j] = v % 10;
    h = v / 10;
  }
  bool match = true;
  int c = 0, s = 0;
  for (int j = 0; j < k; ++j) {
    int low = q[j] + c, high = h && j == 0 ? 1 : y[j - h];
    c = low / 10;
    low %= 10;
    match &= low == high;
    if (u[s].kids)
      s = u[s].kids + low + high - (s == 0);
    if (path)
      path[j] = s;
  }
  return {s, match};
}
// Compute the least fixed point of the lower constraints on prices.
void relax() {
  for (int i = 0; i < int(u.size()); ++i) {
    auto &v = u[i];
    v.price.fill(0);
    v.price[0] = T;
    if (!v.kids)
      for (int j = 0; j <= 1; ++j)
        v.e[j] = image(i, j);
  }
  for (int steps = 1;; ++steps) {
    bool any = false;
    for (int i = int(u.size()) - 1; i >= 0; --i) {
      auto &s = u[i];
      V v = s.price;
      if (s.kids) {
        for (int j = i == 0; j < 19; ++j) {
          auto &p = u[s.kids + j - (i == 0)].price;
          for (int h = 1; h <= N; ++h)
            v[h] = max(v[h], p[h]);
        }
      } else {
        for (auto e : s.e) {
          auto &p = u[e.to].price;
          for (int h = 1; h <= N; ++h)
            if (v[h] + 1 < p[h - e.match])
              v[h] = p[h - e.match] - 1;
        }
      }
      if (s.price != v) {
        s.price = v;
        any = true;
      }
    }
    if (!any) {
      cerr << "Relaxed " << steps << " nodes " << u.size() << " costs";
      for (auto x : u[0].price)
        cerr << " " << int(x);
      cerr << endl;
      break;
    }
    if (steps > 100)
      throw logic_error("iteration");
  }
  if (u[0].price != init)
    throw logic_error("bound");
}
deque<int> tasks;
void limit(int i, int h, int p) {
  if (u[i].limit[h] <= p)
    return;
  if (u[i].price[h] > p)
    throw logic_error("cost");
  for (; h <= N && u[i].limit[h] > p; ++h)
    u[i].limit[h] = p;
  if (!u[i].queued) {
    tasks.push_back(i);
    u[i].queued = true;
  }
}
void impose(int s) {
  if (!u[s].kids)
    throw logic_error("more");
  u[s].split = true;
  for (int j = s == 0; j < 19; ++j) {
    int i = u[s].kids + j - (s == 0);
    for (int h = 1; h <= N; ++h)
      limit(i, h, u[s].limit[h]);
  }
}
// Propagate a price requirement only as far into the image tree as needed.
bool use(int s, int r, bool commit) {
  int path[30];
  auto e = image(s, r, path);
  auto &v = u[s];
  if (e.match && v.limit[1] < 52)
    return false;
  for (int h = 1; h <= N - e.match; ++h) {
    int p = v.limit[h + e.match] + 1;
    if (p >= init[h])
      continue;
    if (u[e.to].price[h] > p)
      return false;
    if (commit) {
      for (int j = 0; j < v.k; ++j) {
        int i = path[j];
        if (u[i].limit[h] <= p)
          break;
        if (u[i].price[h] <= p) {
          limit(i, h, p);
          break;
        }
        if (!u[i].split)
          impose(i);
      }
    }
  }
  return true;
}
size_t prune() {
  for (auto &s : u) {
    s.limit.fill(T);
    s.split = s.queued = false;
  }
  u[0].limit = init;
  impose(0);
  while (!tasks.empty()) {
    int i = tasks.front();
    tasks.pop_front();
    u[i].queued = false;
    if (u[i].split || !use(i, 0, false) || !use(i, 1, false))
      impose(i);
    else {
      use(i, 0, true);
      use(i, 1, true);
    }
  }
  size_t count = 0;
  for (auto &s : u)
    if (!s.split && s.limit[N] != T)
      count++;
  cerr << "Retained " << count << endl;
  return count;
}
int main() try {
  read();
  if (!cin.eof() || !u[0].kids)
    throw logic_error("input");
  relax();
  prune();
  for (auto &s : u)
    if (!s.split && s.limit[N] != T) {
      cout << word(s.digits);
      for (int h = 1; h <= N; ++h)
        cout << ' ' << int(s.limit[h]);
      cout << '\n';
    }
  if (!cout)
    throw logic_error("write");
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
