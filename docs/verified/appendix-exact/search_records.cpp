// Seek lower bounds on the time to each of the first twelve visits.
// A price p requires 106 <= 2 * remaining steps + p. A finer cell
// is exposed only when the budget reaches zero remaining visits too soon.
// The prices here guide a search. merge_records.cpp rebuilds the actual
// certificate on the common refinement of all twelve partitions.
#include <algorithm>
#include <cstdint>
#include <functional>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Code = __uint128_t;
// Up to 29 base-19 digits fit in the unsigned 128-bit key.
constexpr int X = 19;
struct Edge {
  int to = 0;
  bool match = false;
  int g = 0;
};
// Even clocks must follow the proposed schedule to earn both units.
// An odd clock already has a unit of slack. req inverts this monotone rule.
using U = unsigned long long;
U marks = 4503599627538223ull, grow = 2975988565234000ull;
bool bad(Edge e, int i) {
  return i < 106 && i % 2 == 0 &&
         (((marks >> (i / 2)) & 1) != e.match ||
          int((grow >> (i / 2)) & 1) != e.g);
}
int pay(Edge e, int i) { return i + 2 - bad(e, i); }
int req(Edge e, int next) {
  int x = max(0, next - 2);
  return x + int(pay(e, x) < next);
}

struct Node {
  Code code;
  int k;
  int remaining;
  int first = -1;
  int price = 0, active = -1;
  Edge e[2]{};
};
struct Search {
  static constexpr int T = 106, depth = 29;
  int cap;
  vector<Node> v;

  uint64_t pulls = 0, splits = 0;
  // Feed the unknown inner high carry through the opposite pairs,
  // then propagate the low carry in the other direction. A one-digit
  // overflow shifts all high output digits and inserts a leading 1.
  void mapEdge(int i, int bit, bool force = false) {
    const int k = v[i].k;
    Code d = v[i].code;
    int h = bit;
    int q[30], y[30];
    for (int j = k - 1; j >= 0; j--) {
      q[j] = d % X;
      d /= X;
      int w = q[j] + h;
      y[j] = w % 10;
      h = w / 10;
    }
    int carry = 0, u = v[i].remaining;
    bool match = true;
    int w[30];
    for (int j = 0; j < k; j++) {
      int t = q[j] + carry, low = t % 10, high = h && j == 0 ? 1 : y[j - h];
      if (low != high)
        match = false;
      carry = t / 10;
      w[j] = low + high;
    }
    u -= (match || force);
    for (int j = 0; j < k; j++) {
      if (v[u].first >= 0)
        u = v[u].first + w[j] - (j == 0);
    }
    if (u <= 0)
      throw logic_error("zero leading sum");
    v[i].e[bit] = {u, match || force, h};
  }

  struct Frame {
    int i, slot;
    size_t log;
  };
  struct Change {
    int i, old;
  };
  vector<Frame> path;
  vector<Change> trail;
  string digits(Code x) {
    string s;
    do {
      s.push_back('a' + x % 19);
      x /= 19;
    } while (x);
    reverse(s.begin(), s.end());
    return s;
  }
  void branch(int i) {
    int level = v[i].k;
    if (level >= depth || v[i].first >= 0)
      throw logic_error("branch");
    if (v.size() >= 36000000)
      throw length_error("capacity");
    int n = v.size();
    v[i].first = n;
    for (int j = level == 0; j < X; ++j) {
      v.push_back({v[i].code * X + j, level + 1, v[i].remaining});
      v.back().price = v[i].price;
    }
    if (++splits % 10000 == 0)
      cerr << "Split " << splits << " pulls " << pulls << " trail "
           << trail.size() << endl;
  }
  void reset(int i, int p) {
    v[i].price = p;
    if (v[i].first >= 0)
      for (int j = v[i].first; j < v[i].first + X; j++)
        reset(j, p);
  }
  // Positive indices denote cells that were leaves when entered.
  // On rollback, descendants created in the meantime inherit the
  // previous budget. Negative indices denote pre-existing branches.
  void enter(int u, int x) {
    v[u].active = path.size();
    path.push_back({u, 0, trail.size()});
    trail.push_back({v[u].first < 0 ? u : -u, v[u].price});
    v[u].price = x;
  }
  // Reaching zero outstanding visits too early, or returning to an active
  // vertex with a smaller budget, calls for finer cells. Undo just the suffix
  // starting at the earliest of the shortest leaves on that path.
  void conflict(int start) {
    int best = -1, level = depth;
    for (int s = int(path.size()) - 1; s >= start; s--) {
      const auto &t = v[path[s].i];
      if (t.first < 0 && t.k <= level && t.k < depth) {
        level = t.k;
        best = s;
      }
    }
    if (best < 0) {
      cerr << "conflict at cap, length " << path.size() - start << " depth "
           << depth << endl;
      for (int j = start; j < int(path.size()); j++)
        if (v[path[j].i].first < 0) {
          cerr << digits(v[path[j].i].code) << ':' << path[j].slot - 1 << ' ';
        }
      cerr << endl;
      throw logic_error("limit");
    }
    size_t limit = path[best].log;
    while (trail.size() > limit) {
      auto e = trail.back();
      trail.pop_back();
      if (e.i > 0)
        reset(e.i, e.old);
      else
        v[-e.i].price = e.old;
    }
    int count = path.size();
    for (int s = best; s < count; s++) {
      int i = path[s].i;
      v[i].active = -1;
      if (v[i].first < 0 && v[i].k == level)
        branch(i);
    }
    path.resize(best);
    if (!path.empty())
      path.back().slot--;
  }
  // Demand a cap on u. The pending path stores unresolved dependencies.
  // A deeper target lookup is needed only when its former leaf split.
  void reach(int u) {
    trail.clear();
    path.clear();
    enter(u, cap);
    while (!path.empty()) {
      auto &row = path.back();
      int i = row.i;
      auto &t = v[i];
      int slot = row.slot++;
      if (slot >= (t.first < 0 ? 2 : X)) {
        path.pop_back();
        t.active = -1;
        continue;
      }
      pulls++;
      int x = t.price, w;
      if (t.first < 0) {
        auto &e = t.e[slot];
        if (!e.to || (v[e.to].first >= 0 && v[e.to].k < t.k))
          mapEdge(i, slot);
        w = e.to;
        x = pay(e, x);
      } else
        w = t.first + slot;
      if (v[w].price <= x)
        continue;
      if (v[w].active >= 0)
        conflict(v[w].active);
      else if (!v[w].remaining && x < T)
        conflict(0);
      else
        enter(w, x);
    }
  }

  vector<int> limit;
  vector<char> expand;
  using Pair = pair<int, int>;
  priority_queue<Pair, vector<Pair>, greater<Pair>> work;
  void demand(int i, int m) {
    if (v[i].price > m)
      throw logic_error("budget");
    if (limit[i] <= m)
      return;
    limit[i] = m;
    work.emplace(m, i);
  }
  void split(int i) {
    if (expand[i])
      return;
    if (v[i].first < 0)
      throw logic_error("split");
    expand[i] = true;
    for (int j = !v[i].k; j < 19; ++j)
      demand(v[i].first + j - (!v[i].k), limit[i]);
  }
  // To inherit the coarser prefix certificate one may count a
  // spurious match as a visit. Never suppress a genuine match.
  // Among safe choices, expose the shortest supporting prefix.
  bool suffix(int i, int e, bool act) {
    const auto &node = v[i];
    int q[30], y[30], z[30];
    const int k = node.k;
    int h = e;
    Code w = node.code;
    for (int j = k - 1; j >= 0; --j) {
      q[j] = w % 19;
      w /= 19;
      int d = q[j] + h;
      y[j] = d % 10;
      h = d / 10;
    }
    bool hit = true;
    int c = 0;
    for (int j = 0; j < k; ++j) {
      int x = q[j] + c;
      int a = (j == 0 && h) ? 1 : y[j - h];
      c = x / 10;
      z[j] = a + x % 10;
      if (a != x % 10)
        hit = false;
    }
    int best = 0, length = k + 1, take = 0;
    for (int g = hit; g <= 1; ++g) {
      int m = pay({0, bool(g), h}, limit[i]);
      int u = node.remaining - g;
      for (int j = 0; j <= k; ++j) {
        if (limit[u] <= m)
          return true;
        if (v[u].price <= m) {
          if (j < length) {
            best = g;
            take = m;
            length = j;
          }
          break;
        }
        if (v[u].first < 0 || j == k)
          break;
        u = v[u].first + z[j] - (j == 0);
      }
    }
    if (length > k)
      return false;
    if (act) {
      int u = node.remaining - best;
      for (int j = 0; j < length; ++j) {
        split(u);
        u = v[u].first + z[j] - (j == 0);
      }
      demand(u, take);
    }
    return true;
  }
  // Tighten constraints in order of increasing price.
  void prune(const int *threshold) {
    limit.assign(v.size(), T + 1);
    expand.assign(v.size(), false);
    limit[0] = v[0].price = T;
    for (int i = 1; i <= 12; ++i) {
      v[i].price = 0;
      for (int j = 0; j < 18; ++j)
        v[i].price = max(v[i].price, v[v[i].first + j].price);
      limit[i] = T - threshold[i];
      split(i);
    }
    size_t sz = 0;
    while (!work.empty()) {
      auto [m, i] = work.top();
      work.pop();
      if (limit[i] < m)
        continue;
      if (expand[i]) {
        for (int j = 0; j < 19; ++j)
          demand(v[i].first + j, m);
      } else if (suffix(i, 0, false) && suffix(i, 1, false)) {
        suffix(i, 0, true);
        suffix(i, 1, true);
      } else
        split(i);
    }
    int depthSeen = 0;
    for (int i = 13; i < int(v.size()); ++i)
      if (!expand[i] && limit[i] <= T) {
        auto &t = v[i];
        cout << t.remaining << ' ' << digits(t.code) << ' ' << limit[i] << '\n';
        depthSeen = max(depthSeen, t.k);
        ++sz;
      }
    if (!cout)
      throw runtime_error("write failed");
    cerr << "Leaves " << sz << " depth " << depthSeen << endl;
  }
  void solve() {
    int prefix[] = {0, 1, 3, 5, 7, 11, 15, 19, 21, 23, 31, 35, T};
    for (int t = 0; t <= 12; ++t)
      v.push_back({0, 0, t, -1, t == 0 ? T : T + 1});
    for (int t = 0; t <= 12; ++t)
      branch(t);
    for (int t = 12; t >= 1; --t) {
      cap = T - prefix[t];
      for (int i = v[t].first; i < v[t].first + 18; ++i)
        while (v[i].price > cap)
          reach(i);
    }
    // Validate the whole resulting graph independently of the trail.
    cerr << "Reached " << v.size() << " visits " << pulls << endl;
    for (int i = 13; i < int(v.size()); i++) {
      auto &t = v[i];
      if (!t.remaining)
        continue;
      if (t.first < 0) {
        for (int h = 0; h <= 1; h++) {
          mapEdge(i, h);
          auto e = t.e[h];
          if (t.price < req(e, v[e.to].price)) {
            mapEdge(i, h, true);
            e = t.e[h];
          }
          if (t.price < req(e, v[e.to].price)) {
            cerr << "entry " << i << " " << t.remaining << " " << digits(t.code)
                 << " " << t.price << " to " << e.to << " " << v[e.to].remaining
                 << " " << digits(v[e.to].code) << " " << v[e.to].price
                 << " h=" << h << "\n";
            throw logic_error("entry");
          }
        }
      } else
        for (int j = t.first; j < t.first + X; j++)
          if (v[j].price > t.price)
            throw logic_error("parent");
      if (t.price < 0 || t.price > T)
        throw logic_error("cap");
    }
    // Starting from zero, compute the least nonnegative price for
    // this partition. The previous checked prices bound this process.
    for (auto &t : v)
      t.price = t.remaining ? 0 : T;
    int rounds = 0;
    for (;;) {
      int cnt = 0;
      rounds++;
      for (int i = int(v.size()) - 1; i > 12; --i) {
        auto &t = v[i];
        if (!t.remaining)
          continue;
        int p = t.price;
        if (t.first < 0) {
          for (auto e : t.e)
            t.price = max(t.price, req(e, v[e.to].price));
        } else
          for (int j = t.first; j < t.first + X; j++)
            t.price = max(t.price, v[j].price);
        cnt += (p != t.price);
      }
      if (!cnt)
        break;
      if (rounds > 10000)
        throw logic_error("unstable");
    }
    prune(prefix);
  }
};
int main() try {
  Search s{};
  s.solve();
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
