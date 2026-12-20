// A price witness on an adaptive partition of decimal digit-sum words.
// Every leaf has two possible high carries. Prices are finalized from
// zero only after refinement has terminated.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Code = uint64_t;
// At depth at most 14, every base-19 prefix code fits in 64 bits.
constexpr int X = 19;
struct Edge {
  int to = 0, gain = 0;
};
struct Node {
  Code code;
  int k;
  int first = -1;
  int price = 0, active = -1;
  Edge e[2]{};
};
struct Search {
  int num, den, depth;
  int cap;
  vector<Node> v;

  uint64_t pulls = 0, splits = 0;
  // Feed the unknown inner high carry through the opposite pairs,
  // then propagate the low carry in the other direction. A one-digit
  // overflow shifts all high output digits and inserts a leading 1.
  void mapEdge(int i, int bit) {
    const int k = v[i].k;
    Code d = v[i].code;
    int h = bit;
    int q[15], y[15];
    for (int j = k - 1; j >= 0; j--) {
      q[j] = d % X;
      d /= X;
      int w = q[j] + h;
      y[j] = w % 10;
      h = w / 10;
    }
    int carry = 0, u = 0;
    bool match = true;
    for (int j = 0; j < k; j++) {
      int t = q[j] + carry, low = t % 10, high = h && j == 0 ? 1 : y[j - h];
      if (low != high)
        match = false;
      carry = t / 10;
      if (v[u].first >= 0)
        u = v[u].first + low + high - (j == 0);
    }
    if (u <= 0)
      throw logic_error("zero leading sum");
    v[i].e[bit] = {u, den * int(match) - num};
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
  void branch(int i) {
    int level = v[i].k;
    if (level >= depth || v[i].first >= 0)
      throw logic_error("branch");
    if (v.size() >= 36000000)
      throw length_error("capacity");
    int n = v.size();
    v[i].first = n;
    for (int j = i == 0; j < X; ++j) {
      v.push_back({v[i].code * X + j, level + 1});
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
  // A negative remaining budget, or a return to an active vertex
  // with a smaller budget, calls for finer cells. Undo just the suffix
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
          cerr << v[path[j].i].code << ' ';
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
        x -= e.gain;
      } else
        w = t.first + slot;
      if (x >= cap || v[w].price <= x)
        continue;
      if (v[w].active >= 0)
        conflict(v[w].active);
      else if (x < 0)
        conflict(0);
      else
        enter(w, x);
    }
  }
  void solve() {
    v.push_back({0, 0});
    v[0].price = cap + 1;
    branch(0);
    for (int i = 1; i < int(v.size()); i++)
      while (v[i].price > cap)
        reach(i);
    // Validate the whole resulting graph independently of the trail.
    cerr << "Reached " << v.size() << " visits " << pulls << endl;
    for (int i = 1; i < int(v.size()); i++) {
      auto &t = v[i];
      if (t.first < 0) {
        for (int h = 0; h <= 1; h++) {
          mapEdge(i, h);
          auto e = t.e[h];
          if (t.price < v[e.to].price + e.gain)
            throw logic_error("entry");
        }
      } else
        for (int j = t.first; j < t.first + X; j++)
          if (v[j].price > t.price)
            throw logic_error("parent");
      if (t.price < 0 || t.price > cap)
        throw logic_error("cap");
    }
    // Starting from zero, compute the least nonnegative price for
    // this partition. The previous checked prices bound this process.
    for (auto &t : v)
      t.price = 0;
    int rounds = 0;
    for (;;) {
      int cnt = 0;
      rounds++;
      for (int i = int(v.size()) - 1; i >= 1; --i) {
        auto &t = v[i];
        int p = t.price;
        if (t.first < 0) {
          for (auto e : t.e)
            t.price = max(t.price, v[e.to].price + e.gain);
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
    int peak = 0;
    for (auto &t : v)
      if (t.first < 0) {
        cout << t.k << ' ' << t.code << ' ' << t.price << '\n';
        peak = max(peak, t.price);
      }
    if (!cout)
      throw runtime_error("write failed");
    cerr << "Peak " << peak << " iterations " << rounds << endl;
  }
};
int main(int argc, char **argv) try {
  if (argc != 5) {
    cerr << "expected step weight, hit weight, depth, cap\n";
    return 2;
  }
  Search s{};
  s.num = stoi(argv[1]);
  s.den = stoi(argv[2]);
  s.depth = stoi(argv[3]);
  s.cap = stoi(argv[4]);
  if (s.cap < 1 || s.cap > 1000000 || s.num <= 0 || s.num >= s.den ||
      s.den > 1000 || s.depth <= 0 || s.depth > 14)
    return 2;
  s.solve();
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
