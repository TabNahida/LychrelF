// Select only the constraints necessary for the initial local caps.
#include <algorithm>
#include <cstdint>
#include <functional>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int X = 19;
struct Node {
  long long code;
  int k;
  int price = 0;
  int kids = -1;
  bool required = false;
  int bound = 1000000000;
  int done = 1000000000;
};
vector<Node> tree;
void expand(int s) {
  if (tree[s].kids >= 0)
    return;
  if (tree.size() >= 36000032)
    throw length_error("capacity");
  int st = s ? 0 : 1;
  tree[s].kids = int(tree.size()) - st;
  for (int j = st; j < X; j++)
    tree.push_back({tree[s].code * X + j, tree[s].k + 1});
}
void read() {
  tree.push_back({0, 0});
  long long val;
  int k, p;
  while (cin >> k >> val >> p) {
    if (k < 1 || k > 14 || val <= 0 || p < 0 || p > 1000000)
      throw logic_error("row");
    int digs[16];
    for (int j = k - 1; j >= 0; j--) {
      digs[j] = val % X;
      val /= X;
    }
    if (val || !digs[0])
      throw logic_error("leading digit");
    int s = 0;
    for (int j = 0; j < k; j++) {
      expand(s);
      s = tree[s].kids + digs[j];
      tree[s].price = max(tree[s].price, p);
    }
  }
}

int a, b;
using Pair = pair<int, int>;
priority_queue<Pair, vector<Pair>, greater<Pair>> work;
void setLimit(int s, int m) {
  if (m < tree[s].price)
    throw logic_error("budget");
  if (m >= tree[s].bound)
    return;
  tree[s].bound = m;
  work.emplace(m, s);
}
void split(int s) {
  if (tree[s].required)
    return;
  if (tree[s].kids < 0)
    throw logic_error("too deep");
  tree[s].required = true;
  for (int j = s ? 0 : 1; j < X; j++)
    setLimit(tree[s].kids + j, tree[s].bound);
}
// A coarser cell can take the current budget if it bounds both
// carry images. Only expose enough of each target to certify the
// corresponding upper bound, starting with its shortest prefix.
int demand(int i, int h, bool commit) {
  int k = tree[i].k;
  long long w = tree[i].code;
  int q[15], y[15];
  for (int j = k - 1; j >= 0; j--) {
    q[j] = w % 19;
    w /= 19;
    int z = q[j] + h;
    y[j] = z % 10;
    h = z / 10;
  }
  int c = 0, s = 0, path[16];
  bool m = true;
  for (int j = 0; j < k; j++) {
    int u = q[j] + c, v = h && j == 0 ? 1 : y[j - h];
    c = u / 10;
    if (u % 10 != v)
      m = false;
    if (tree[s].kids >= 0)
      s = tree[s].kids + u % 10 + v;
    path[j] = s;
  }
  int cap = tree[i].bound + a - b * m;
  if (tree[s].price > cap)
    return 0;
  if (!commit)
    return 1;
  for (int j = 0; j < k; j++) {
    int t = path[j];
    if (tree[t].bound <= cap)
      return 1;
    if (tree[t].price <= cap) {
      setLimit(t, cap);
      return 1;
    }
    split(t);
  }
  throw logic_error("miss");
}
int main(int argc, char **argv) try {
  if (argc != 4)
    return 2;
  a = stoi(argv[1]);
  b = stoi(argv[2]);
  if (a <= 0 || a >= b || b > 1000 || stoi(argv[3]) < 1 ||
      stoi(argv[3]) > 1000000)
    return 2;
  read();
  if (!cin.eof())
    throw logic_error("input");
  tree[0].bound = stoi(argv[3]);
  split(0);
  uint64_t visited = 0;
  // A smaller budget supersedes all larger pending requests.
  while (work.size()) {
    auto [m, s] = work.top();
    work.pop();
    if (tree[s].done <= m || tree[s].bound < m)
      continue;
    tree[s].done = m;
    visited++;
    if (tree[s].required) {
      for (int j = 0; j < X; j++)
        setLimit(tree[s].kids + j, m);
    } else if (!(demand(s, 0, false) && demand(s, 1, false)))
      split(s);
    else {
      demand(s, 0, true);
      demand(s, 1, true);
    }
  }
  int sz = 0;
  for (auto &n : tree)
    if (n.required)
      for (int j = n.k == 0; j < X; j++) {
        auto &t = tree[n.kids + j];
        if (!t.required) {
          sz++;
          cout << t.k << " " << t.code << " " << t.bound << "\n";
        }
      }
  if (!cout)
    throw runtime_error("write failed");
  cerr << "Visits " << visited << " size " << sz << endl;
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
