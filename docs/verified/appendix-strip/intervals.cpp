// Interval proof of the spatial transitions for twelve visits.
// Work from the first palindrome P, using 2*digit as the first sum.
// A carry supplied by the unknown suffix ranges over both bits.
// Result 0 rules out the word, 1 forces the named boundary,
// and 2 refines a word by opening both of its children.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int T = 52, N = 110;
int plan[T] = {1, 1, 1, 2, 1, 2, 0, 3, 1, 1, 1, 2, 0, 2, 1, 2, 1, 0,
               2, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0,
               2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 1};
int edge(int t, int mode) {
  if (mode == 2)
    return 0;
  if (mode == 1 && t >= 48 && t <= 50)
    return t == 48 ? 35 : t == 49 ? 3 : 7;
  return plan[t] / 2 * 6;
}
struct I {
  int a, b;
  I add(I u) { return {a + u.a, b + u.b}; }
  I carry() { return {a / 10, b / 10}; }
  I digit() { return (a / 10 == b / 10) ? I{a % 10, b % 10} : I{0, 9}; }
};
int check(string s, int mode, int cut, int goal) {
  I q[N] = {};
  int k = s.size();
  for (int j = 0; j < k; ++j) {
    int x = 2 * (s[j] - '0');
    q[j] = {x, x};
  }
  bool know = cut > 0;
  for (int t = 0; t < T; ++t) {
    int pre = edge(t, mode);
    int c = pre % 2, h = (pre / 2) % 2, f = pre / 4;
    int g = plan[t] / 2, m = plan[t] % 2;
    I a[N + 1], y[N + 1];
    a[k] = {0, 1};
    for (int j = k - 1; j >= 0; j--) {
      auto z = q[j].add(a[j + 1]);
      a[j] = z.carry();
      y[j + 1] = z.digit();
    }
    if (a[0].a > h || a[0].b < h)
      return 0;
    y[0] = {f, f};
    I b = {c, c};
    for (int j = 0; j < k; j++) {
      auto r = q[j].add(b);
      b = r.carry();
      I x = r.digit(), u = y[j + 1 - g];
      if (m) {
        x = {max(x.a, u.a), min(x.b, u.b)};
        if (x.a > x.b)
          return 0;
        q[j] = x.add(x);
      } else
        q[j] = x.add(u);
      if (j + 1 == cut) {
        int l = b.a + 2 * a[cut].a + 4 * g * y[cut].a,
            r = b.b + 2 * a[cut].b + 4 * g * y[cut].b;
        if (l != edge(t, goal) || r != l)
          know = false;
      }
    }
  }
  return know ? 1 : 2;
}
void cover(int mode) {
  vector<string> words{mode == 2 ? "0" : "1"};
  for (int k = 2; k < N && !words.empty(); k++) {
    vector<string> grow;
    for (auto w : words)
      for (char d : {'0', '1'}) {
        auto v = w + d;
        int cut = 0, goal = 3;
        if (mode == 2) {
          cut = 1;
          goal = v[1] == '0' ? 2 : 0;
        } else if (k >= 25 && v.substr(0, 24) == "10001" + string(19, '0')) {
          if (v[24] == '1') {
            cut = 24;
            goal = 1;
          } else if (k >= 27 && v[25] == '0') {
            cut = 26;
            goal = v[26] == '1' ? 0 : 2;
          }
        }
        int state = check(v, mode, cut, goal);
        if (state == 2)
          grow.push_back(v);
        if (state != 2)
          cout << "L " << mode << " " << v << " " << (state == 0 ? 3 : goal)
               << '\n';
      }
    words.swap(grow);
    if (words.size() > 10000)
      throw logic_error("capacity");
  }
  if (!words.empty())
    throw logic_error("depth");
}

// Concrete internal boundaries certify sufficiency on every block.
// Each character encodes a layer in base 64, low layer first.
void bridge(int m, int d) {
  string word = (m == 2 ? "0" : "10001" + string(d == 1 ? 19 : 21, '0'));
  int k = word.size();
  vector<string> tape(k + 1);
  int q[N];
  for (int i = 0; i < k; ++i)
    q[i] = 2 * (word[i] - '0');
  for (int t = 0; t < T; t++) {
    int g = plan[t] / 2;
    int a[N + 1], v[N + 1];
    int pre = edge(t, m), post = edge(t, d);
    a[k] = post / 2 % 2;
    for (int j = k - 1; j >= 0; j--) {
      int z = q[j] + a[j + 1];
      a[j] = z / 10;
      v[j + 1] = g * (z % 10);
    }
    int c = pre % 2;
    v[0] = pre / 4;
    for (int j = 0; j <= k; ++j) {
      int b = c + 2 * a[j] + 4 * v[j];
      if ((j == 0 && b != pre) || (j == k && b != post))
        throw logic_error("end");
      tape[j] += char('A' + b);
      if (j == k)
        break;
      int h = g ? v[j] : (q[j] + a[j + 1]) % 10;
      int l = q[j] + c;
      if (plan[t] % 2 && l % 10 != h)
        throw logic_error("visit");
      q[j] = l % 10 + h;
      c = l / 10;
    }
  }
  cout << "B " << m << " " << d;
  for (auto &v : tape)
    cout << " " << v;
  cout << '\n';
}

int main() try {
  for (int m = 0; m < 3; m++) {
    cover(m);
    for (int d = 0; d < 3; d++)
      if (m != 2 || d != 1)
        bridge(m, d);
  }
  if (!cout)
    throw runtime_error("output");
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
