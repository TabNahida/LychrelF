// Exact finite-horizon maxima in the relaxation with three digit pairs.
#include <algorithm>
#include <iostream>
#include <stdexcept>
using namespace std;
constexpr int V = 18 * 19 * 19;
int value[V][11];
struct Edge {
  int to, mark, inc;
};
int code(int a, int b, int c) { return ((a - 1) * 19 + b) * 19 + c; }
Edge edge(int v, int carry) {
  int q[] = {v / 361 + 1, v / 19 % 19, v % 19}, high[3];
  for (int j = 2; j >= 0; --j) {
    int x = q[j] + carry;
    high[j] = x % 10;
    carry = x / 10;
  }
  int w[3], c = 0, m = 1;
  for (int j = 0; j < 3; ++j) {
    int a = q[j] + c;
    c = a / 10;
    a %= 10;
    int b = carry ? (j ? high[j - 1] : 1) : high[j];
    w[j] = a + b;
    m &= int(a == b);
  }
  return {code(w[0], w[1], w[2]), m, carry};
}
int main() try {
  for (int t = 1; t <= 10; ++t) {
    for (int i = 0; i < V; ++i) {
      for (int e = 0; e <= 1; e++) {
        auto r = edge(i, e);
        value[i][t] = max(value[i][t], r.mark + value[r.to][t - 1]);
      }
    }
  }
  for (auto &p : value) {
    for (int i = 0; i <= 10; ++i)
      cout << (i ? " " : "") << p[i];
    cout << '\n';
  }
  if (!cout)
    throw runtime_error("output");
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
