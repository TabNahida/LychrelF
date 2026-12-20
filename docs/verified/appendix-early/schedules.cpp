// A simultaneous bound on visit counts and deviations from the
// extremal schedules. Position t indexes the next edge of a trace.
// The clocks stop at 12, 16, 18, or, on a second trace, 18+8.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
constexpr int V = 18 * 19 * 19;
int value[V][27];
const string hits = "111101001111000101"
                    "10101111";
const string grow = "000010101000101010"
                    "00010000";
constexpr int origin = 512, weight = 40;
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
  for (auto &p : value)
    p[26] = origin;
  for (int t = 25; t >= 0; --t) {
    int h = hits[t] - '0', g = grow[t] - '0';
    for (int i = 0; i < V; ++i) {
      int p = (t == 0 || t == 12 || t == 16 || t == 18) ? origin : 0;
      for (int e = 0; e <= 1; e++) {
        auto [j, m, inc] = edge(i, e);
        int penalty = int(m != h) + int(inc != g);
        p = max(p, weight * (m - h) + penalty + value[j][t + 1]);
      }
      if (p > 1023 || ((t == 0 || t == 18) && p != origin))
        throw logic_error("bound");
      value[i][t] = p;
    }
  }
  for (auto &p : value) {
    for (int i = 0; i < 27; ++i)
      cout << (i ? " " : "") << p[i];
    cout << '\n';
  }
  if (!cout)
    throw runtime_error("output");
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
