// Enumerate palindromic lists of permitted gaps. Independently
// apply ordinary base-ten addition to every resulting palindrome.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

constexpr int limit = 256;
constexpr int all_preimages = 200;
using Digits = vector<int>;
using Counts = array<uint64_t, limit + 1>;
Counts strict{}, positive{};
constexpr uint64_t visits = 4503599627538223ULL;
constexpr uint64_t growth = 2975988565234000ULL;

void trajectory(Digits x) {
  const int n = x.size();
  if (x.front() != 1 || x.back() != 1)
    throw logic_error("end");
  Digits y;
  y.reserve(n + 54);
  x.reserve(n + 54);
  for (int t = 1; t <= 53; t++) {
    int m = x.size();
    bool pal = equal(x.begin(), x.begin() + m / 2, x.rbegin());
    if (pal != bool(visits >> (t - 1) & 1))
      throw logic_error("trace");
    if (t == 53)
      break;
    int c = 0;
    y.clear();
    for (int i = 0; i < m; i++) {
      int z = x[i] + x[m - 1 - i] + c;
      y.push_back(z % 10);
      c = z / 10;
    }
    if (c)
      y.push_back(c);
    if (c != int(growth >> t & 1))
      throw logic_error("width");
    x.swap(y);
  }
}
void count(const vector<int> &gaps, int width) {
  Digits p(width, 0);
  int place = 0;
  p[0] = p[4] = 1;
  for (int g : gaps) {
    place += g;
    p[place] = p[place + 4] = 1;
  }
  if (place + 5 != width)
    throw logic_error("length");
  trajectory(p);
  strict[width]++;
  uint64_t multiplicity = uint64_t(1) << gaps.size();
  if (width <= all_preimages) {
    vector<int> pairs;
    for (int j = 1; j < width / 2; j++)
      if (p[j])
        pairs.push_back(j);
    if (pairs.size() != gaps.size())
      throw logic_error("pairs");
    // The unknown input digit can occupy either end of each pair.
    // Position zero is the high digit in this check.
    for (uint64_t code = 0; code < multiplicity; code++) {
      Digits x(width);
      x[0] = 1;
      for (size_t k = 0; k < pairs.size(); k++) {
        int j = pairs[k];
        x[((code >> k) & 1) ? j : width - 1 - j] = 1;
      }
      int carry = 0;
      for (int j = width - 1; j >= 0; --j) {
        int v = x[j] + x[width - 1 - j] + carry;
        carry = v / 10;
        if (v % 10 != p[j])
          throw logic_error("wrong first sum");
      }
      if (carry || x.front() != 1)
        throw logic_error("leading");
    }
  }
  positive[width] += multiplicity;
}
void place(const vector<int> &gaps, int size) {
  count(gaps, size);
  for (int j = 24; size + 2 * j <= limit; j++)
    if (j != 25) {
      vector<int> next{j};
      next.insert(next.end(), gaps.begin(), gaps.end());
      next.push_back(j);
      place(next, size + 2 * j);
    }
}
int main() try {
  place({}, 5);
  for (int j = 24; j + 5 <= limit; j++)
    if (j != 25)
      place({j}, 5 + j);
  cout << "width,positive_12_by_53,including_start_12_by_52\n";
  for (int j = 1; j <= limit; ++j)
    cout << j << ',' << positive[j] << ',' << strict[j] << '\n';
  if (!cout)
    throw runtime_error("output");
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
