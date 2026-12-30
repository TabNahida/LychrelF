// A free middle after 75 prescribed sums. Until step 340 maintain a
// common prefix and a set of possible short tails. Then let the positions
// of the mismatches diverge while retaining all 17 sums for every step.
#include "decimal_add.hpp"
#include "decimal_frontier.hpp"
#include "decimal_image.hpp"
#include <algorithm>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using namespace orbit_digits;
using namespace guard_frontier;
using decimal::Word;
constexpr int initial = 75, steps = 340, retained = 17, extra = 13;
void require(bool ok, const char *message) {
  if (!ok)
    throw runtime_error(message);
}
string display(Word q, int n) {
  string s;
  for (int i = 0; i < n; i++, q >>= 5)
    s.push_back("0123456789ABCDEFGHI"[q & 31]);
  return s;
}

vector<Word> arrive(string word) {
  int width = word.size();
  require(width == 2 * initial && word[0] != '0' &&
              word.find_first_not_of("0123456789") == string::npos,
          "need 150 end digits");
  vector<Byte> a(width + steps + 1), b(a.size());
  for (int i = 0; i < width; i++)
    a[i] = word[width - 1 - i] - '0';
  auto add = routine();
  Frontier f(initial, 65536);
  auto q = [&](int j) { return int(a[j]) + a[width - j - 1]; };
  string growth, first;
  for (int i = 0; i < steps; i++) {
    int g = add(a.data(), b.data(), width);
    int j = 0;
    while (j < f.m && b[j] == b[width + g - 1 - j])
      ++j;
    require(j < 26 && j < f.m && f.update(q, g, j + 1), "lost shared mismatch");
    growth.push_back('0' + g);
    first.push_back('A' + j);
    width += g;
    a.swap(b);
    reference(f, q);
  }
  require(f.m == 5 && f.len == 12, "incorrect final depths");
  cout << "growth " << growth << "\nfirst " << first << "\n";
  Word w = 0;
  for (int j = 0; j < f.m; j++)
    w |= Word(q(j)) << (5 * j);
  cout << "fixed " << display(w, f.m) << " " << f.tails.size() << " " << f.work
       << " " << f.layers << "\n";
  vector<Word> v;
  for (auto t : f.tails) {
    cout << display(t, f.len) << "\n";
    v.push_back(w | (Word(t) << (5 * f.m)));
  }
  return v;
}
void verify(vector<Word> v) {
  for (int i = 1; i <= extra + 1; i++) {
    vector<Word> next;
    if (i <= extra)
      next.reserve(v.size() * 2);
    size_t hits = 0;
    for (auto q : v)
      for (unsigned b : {0u, 1u}) {
        auto z = decimal::image(q, retained, b);
        hits += z.match;
        if (i <= extra)
          next.push_back(z.sums);
      }
    cout << "step " << i << " " << v.size() << " " << hits << "\n";
    if (i == extra + 1)
      break;
    require(hits == 0, "possible early hit");
    sort(next.begin(), next.end());
    next.erase(unique(next.begin(), next.end()), next.end());
    v.swap(next);
  }
  // The first eight sums suffice for the price query at the end.
  map<Word, unsigned> count;
  for (auto w : v)
    count[w & ((Word(1) << 40) - 1)]++;
  for (auto [key, n] : count)
    cout << "prefix " << display(key, 8) << " " << n << "\n";
}
} // namespace
int main() try {
  string word, more;
  require((cin >> word) && !(cin >> more), "expected just one input");
  verify(arrive(word));
  if (!cout)
    throw runtime_error("write failure");
} catch (const exception &e) {
  cerr << e.what() << '\n';
  return 1;
}
