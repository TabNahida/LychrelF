// Check spatial cuts for the unique 53-step schedule. A state at
// each time is c + 2*h + 4*y, with c the low carry, h the high
// carry and y the preceding high output digit on an overflow.
//
// 0 means no admissible path through all required matches,
// 1 means every path has the requested boundary, and
// 2 requests refinement (the parent is replaced by both children).
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Boundary = array<int, 53>;
constexpr int K = 45;
using Word = array<unsigned char, K>;
struct Hash {
  size_t operator()(const Word &w) const {
    uint64_t a = 0;
    for (auto x : w)
      a = a * 53 + x;
    return a;
  }
};
bool hit[53];
string grow = "00001010100010101001001010101010101001010100100101010";
Boundary start() {
  Boundary b{};
  for (int j = 0; j < 53; ++j) {
    int d = grow[j] - '0';
    b[j] = 6 * d;
  }
  return b;
}
int k;
Boundary incoming;

unordered_map<Word, char, Hash> dp[53];
int cut = 0;
Boundary goal;
size_t countNodes = 0;
int visit(const Word &v, int t) {
  if (t >= 53)
    return cut == 0 ? 2 : 1;
  auto [iter, fresh] = dp[t].emplace(v, 0);
  if (!fresh)
    return iter->second;
  countNodes++;
  int ok = 0;
  unsigned char y[K + 1], a[K + 1], c[K + 1];
  bool shift = grow[t] == '1';
  for (int e = 0; e <= 1; e++) {
    a[k] = e;
    for (int i = k - 1; i >= 0; i--) {
      int r = v[i] + a[i + 1];
      y[i] = r % 10;
      a[i] = r / 10;
    }
    int g = incoming[t];
    if ((g >> 1 & 1) != a[0])
      continue;
    c[0] = g & 1;
    Word w{};
    bool valid = true;
    for (int i = 0; i < k; i++) {
      int z = v[i] + c[i], x = z % 10,
          h = shift ? (i == 0 ? g / 4 : y[i - 1]) : y[i];
      c[i + 1] = z / 10;
      if (hit[t] && x != h) {
        valid = false;
        break;
      }
      w[i] = x + h;
    }
    if (!valid)
      continue;
    int x = visit(w, t + 1);
    if (x == 1 && cut > 0 &&
        (c[cut] + 2 * a[cut] + 4 * (shift ? y[cut - 1] : 0)) != goal[t])
      x = 2;
    ok = max(ok, x);
    if (ok == 2)
      break;
  }
  iter->second = ok;
  return ok;
}
void reset(int width, Boundary pre) {
  k = width;
  incoming = pre;
  for (auto &d : dp)
    d.clear();
  countNodes = 0;
}
int check(string s) {
  Word x{};
  if (s.size() != size_t(k))
    throw logic_error("length");
  for (int j = 0; j < k; j++)
    x[j] = s[j] - 'a';
  return visit(x, 0);
}
string text(vector<int> ones, int m) {
  string s(m, 'a');
  for (int x : ones)
    if (x < m)
      s[x] = 'b';
  return s;
}

Boundary mode(int i) {
  Boundary ret = start();
  if (i == 1) {
    ret[49] = 35;
    ret[50] = 3;
    ret[51] = 7;
  }
  if (i == 2)
    ret.fill(0);
  return ret;
}

int main(int argc, char **argv) try {
  if (argc != 2)
    return 2;
  for (int t : {1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18, 53})
    hit[t - 1] = true;
  int state = stoi(argv[1]);
  if (state < 0 || state > 2)
    return 2;
  auto base = mode(state);
  vector<string> w = {state == 2 ? "a" : "b"};
  int L = 45;
  size_t total = 0;
  for (int r = 2; r <= L && w.size(); ++r) {
    vector<string> group[4], next;
    for (auto u : w)
      for (char a : {'a', 'b'}) {
        string s = u + a;
        int expect = 3;
        if (state == 2)
          expect = (s[1] == 'a' ? 2 : 0);
        else if (r >= 25 && s.substr(0, 24) == text({0, 4}, 24)) {
          if (s[24] == 'b')
            expect = 1;
          else if (r >= 27 && s[25] == 'a')
            expect = s[26] == 'a' ? 2 : 0;
        }
        group[expect].push_back(s);
      }
    size_t cnt = 0;
    int closed = 0, impossible = 0;
    for (int j = 0; j <= 3; ++j)
      if (group[j].size()) {
        reset(r, base);
        cut = j == 3 ? 0 : state == 2 ? 1 : j == 1 ? 24 : 26;
        goal = mode(j);
        for (auto s : group[j]) {
          int z = check(s);
          if (z == 2)
            next.push_back(s);
          else if (z == 1)
            closed++;
          else
            impossible++;
          cout << s << ' ' << j << ' ' << z << '\n';
        }
        cnt += countNodes;
      }
    total += cnt;
    w.swap(next);
    cerr << state << " length " << k << " words " << w.size() << " closed "
         << closed << " impossible " << impossible << " visits " << cnt
         << " total " << total << endl;
    cout.flush();
    if (w.size() > 500)
      break;
  }
  if (!w.empty() || !cout)
    return 2;
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
