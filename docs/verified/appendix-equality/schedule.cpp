// Recover all possible 53-step schedules. At depth k we permit
// either carry from the unobserved interior, even on a short word.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using Word = __uint128_t;
struct Hash {
  size_t operator()(Word x) const {
    return uint64_t(x) * 12345679 + uint64_t(x >> 64);
  }
};
using Price = array<unsigned char, 13>;
struct Node {
  int first = 0;
  Price p{};
};
vector<Node> trie(1);
void read_table() {
  string s;
  while (cin >> s) {
    if (s.size() > 18 || s[0] == 'a')
      throw logic_error("word");
    int i = 0;
    Price val{};
    for (int h = 1; h <= 12; h++) {
      int x;
      if (!(cin >> x) || x < 0 || x > 53)
        throw logic_error("price");
      val[h] = x;
    }
    for (char c : s) {
      if (c < 'a' || c > 's')
        throw logic_error("digit");
      if (!trie[i].first) {
        trie[i].first = trie.size();
        trie.resize(trie.size() + 19);
      }
      i = trie[i].first + (c - 'a');
      for (int h = 1; h <= 12; h++)
        trie[i].p[h] = max(trie[i].p[h], val[h]);
    }
  }
  if (!cin.eof() || trie.size() == 1)
    throw logic_error("table");
}

struct Schedules {
  bool feasible = false;
  uint64_t bits[4]{};
  void add(const Schedules &x) {
    if (!x.feasible)
      return;
    feasible = true;
    for (int i = 0; i < 4; i++)
      bits[i] |= x.bits[i];
  }
};
unordered_map<Word, Schedules, Hash> cache;
int depth;
Schedules search(Word w, int t, int r) {
  if (!r)
    return {true};
  if (r > t)
    return {};
  int q[18], i = 0;
  Word tmp = w;
  for (int j = depth - 1; j >= 0; --j) {
    q[j] = tmp % 19;
    tmp /= 19;
  }
  for (int j = 0; j < depth && trie[i].first; ++j)
    i = trie[i].first + q[j];
  if (trie[i].p[r] + t < 53)
    return {};
  const Word key = (w << 10) + (t << 4) + r;
  auto it = cache.find(key);
  if (it != cache.end())
    return it->second;
  Schedules answer;
  for (int e = 0; e <= 1; ++e) {
    int h = e, y[18];
    for (int j = depth - 1; j >= 0; j--) {
      int a = q[j] + h;
      y[j] = a % 10;
      h = a / 10;
    }
    int c = 0;
    Word image = 0;
    bool matched = true;
    for (int j = 0; j < depth; ++j) {
      int u = q[j] + c;
      c = u / 10;
      u %= 10;
      int v = h && j == 0 ? 1 : y[j - h];
      image = 19 * image + u + v;
      matched &= (u == v);
    }
    auto child = search(image, t - 1, r - matched);
    if (child.feasible) {
      answer.add(child);
      if (depth < 18)
        break;
      answer.bits[matched] |= uint64_t(1) << (53 - t);
      answer.bits[2 + h] |= uint64_t(1) << (53 - t);
    }
  }
  cache.emplace(key, answer);
  return answer;
}

string digits(Word v) {
  string s;
  while (v) {
    s.push_back('a' + v % 19);
    v /= 19;
  }
  reverse(s.begin(), s.end());
  return s;
}
int main() try {
  read_table();
  vector<Word> words{0};
  Schedules result;
  for (depth = 1; depth <= 18; depth++) {
    vector<Word> keep;
    cache.clear();
    for (auto w : words)
      for (int d = w == 0; d < 19; ++d) {
        Word x = 19 * w + d;
        auto row = search(x, 53, 12);
        if (row.feasible) {
          keep.push_back(x);
          if (depth == 18)
            result.add(row);
        }
      }
    words.swap(keep);
    cout << depth << ' ' << cache.size() << ' ' << words.size() << '\n';
    for (auto w : words)
      cout << digits(w) << '\n';
  }
  if (!result.feasible)
    throw logic_error("empty");
  for (int i : {0, 2})
    if ((result.bits[i] & result.bits[i + 1]) ||
        (result.bits[i] | result.bits[i + 1]) != (uint64_t(1) << 53) - 1)
      throw logic_error("ambiguous events");
  for (int i : {1, 3})
    cout << result.bits[i] << '\n';
  if (!cout)
    throw runtime_error("output");
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
