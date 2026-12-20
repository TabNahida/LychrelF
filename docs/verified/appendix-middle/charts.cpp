// Carry machines for the eight extremal schedules after the initial
// palindrome. Six bits store one boundary at each addition.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using State = uint64_t;
struct Edge {
  int d, k;
};
struct Row {
  State s = 0;
  vector<Edge> next;
  int dist = -1;
};
string hits, growth;
int T;
map<State, int> seen;
vector<Row> nodes;
int id(State s) {
  auto [a, b] = seen.emplace(s, int(nodes.size()));
  if (b) {
    if (nodes.size() >= 2000000)
      throw runtime_error("capacity");
    nodes.push_back({s, {}});
  }
  return a->second;
}
uint64_t work = 0;
void advance(int i, int d, int t, int q, State next) {
  if (++work > 3000000000ull)
    throw runtime_error("work");
  if (t == T) {
    int k = id(next);
    nodes[i].next.push_back({d, k});
    return;
  }
  int off = 6 * t;
  int c = (nodes[i].s >> off) & 63;
  for (int a = 0; a <= 1; a++) {
    if ((q + a) / 10 != (c >> 1 & 1))
      continue;
    int x = (q + (c & 1)) % 10, y = (q + a) % 10;
    bool g = growth[t] == '1';
    int u = g ? c / 4 : y;
    if (hits[t] == '1' && x != u)
      continue;
    int z = (q + (c & 1)) / 10 + 2 * a + 4 * g * y;
    advance(i, d, t + 1, x + u, next + (State(z) << off));
  }
}
void run(string a, string b, string pat) {
  hits = a.substr(1);
  growth = b.substr(1);
  T = hits.size();
  if (T > 10)
    throw runtime_error("schedule");
  nodes.clear();
  seen.clear();
  work = 0;
  State start = 0;
  for (int t = 0; t < T; t++)
    if (growth[t] == '1')
      start += State(6) << (t * 6);
  id(start);
  for (int i = 0; i < int(nodes.size()); i++) {
    for (int d = 0; d < 10; d++)
      advance(i, d, 0, 2 * d, 0);
  }
  int n = nodes.size();
  for (auto &u : nodes) {
    if (u.s == 0)
      u.dist = 0;
  }
  int h = 0;
  while (true) {
    int added = 0;
    for (auto &u : nodes)
      if (u.dist < 0)
        for (auto &e : u.next)
          if (nodes[e.k].dist == h) {
            u.dist = h + 1;
            added++;
            break;
          }
    if (!added) {
      break;
    }
    h++;
  }
  vector<int> tag(n, 99);
  int w = pat.size();
  tag[0] = 0;
  for (int round = 0; round < n; ++round)
    for (int i = 0; i < n; ++i)
      if (tag[i] <= w) {
        for (auto e : nodes[i].next) {
          auto &v = nodes[e.k];
          if (v.dist < 0)
            continue;
          int p = tag[i] + 1;
          if (p >= w) {
            p = w;
            for (auto f : v.next)
              if (f.d && nodes[f.k].dist >= 0)
                p = 0;
          }
          if (tag[e.k] != 99 && tag[e.k] != p)
            throw logic_error("label");
          tag[e.k] = p;
        }
      }
  cout << hits << " " << growth << " " << pat << " " << n << "\n";
  for (int i = 0; i < n; i++) {
    if ((nodes[i].dist < 0) != (tag[i] == 99))
      throw logic_error("dead state");
    cout << nodes[i].s << " " << tag[i];
    for (auto e : nodes[i].next)
      cout << " " << e.d << ":" << nodes[e.k].s;
    cout << "\n";
  }
}
int main() try {
  run("101111", "010000", "50");
  run("111101", "000010", "10");
  run("10101111", "00010000", "1510");
  run("1101001111", "0010101000", "4000");
  run("1110100111", "0001010100", "200");
  run("1111010011", "0000101010", "100");
  run("11101001111", "00010101000", "2000");
  run("11110100111", "00001010100", "100");
  if (!cout)
    throw runtime_error("output");
} catch (const exception &e) {
  cerr << e.what() << endl;
  return 1;
}
