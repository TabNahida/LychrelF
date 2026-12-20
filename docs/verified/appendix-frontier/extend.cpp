// Use the archived solvers only for their local operations and their
// independently generated endpoint sets. Every cap lists the entire
// rotation class still requiring a decision.
#define main frozen_main
#ifdef INVERSE
#include "audit_one_run_frontiers.cpp"
#else
#include "one_run_frontiers.cpp"
#endif
#undef main
#include <cstdlib>
#include <fstream>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>

using U = std::uint64_t;
using Block = unsigned _BitInt(256);
struct BlockHash {
  std::size_t operator()(Block key) const {
    U h = 0;
    for (int r = 0; r < 4; r++)
      h = (h ^ U(key >> (r * 64))) * 0x9e3779b97f4a7c15ULL;
    return h ^ (h >> 36);
  }
};
constexpr size_t budget = 3000000;
std::string spell(U m, int p) {
  std::string w(p, '0');
  for (int i = 0; i < p; ++i)
    if ((m >> i) & 1)
      w[i] = '1';
  return w;
}
U canonicalMask(U m, int p) {
  U w = m;
  for (int j = 1; j < p; ++j) {
    m = (m >> 1) | ((m & 1) << (p - 1));
    w = std::max(w, m);
  }
  return w;
}
void ensure(bool ok) {
  if (!ok)
    throw std::runtime_error("coverage failure");
}
struct Result {
  U visits = 0, depth = 0;
  bool done = true;
};

#ifdef INVERSE
Result exhaust_one(U mask, std::vector<Block> &first) {
  Schedule s(mask);
  std::unordered_set<Block, BlockHash> cache;
  Cursor cursor;
  Result row;
  for (auto &k : first)
    k = s.normalize(k);
  auto &front = first;
  while (!front.empty()) {
    if (row.visits + front.size() > budget) {
      row.done = false;
      break;
    }
    ++row.depth;
    row.visits += front.size();
    for (auto v : front) {
      for (auto t : s.bulk)
        if (t == v)
          throw std::runtime_error("terminal cut");
      if (row.visits >= 128 && !cache.insert(v).second)
        continue;
      cursor.expand(v, s);
      if (cursor.next.size() + row.visits > budget) {
        row.done = false;
        return row;
      }
    }
    front.clear();
    front.swap(cursor.next);
  }
  return row;
}
#else
Result exhaust_one(const Rules &r, const std::string &word) {
  Pattern p(r, word);
  Worker a(p), b(p);
  a.expand(0, true);
  ensure(!a.out.empty());
  std::unordered_set<Block, BlockHash> cache;
  Result row;
  while (!a.out.empty()) {
    if (row.visits + a.out.size() > budget) {
      row.done = false;
      break;
    }
    ++row.depth;
    row.visits += a.out.size();
    for (auto v : a.out) {
      if (row.visits > 80 && !cache.insert(v).second)
        continue;
      for (auto t : p.targets)
        if (t == v)
          throw std::runtime_error("terminal cut");
      b.expand(v);
      if (row.visits + b.out.size() > budget) {
        row.done = false;
        return row;
      }
    }
    a.out.clear();
    a.out.swap(b.out);
  }
  return row;
}
#endif

int main(int argc, char **argv) {
  ensure(argc == 5);
  int radix = std::atoi(argv[1]), p = std::atoi(argv[2]),
      g = std::atoi(argv[3]);
  ensure(p >= 2 && p <= 62 && g > 0 && g * 2 <= p &&
         (radix == 6 || radix == 10));
  std::ofstream out(argv[4], std::ios::binary);
  std::vector<std::pair<U, U>> keys;
#ifdef INVERSE
  period = p;
  growth = g;
  prepare(radix);
  auto roots = std::make_unique<Roots>();
  roots->find();
  keys.reserve(roots->groups.size());
  for (auto &[k, v] : roots->groups)
    keys.emplace_back(canonicalMask(k, p), k);
  std::sort(keys.begin(), keys.end());
#else
  static Rules rules(radix);
  {
    auto src = std::make_unique<Endpoints>(radix, p, g);
    keys.reserve(src->masks.size());
    for (auto k : src->masks)
      keys.emplace_back(k, k);
  }
  std::sort(keys.begin(), keys.end());
#endif
  std::cerr << "Enumerated " << radix << " " << p << " " << g << " "
            << keys.size() << std::endl;
  U last = 0, cnt = 0, pending = 0, total = 0, depth = 0;
  for (auto [k, orig] : keys) {
    ensure(k > last && std::popcount(k) == g && (k >> (p - 1)) == 1);
    last = k;
    for (int i = 0; i < 8; i++)
      out.put(char((k >> (8 * i)) & 255));
#ifdef INVERSE
    auto row = exhaust_one(orig, roots->groups.at(orig));
#else
    auto row = exhaust_one(rules, spell(k, p));
#endif
    if (row.done) {
      ++cnt;
      total += row.visits;
      depth = std::max(depth, row.depth);
    } else {
      ++pending;
      std::cout << "Pending " << spell(k, p) << " " << row.visits << " "
                << row.depth << std::endl;
    }
    if ((cnt + pending) % 5000000 == 0)
      std::cerr << "Examined " << cnt + pending << std::endl;
  }
  out.close();
  ensure(out && keys.size() == cnt + pending);
  std::cout << "Row " << radix << " " << p << " " << g << " " << keys.size()
            << " " << cnt << " " << pending << " " << total << " " << depth
            << std::endl;
}
