// Limit only the initial endpoint recursion to a single known word.
// Search from all its possible first cuts using the frozen inverse solver.
#define main archived_main
#include "audit_one_run_frontiers.cpp"
#undef main
#include <string>

struct Begin {
  Mask mask;
  int initial;
  std::vector<Key> roots;
  void visit(int t, int x, int y, Key word, int bit) {
    if (t == period) {
      if (x + y == initial && y == 1)
        roots.push_back(word);
      return;
    }
    int q = x + y, a = q % base, c = q / base;
    if ((mask >> t) & 1) {
      if (q + 1 < base)
        return;
      int w = q + 1 - base;
      visit(t + 1, a, 1, word + (Key(c + 2 * w) << bit), bit + 2 + offset_bits);
    } else {
      for (int h : {1, 0})
        if (q + h < base)
          visit(t + 1, a, q + h, word + (Key(c + 2 * h) << bit), bit + 2);
    }
  }
};
int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  std::string bits = argv[2];
  int b = std::stoi(argv[1]);
  period = bits.size();
  growth = std::count(bits.begin(), bits.end(), '1');
  if ((b != 6 && b != 10) || period < 2 || period > 62 || growth == 0 ||
      growth > 31 || bits.back() != '1' ||
      bits.find_first_not_of("01") != std::string::npos)
    return 2;
  prepare(b);
  Mask k = 0;
  for (int i = 0; i < period; i++)
    if (bits[i] == '1')
      k += Mask(1) << i;
  Begin s{k, 0, {}};
  for (int q = 1; q <= b; q++) {
    s.initial = q;
    s.visit(0, q - 1, 1, 0, 0);
  }
  if (s.roots.empty())
    return 3;
  auto count = s.roots.size();
  auto visits = check(k, s.roots);
  std::cout << b << ' ' << bits << ' ' << count << ' ' << visits << '\n';
}
