// Independent six-edge verification by sieving roots of a quadratic in u.
// No producer code is imported. Raw canonical conics are reconstructed at
// every supported point, factors are obtained by modular root progressions,
// and signed divisors are deduplicated after adjoining factors 1,5,25.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using I = long long;
const vector<int> moduli = {8,   3,   5,   7,   11,  13,  17,  19,  23,  29,
                            31,  37,  41,  43,  47,  53,  59,  61,  67,  71,
                            73,  79,  83,  89,  97,  101, 103, 107, 109, 113,
                            127, 131, 137, 139, 149, 151, 167, 173};
int mod(I n, int p) {
  int r = n % p;
  return r < 0 ? r + p : r;
}
int power(int a, int exponent, int p) {
  I result = 1;
  while (exponent) {
    if (exponent & 1)
      result = result * a % p;
    a = (I)a * a % p;
    exponent /= 2;
  }
  return result;
}
struct Prime {
  int p, inverse36;
  vector<int16_t> square_roots;
};
vector<Prime> prime_data() {
  vector<bool> composite(25001);
  vector<Prime> result;
  for (int p = 2; p <= 25000; p++)
    if (!composite[p]) {
      for (int m = p + p; m <= 25000; m += p)
        composite[m] = true;
      if (p < 5)
        continue;
      Prime row{p, power(36, p - 2, p), vector<int16_t>(p, -1)};
      for (int x = 0; x < p; x++)
        row.square_roots[(I)x * x % p] = x;
      result.push_back(move(row));
    }
  return result;
}
struct Orbit {
  int p, period;
  bool complete;
  vector<bool> seen_values;
};
Orbit build_orbit(I a, I c, I d, int p) {
  array<int, 3> first = {mod(a + 10 * c + 16 * d, p),
                         mod(9 * a + 26 * c + 64 * d, p),
                         mod(49 * a + 170 * c + 256 * d, p)},
                v = first;
  Orbit out{p, 0, false, vector<bool>(p, false)};
  do {
    if (out.period == 10000)
      return out;
    out.seen_values[v[0]] = true;
    out.period++;
    int next = mod(64LL * v[0] + 12LL * v[1] - 3LL * v[2], p);
    v[0] = v[1];
    v[1] = v[2];
    v[2] = next;
  } while (v != first);
  out.complete = true;
  return out;
}
bool get_base(I a, I c, I e, I target, int index, I &base) {
  if (index < 0)
    return false;
  assert(index <= 18 && target != 0 && llabs(e) <= 85000);
  vector<__int128> values = {-2 * a - 4 * c + 16 * e, -18 * a - 52 * c + 64 * e,
                             30 * a - 84 * c + 256 * e};
  for (int n = 3; n <= index; n++)
    values.push_back(64 * values[n - 3] + 12 * values[n - 2] -
                     3 * values[n - 1]);
  __int128 numerator = -values[index];
  assert(numerator >= -100000000000000000LL &&
         numerator <= 100000000000000000LL);
  if (numerator % target)
    return false;
  __int128 quotient = numerator / target;
  if (quotient < 2 || quotient % 16 != 2 || quotient > INT64_MAX)
    return false;
  assert(quotient <= 100000000000000000LL);
  base = static_cast<I>(quotient);
  __int128 norm = 8 * quotient * quotient + 29 * quotient + 38;
  int valuation = 0;
  while (norm % 2 == 0) {
    valuation++;
    norm /= 2;
  }
  return 2 * index + 4 <= valuation;
}
int main(int argc, char **argv) {
  assert(argc == 4);
  string prefix = argv[3];
  ifstream support(argv[1]), anchors_input(argv[2]);
  assert(support && anchors_input);
  map<pair<string, I>, vector<pair<I, int>>> anchors;
  string parity;
  I d;
  int size;
  while (anchors_input >> parity >> d >> size) {
    auto &row = anchors[{parity, d}];
    while (size--) {
      I t;
      int n;
      assert(anchors_input >> t >> n);
      assert(n >= -12 && n <= 18);
      row.push_back({t, n});
    }
    sort(row.begin(), row.end());
  }
  auto primes = prime_data();
  ofstream columns(prefix + ".columns.tsv"),
      candidate_output(prefix + ".candidates.tsv"),
      unresolved(prefix + ".unresolved.tsv"), prior(prefix + ".prior.tsv");
  assert(columns && candidate_output && unresolved && prior);
  I minimum_e;
  string hexadecimal;
  uint64_t total_forms = 0, total_targets = 0, total_unresolved = 0,
           skipped = 0;
  while (support >> parity >> d >> minimum_e >> hexadecimal) {
    assert(parity == "odd" || parity == "even");
    assert(d >= (parity == "odd" ? 6262 : -1518) &&
           d <= (parity == "odd" ? 10486 : 594));
    assert(llabs(minimum_e) <= 85000 && !hexadecimal.empty() &&
           hexadecimal.size() < 3000);
    I a = parity == "odd" ? 2339 : -8143, c = parity == "odd" ? -16286 : 2902;
    I shift = (2 * a + 8 * c) / 15, r = (d + shift) / 4,
      A = parity == "odd" ? 524288 : 131072;
    assert((d + shift) % 4 == 0 && (d + minimum_e) % 15 == 0);
    I first_u = (d + minimum_e) / 15;
    size_t width = 4 * hexadecimal.size();
    vector<bool> supported(width);
    for (size_t j = 0; j < hexadecimal.size(); j++) {
      char digit = hexadecimal[hexadecimal.size() - 1 - j];
      int value = digit <= '9' ? digit - '0' : digit - 'a' + 10;
      assert(value >= 0 && value < 16);
      for (int bit = 0; bit < 4; bit++)
        supported[4 * j + bit] = value & (1 << bit);
    }
    assert(
        any_of(supported.begin(), supported.end(), [](bool x) { return x; }));
    while (!supported.back())
      supported.pop_back();
    width = supported.size();
    vector<I> residual(width), original(width);
    vector<vector<pair<int, int>>> factors(width);
    for (size_t i = 0; i < width; i++) {
      I u = first_u + static_cast<I>(i);
      assert(llabs(u) <= 5731);
      I q = 12 * r * r - 27 * r * u + 18 * u * u - A;
      assert(q && q % 3);
      q = llabs(q);
      assert(q < 625000000LL);
      while (q % 2 == 0)
        q /= 2;
      residual[i] = original[i] = q;
    }
    // Every odd prime factor <=25000 occurs at one of these exact roots.
    // After removing them, a composite residual would exceed 25000 squared.
    for (const auto &entry : primes) {
      int p = entry.p, discriminant = mod(72 * A - 135 * r * r, p),
          square = entry.square_roots[discriminant];
      if (square < 0)
        continue;
      int first = mod((27 * r + square) * entry.inverse36, p),
          second = mod((27 * r - square) * entry.inverse36, p);
      for (int root : {first, second}) {
        for (size_t i = mod(root - first_u, p); i < width; i += p) {
          int exponent = 0;
          while (residual[i] % p == 0) {
            residual[i] /= p;
            exponent++;
          }
          if (exponent)
            factors[i].push_back({p, exponent});
        }
        if (first == second)
          break;
      }
    }
    vector<Orbit> orbits;
    for (int p : moduli) {
      orbits.push_back(build_orbit(a, c, d, p));
      if (!orbits.back().complete)
        skipped++;
    }
    const auto &anchor_row = anchors.at({parity, d});
    uint64_t counts[5] = {};
    vector<uint64_t> by_modulus(moduli.size());
    for (size_t position = 0; position < width; position++)
      if (supported[position]) {
        I u = first_u + static_cast<I>(position), e = 15 * u - d;
        assert(llabs(e) <= 85000);
        I H = 4 * a * a + 2 * a * c + 4 * c * c, J = 15 * d + 2 * a + 8 * c,
          K = 15 * e - 2 * a - 8 * c;
        I raw = 256 * (38 * J * J - 29 * J * K + 8 * K * K) - 3000 * H;
        assert(raw % 225 == 0);
        I Z = llabs(raw / 225);
        assert(Z && Z % 3);
        while (Z % 2 == 0)
          Z /= 2;
        assert(Z == 25 * original[position]);
        vector<I> positive = {1};
        I reconstructed = 1;
        for (auto [p, exponent] : factors[position]) {
          size_t old = positive.size();
          I factor = 1;
          for (int j = 1; j <= exponent; j++) {
            factor *= p;
            reconstructed *= p;
            for (size_t i = 0; i < old; i++)
              positive.push_back(positive[i] * factor);
          }
        }
        if (residual[position] > 1) {
          I p = residual[position];
          size_t old = positive.size();
          for (size_t i = 0; i < old; i++)
            positive.push_back(positive[i] * p);
          reconstructed *= p;
        }
        assert(reconstructed == original[position]);
        vector<I> targets;
        for (I value : positive)
          for (I multiplier : {1, 5, 25}) {
            targets.push_back(value * multiplier);
            targets.push_back(-value * multiplier);
          }
        sort(targets.begin(), targets.end());
        targets.erase(unique(targets.begin(), targets.end()), targets.end());
        counts[0]++;
        counts[1] += targets.size();
        for (I target : targets) {
          assert(target && Z % target == 0);
          auto anchor = lower_bound(anchor_row.begin(), anchor_row.end(),
                                    make_pair(target, -100));
          if (anchor != anchor_row.end() && anchor->first == target) {
            counts[2]++;
            I base;
            if (get_base(a, c, e, target, anchor->second, base)) {
              counts[3]++;
              candidate_output << parity << '\t' << d << '\t' << e << '\t'
                               << anchor->second << '\t' << base << '\n';
            }
            continue;
          }
          bool excluded = false;
          for (size_t index = 0; index < orbits.size(); index++) {
            if (index == 36)
              prior << parity << '\t' << d << '\t' << e << '\t' << Z << '\t'
                    << target << '\n';
            const auto &orbit = orbits[index];
            if (orbit.complete && !orbit.seen_values[mod(target, orbit.p)]) {
              by_modulus[index]++;
              excluded = true;
              break;
            }
          }
          if (!excluded) {
            counts[4]++;
            unresolved << parity << '\t' << d << '\t' << e << '\t' << Z << '\t'
                       << target << '\n';
          }
        }
      }
    columns << parity << '\t' << d;
    for (auto value : counts)
      columns << '\t' << value;
    for (auto value : by_modulus)
      columns << '\t' << value;
    columns << '\n';
    total_forms += counts[0];
    total_targets += counts[1];
    total_unresolved += counts[4];
  }
  cerr << "forms " << total_forms << " targets " << total_targets
       << " unresolved " << total_unresolved << " incomplete_orbits_ignored "
       << skipped << '\n';
}
