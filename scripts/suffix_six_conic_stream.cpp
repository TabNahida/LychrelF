// Complete six-edge conic reduction by streamed exact trial factorization.
// Inputs are compact bitset fibres and exact signed recurrence anchors.
// Every target is either an anchor or excluded by a fully closed orbit.
// No incomplete orbit is used; any surviving target is written explicitly.
// Build with: c++ -O3 -std=c++17 scripts/suffix_six_conic_stream.cpp -o
// /tmp/suffix_six_conic_stream
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using i64 = long long;
struct Orbit {
  int p, length;
  vector<bool> residues;
  bool complete;
};
vector<int> mods = {8,   3,   5,   7,   11,  13,  17,  19,  23,  29,
                    31,  37,  41,  43,  47,  53,  59,  61,  67,  71,
                    73,  79,  83,  89,  97,  101, 103, 107, 109, 113,
                    127, 131, 137, 139, 149, 151, 167, 173};
vector<int> primes;
int residue(i64 x, int p) {
  int r = x % p;
  return r < 0 ? r + p : r;
}
Orbit orbit(i64 a, i64 c, i64 d, int p) {
  array<int, 3> start = {residue(a + 10 * c + 16 * d, p),
                         residue(9 * a + 26 * c + 64 * d, p),
                         residue(49 * a + 170 * c + 256 * d, p)},
                state = start;
  Orbit out{p, 0, vector<bool>(p, false), false};
  for (int i = 1; i <= 10000; i++) {
    out.residues[state[0]] = true;
    state = {state[1], state[2],
             residue(64LL * state[0] + 12LL * state[1] - 3LL * state[2], p)};
    if (state == start) {
      out.length = i;
      out.complete = true;
      return out;
    }
  }
  return out;
}
vector<i64> divisors(i64 n) {
  vector<pair<i64, int>> fac;
  for (int p : primes) {
    if ((i64)p * p > n)
      break;
    int e = 0;
    while (n % p == 0) {
      n /= p;
      e++;
    }
    if (e)
      fac.push_back({p, e});
  }
  if (n > 1)
    fac.push_back({n, 1});
  bool f = false;
  for (auto &entry : fac)
    if (entry.first == 5) {
      entry.second += 2;
      f = true;
    }
  if (!f)
    fac.push_back({5, 2});
  vector<i64> out = {1};
  for (auto [p, e] : fac) {
    size_t old = out.size();
    i64 power = 1;
    for (int j = 1; j <= e; j++) {
      power *= p;
      for (size_t k = 0; k < old; k++)
        out.push_back(out[k] * power);
    }
  }
  return out;
}
bool candidate(i64 a, i64 c, i64 e, i64 target, int n, i64 &base) {
  if (n < 0)
    return false;
  assert(n <= 18 && target != 0 && llabs(e) <= 85000);
  __int128 x = -2 * a - 4 * c + 16 * e, y = -18 * a - 52 * c + 64 * e,
           z = 30 * a - 84 * c + 256 * e;
  __int128 D = n == 0 ? x : n == 1 ? y : z;
  for (int k = 3; k <= n; k++) {
    __int128 t = 64 * x + 12 * y - 3 * z;
    x = y;
    y = z;
    z = t;
    D = t;
  }
  assert(D >= -100000000000000000LL && D <= 100000000000000000LL);
  if ((-D) % target)
    return false;
  __int128 quotient = (-D) / target;
  if (quotient < 2 || quotient % 16 != 2)
    return false;
  // Exact endpoint bounds give |D_n|<10^17 for 0<=n<=18.
  assert(quotient <= 100000000000000000LL && quotient <= INT64_MAX);
  base = static_cast<i64>(quotient);
  __int128 value = 8 * (__int128)base * base + 29 * (__int128)base + 38;
  int v = 0;
  while (!(value & 1)) {
    value /= 2;
    v++;
  }
  return 2 * n + 4 <= v;
}
int main(int argc, char **argv) {
  if (argc != 4) {
    cerr << "usage: helper support_file anchors_file output_prefix\n";
    return 2;
  }
  string support_path = argv[1], anchor_path = argv[2], prefix = argv[3];
  auto start = chrono::steady_clock::now();
  for (int n = 2; n <= 25000; n++) {
    bool yes = true;
    for (int p : primes) {
      if (p * p > n)
        break;
      if (n % p == 0) {
        yes = false;
        break;
      }
    }
    if (yes)
      primes.push_back(n);
  }
  ofstream unresolved(prefix + ".unresolved.tsv"),
      candidates(prefix + ".candidates.tsv"), stats(prefix + ".columns.tsv"),
      prior(prefix + ".prior.tsv");
  assert(unresolved && candidates && stats && prior);
  uint64_t totals[6] = {}, excluded[38] = {};
  uint64_t skipped_orbits = 0, orbit_states = 0;
  for (string parity : {"odd", "even"}) {
    i64 a = parity == "odd" ? 2339 : -8143, c = parity == "odd" ? -16286 : 2902,
        shift = (2 * a + 8 * c) / 15, A = parity == "odd" ? 524288 : 131072;
    map<i64, unordered_map<i64, int>> anchors;
    ifstream anc(anchor_path);
    assert(anc);
    i64 d, e;
    int count;
    string aparity;
    while (anc >> aparity >> d >> count) {
      for (int i = 0; i < count; i++) {
        i64 t;
        int n;
        assert(anc >> t >> n);
        assert(n >= -12 && n <= 18);
        if (aparity == parity) {
          assert(!anchors[d].count(t));
          anchors[d][t] = n;
        }
      }
    }
    ifstream in(support_path);
    assert(in);
    string hex, sparity;
    int columns = 0;
    while (in >> sparity >> d >> e >> hex) {
      assert(sparity == "odd" || sparity == "even");
      if (sparity != parity)
        continue;
      assert(d >= (parity == "odd" ? 6262 : -1518) &&
             d <= (parity == "odd" ? 10486 : 594));
      assert(llabs(e) <= 85000 && !hex.empty() && hex.size() < 3000);
      assert((d + shift) % 4 == 0 && (d + e) % 15 == 0);
      assert(anchors.count(d));
      vector<Orbit> os;
      for (int p : mods) {
        os.push_back(orbit(a, c, d, p));
        if (os.back().complete)
          orbit_states += os.back().length;
        else
          skipped_orbits++;
      }
      uint64_t col[6] = {};
      vector<uint64_t> bymod(mods.size());
      i64 r = (d + shift) / 4, u0 = (d + e) / 15;
      for (size_t jj = 0; jj < hex.size(); jj++) {
        char cc = hex[hex.size() - 1 - jj];
        int nib = cc <= '9' ? cc - '0' : cc - 'a' + 10;
        assert(nib >= 0 && nib < 16);
        for (int k = 0; k < 4; k++)
          if (nib & (1 << k)) {
            i64 u = u0 + 4 * static_cast<i64>(jj) + k, ee = 15 * u - d;
            assert(llabs(u) <= 5731 && llabs(ee) <= 85000);
            i64 q = 12 * r * r - 27 * r * u + 18 * u * u - A;
            assert(q && q % 3 && llabs(q) < 625000000LL);
            q = llabs(q);
            while (!(q & 1))
              q /= 2;
            i64 Z = 25 * q;
            vector<i64> ds = divisors(q);
            col[0]++;
            for (i64 divisor : ds)
              for (int sign : {-1, 1}) {
                i64 t = sign * divisor;
                col[1]++;
                auto at = anchors[d].find(t);
                if (at != anchors[d].end()) {
                  col[2]++;
                  i64 base;
                  if (candidate(a, c, ee, t, at->second, base)) {
                    col[3]++;
                    candidates << parity << '\t' << d << '\t' << ee << '\t'
                               << at->second << '\t' << base << '\n';
                  }
                  continue;
                }
                bool removed = false;
                for (size_t m = 0; m < os.size(); m++) {
                  if (m == 36)
                    prior << parity << '\t' << d << '\t' << ee << '\t' << Z
                          << '\t' << t << '\n';
                  if (os[m].complete && !os[m].residues[residue(t, os[m].p)]) {
                    excluded[m]++;
                    bymod[m]++;
                    removed = true;
                    break;
                  }
                }
                if (!removed) {
                  unresolved << parity << '\t' << d << '\t' << ee << '\t' << Z
                             << '\t' << t << '\n';
                  col[4]++;
                }
              }
          }
      }
      stats << parity << '\t' << d;
      for (int j = 0; j < 5; j++) {
        stats << '\t' << col[j];
        totals[j] += col[j];
      }
      for (auto value : bymod)
        stats << '\t' << value;
      stats << '\n';
      columns++;
      if (columns % 200 == 0)
        cerr << parity << " columns " << columns << " forms " << totals[0]
             << " targets " << totals[1] << " unresolved " << totals[4]
             << " seconds "
             << chrono::duration<double>(chrono::steady_clock::now() - start)
                    .count()
             << "\n";
    }
  }
  cerr << "TOTAL forms targets anchors candidates unresolved ";
  for (int j = 0; j < 5; j++)
    cerr << totals[j] << ' ';
  cerr << "\n";
  cerr << "skipped_orbits " << skipped_orbits << " repeated_orbit_states "
       << orbit_states << "\n";
  for (int i = 0; i < 38; i++)
    cerr << mods[i] << ':' << excluded[i] << ' ';
  cerr << "\nseconds "
       << chrono::duration<double>(chrono::steady_clock::now() - start).count()
       << "\n";
}
