// Find the first set of free positions in the width window from
// DecimalRoots.wave. Output the positions and one root for a bit string.
// Positions are zero-based from the outside. Stop at the common image.
#include "decimal_add.hpp"
#include "decimal_seed.hpp"
#include <algorithm>
#include <charconv>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using orbit_digits::Byte;
using std::string;

void require(bool ok, const char *s) {
    if (!ok)
        throw std::invalid_argument(s);
}

int arg(const string &s) {
    int a = 0;
    auto [p, ec] = std::from_chars(s.data(), s.data() + s.size(), a);
    require(ec == std::errc{} && p == s.data() + s.size() && a > 0 && a <= 100000000,
            "invalid width");
    return a;
}

int kind(int x) { return x == 0 || x == 18 ? x : 1; }

// Use ordinary division here, independently of the Lean column equations.
void local() {
    int cases = 0, level = 0, shift = 0;
    for (int a = 0; a <= 18; ++a)
        for (int b = 0; b <= 18; ++b)
            for (int u = 0; u <= 1; ++u)
                for (int v = 0; v <= 1; ++v) {
                    int l = (a + u) % 10, r = (b + (a + u) / 10) % 10;
                    int x = (a + (b + v) / 10) % 10, y = (b + v) % 10;
                    ++cases;
                    if (kind(l + x) != 1 && l + x == r + y) {
                        require(kind(a) == kind(b), "level step");
                        ++level;
                    }
                    if (kind(r + x) != 1) {
                        require(kind(a) == kind(b), "growing step");
                        ++shift;
                    }
                }
    std::cout << cases << " " << level << " " << shift << "\n";
}

void search(const string &s, int width, const string &bits) {
    require(!s.empty() && s[0] != '0' && s.size() <= size_t(width) &&
                s.find_first_not_of("0123456789") == string::npos,
            "invalid seed");
    require(bits.size() <= 10000 && bits.find_first_not_of("01") == string::npos, "invalid bits");
    int k = bits.size(), span = (k + 3) * (k + 3) + 1;
    require(width >= 2 * span + 2 && int(s.size()) <= width - span, "width window too small");
    int n = s.size();
    std::vector<Byte> x(width + 4), y(width + 4);
    std::transform(s.rbegin(), s.rend(), x.begin(), [](char c) { return Byte(c - '0'); });
    auto step = orbit_digits::routine();
    auto q = [&](int i) { return int(x[i]) + x[n - 1 - i]; };
    for (int t = 0; n <= width + 2; ++t) {
        if (n >= width - span) {
            int p = 2;
            for (; p < n / 2; ++p)
                if (q(p) >= 2 && q(p) <= 16)
                    break;
            if (p < n / 2) {
                std::vector<int> free;
                for (int j = 2; j + 2 <= n / 2 && int(free.size()) < k; ++j)
                    if (j != p && j + 1 != p && kind(q(j)) == 1)
                        free.push_back(j);
                if (int(free.size()) == k) {
                    string word(n, '0');
                    int j = 0;
                    for (int i = 0; i < n / 2; ++i) {
                        int total = q(i);
                        int high = std::max(0, total - 9);
                        if (i == 0)
                            high = std::min(9, total);
                        else if (i == p)
                            high = total <= 7 ? total : total <= 12 ? 7 : total - 9;
                        else if (i + 1 == p)
                            high = total <= 9 ? total : total - 9;
                        else if (j < k && i == free[j]) {
                            if (bits[j] == '1')
                                high = std::min(9, total);
                            ++j;
                        }
                        word[i] = '0' + high;
                        word[n - 1 - i] = '0' + total - high;
                    }
                    if (n % 2)
                        word[n / 2] = '0' + x[n / 2];
                    require(j == k && word[0] != '0', "incomplete split");
                    std::cout << t << " " << n << " " << p;
                    for (auto i : free)
                        std::cout << " " << i;
                    std::cout << "\n" << word << "\n";
                    return;
                }
            }
        }
        n += step(x.data(), y.data(), n);
        x.swap(y);
    }
    throw std::runtime_error("no family in the proved window");
}
} // namespace
int main(int argc, char **argv) try {
    if (argc == 2 && string(argv[1]) == "--local")
        local();
    else if (argc == 4)
        search(orbit_digits::read_seed(argv[1]), arg(argv[2]), argv[3]);
    else
        throw std::invalid_argument("usage: decimal_roots (SEED|-) WIDTH BITS, or --local");
    if (!std::cout)
        throw std::runtime_error("write error");
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
