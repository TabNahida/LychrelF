// One representative of each cyclic binary word suffices. The returned divisor
// and the lexicographically first maximizing word determine the sharp gap.
#include <cstdint>
#include <exception>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Big = mpz_class;

struct Scan {
    unsigned s, d, g;
    Big a, q, sum, power;
    std::vector<Big> weights;
    std::string word, first;
    Big best = 0;
    uint64_t count = 0, ties = 0;

    Scan(unsigned s, unsigned d, unsigned g) : s(s), d(d), g(g) {
        if (s < 2 || s > 4096 || d < 2 || d > 1000000 || g < 2 || g > 62)
            throw std::invalid_argument(
                "expected 2..4096 ordinary rows, depth 2..1000000, rounds 2..62");
        a = Big(1) << s;
        q = (Big(1) << (s * g)) - 1;
        sum = q / (a - 1);
        Big den = a - 1;
        mpz_powm_ui(power.get_mpz_t(), den.get_mpz_t(), d - 1, q.get_mpz_t());
        weights.resize(g + 1);
        weights[g] = power;
        for (unsigned j = g; j > 1; --j)
            weights[j - 1] = (weights[j] << s) % q;
        word.assign(g + 1, '0');
    }

    void walk(unsigned next, unsigned period, const Big &value) {
        if (next > g) {
            if (g % period || period == 1)
                return;
            ++count;
            Big z;
            mpz_gcd(z.get_mpz_t(), value.get_mpz_t(), q.get_mpz_t());
            if (z >= best) {
                if (z > best) {
                    best = z;
                    ties = 0;
                    first = word.substr(1);
                }
                ++ties;
            }
            return;
        }
        // Copy the current prefix or strictly increase its next digit.
        bool one = word[next - period] == '1';
        if (!one) {
            word[next] = '0';
            walk(next + 1, period, value);
        }
        word[next] = '1';
        walk(next + 1, one ? period : next, value + weights[next]);
    }

    void run() {
        walk(1, 1, d % 2 ? sum : -sum);
        std::cout << s << ' ' << d << ' ' << g << ' ' << count << ' ' << ties << ' ' << best << ' '
                  << first << '\n';
    }
};
} // namespace

int main() {
    try {
        unsigned s, d, g;
        while (std::cin >> std::ws && !std::cin.eof()) {
            if (!(std::cin >> s >> d >> g))
                throw std::invalid_argument("expected s d g");
            Scan(s, d, g).run();
        }
        return 0;
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
