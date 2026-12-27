// Binary reverse-and-add. No trajectory merging: replay each starting word literally.
#include <gmpxx.h>
#include <array>
#include <bit>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
constexpr array<unsigned, 4> seeds{4262, 17498, 33378, 33898};
using U = mp_limb_t;
static_assert(GMP_NUMB_BITS == 64 && numeric_limits<U>::digits == 64);

U mirror(U x) {
    x = ((x >> 1) & 0x5555555555555555ull) | ((x & 0x5555555555555555ull) << 1);
    x = ((x >> 2) & 0x3333333333333333ull) | ((x & 0x3333333333333333ull) << 2);
    x = ((x >> 4) & 0x0f0f0f0f0f0f0f0full) | ((x & 0x0f0f0f0f0f0f0f0full) << 4);
    return __builtin_bswap64(x);
}
unsigned width(const mpz_class &x) { return mpz_sizeinbase(x.get_mpz_t(), 2); }

void reversed(mpz_class &r, const mpz_class &x) {
    auto n = mpz_size(x.get_mpz_t());
    auto a = mpz_limbs_read(x.get_mpz_t());
    auto b = mpz_limbs_write(r.get_mpz_t(), n);
    for (size_t i = 0; i < n; ++i)
        b[i] = mirror(a[n - 1 - i]);
    unsigned shift = countl_zero(a[n - 1]);
    if (shift)
        mpn_rshift(b, b, n, shift);
    mpz_limbs_finish(r.get_mpz_t(), n);
}
mpz_class advance_by(mpz_class x, unsigned t) {
    mpz_class y;
    for (unsigned i = 0; i < t; i++) {
        reversed(y, x);
        x += y;
    }
    return x;
}
unsigned encode(unsigned start, const array<mpz_class, 4> &targets) {
    mpz_class x = start, y;
    reversed(y, x);
    unsigned flag = x == y ? 0 : 8;
    x += y;
    for (unsigned i = 0; i < 4096; ++i) {
        unsigned q = i * 16 + flag;
        reversed(y, x);
        if (x == y)
            return q;
        for (unsigned j = 0; j < targets.size(); ++j)
            if (x == targets[j])
                return q + 2 + j;
        if (x >= 8 && advance_by(x, 4) == 2 * x + (mpz_class(3) << (width(x) - 1)))
            return q + 1;
        x += y;
    }
    throw runtime_error("undecided after 4096 additions");
}
void census() {
    array<mpz_class, 4> targets;
    for (unsigned j = 0; j < targets.size(); ++j)
        targets[j] = advance_by(seeds[j], 9);
    cout << hex << setfill('0');
    for (unsigned n = 1; n <= 65535; ++n) {
        cout << setw(4) << encode(n, targets);
        if (n % 32 == 0 || n == 65535)
            cout << "\n";
    }
}

// A supplementary finite calculation. The extra overflows count gains on
// even-numbered inputs, including the starting word; odd inputs always grow.
void trace(unsigned n, unsigned steps) {
    mpz_class x = n, y;
    unsigned firstPal = 0, extra = 0, last = 0, gap = 0, at = 0;
    if (!n || n % 2 || !steps || steps > (1u << 26))
        throw invalid_argument("even positive seed and 1..2^26 steps required");
    unsigned d = width(x);
    for (unsigned t = 0; t <= steps; ++t) {
        reversed(y, x);
        if (t > 0 && !firstPal && x == y)
            firstPal = t;
        if ((t >= 16 && has_single_bit(t)) || t == steps) {
            // Each checkpoint includes a full copy of the iterate.
            cout << n << " " << t << " " << firstPal << " " << d << " " << extra << " " << last
                 << " " << gap << " " << at << " " << x.get_str(16) << endl;
        }
        if (t == steps)
            break;
        x += y;
        unsigned next = width(x);
        if (t % 2 == 0 && next > d) {
            unsigned len = (t - last) / 2;
            if (len > gap) {
                gap = len;
                at = last;
            }
            ++extra;
            last = t + 2;
        }
        if (t % 2 == 1 && next != d + 1)
            throw logic_error("missing compulsory carry");
        d = next;
    }
}
unsigned parse(string s) {
    size_t k;
    auto u = stoul(s, &k);
    if (k != s.size() || u > numeric_limits<unsigned>::max())
        throw invalid_argument("invalid integer");
    return u;
}
} // namespace
int main(int argc, char **argv) try {
    if (argc == 1)
        census();
    else if (argc == 3)
        trace(parse(argv[1]), parse(argv[2]));
    else
        throw invalid_argument("binary_frontier [even-seed steps]");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
