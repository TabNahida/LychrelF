// Exact initial 01-run lengths and first affine hits in binary.
// Enumerate the 10 C 00 inputs by opposite sums of C. All members of
// a class have exactly the same orbit after just one ordinary addition.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <exception>
namespace {
using namespace std;
using U = uint64_t;
using Wide = __uint128_t;
constexpr U one(unsigned i) { return U(1) << i; }
U flip(U x) {
    x = ((x >> 1) & 0x5555555555555555ull) + ((x & 0x5555555555555555ull) << 1);
    x = ((x >> 2) & 0x3333333333333333ull) + ((x & 0x3333333333333333ull) << 2);
    x = ((x >> 4) & 0x0f0f0f0f0f0f0f0full) + ((x & 0x0f0f0f0f0f0f0f0full) << 4);
    return __builtin_bswap64(x);
}
U reverse_bits(U x, unsigned d) { return flip(x) >> (64 - d); }
Wide reverse_bits(Wide x, unsigned d) {
    return ((Wide(flip(U(x))) << 64) | flip(U(x >> 64))) >> (128 - d);
}
struct Bucket {
    U count = 0, least = 0;
    void add(U n, U x) {
        if (!n)
            return;
        if (!count || x < least)
            least = x;
        count += n;
    }
};
struct Sweep {
    unsigned d;
    U classes = 0;
    array<Bucket, 128> fail{}, hits{};
    // a,b are consecutive even-time samples of lengths w-1,w.
    template <class N> void trace(N a, N b, unsigned w, U mult, U first, U delta) {
        for (;;) {
            if constexpr (sizeof(N) == sizeof(U)) {
                if (w > 62)
                    return trace<Wide>(a, b, w, mult, first, delta);
            } else if (w > 126)
                throw overflow_error("orbit exceeds the exact accumulator");
            unsigned i = w - d;
            N c = b + reverse_bits(b, w);
            if (c >> w) {
                fail[i].add(mult, first);
                return;
            }
            N z = c + reverse_bits(c, w);
            if (i == 1) {
                // z determines at most one input in the class with a
                // four-step hit at time zero. Use the two bit masks to
                // check the sums (00, 01/10, 11) without carries.
                U k = 3 * one(d - 1);
                if (z >= k && !((z - k) & 1)) {
                    U x = U((z - k) / 2);
                    if (x >= one(d - 1) && x < one(d) && (x >> (d - 2)) == 2 && !(x & 3)) {
                        U rx = reverse_bits(x, d), rf = reverse_bits(first, d);
                        if ((rx & x) == (first & rf) && (rx | x) == (first | rf)) {
                            hits[0].add(1, x);
                            if (!--mult)
                                return;
                            if (x == first)
                                first += delta;
                        }
                    }
                }
            } else if (z == 2 * a + (N(3) << (w - 2))) {
                hits[i - 1].add(mult, first);
                return;
            }
            a = b;
            b = z;
            ++w;
        }
    }
    // Choose the smaller representative for each sum-one pair.
    // Flipping the innermost such pair gives the second representative.
    void walk(unsigned i, U mult, U first, U delta) {
        if (i * 2 >= d) {
            ++classes;
            U v = first + reverse_bits(first, d);
            trace(first, v + reverse_bits(v, d), d + 1, mult, first, delta);
            return;
        }
        U a = one(i), b = one(d - 1 - i);
        walk(i + 1, mult, first, delta);
        if (b != a)
            walk(i + 1, mult * 2, first + a, b - a);
        walk(i + 1, mult, first + (a | b), delta);
    }
    void run() {
        walk(2, 1, one(d - 1), 0);
        cout << "D " << d << " " << classes << "\n";
        U total = 0;
        for (auto p : {&fail, &hits})
            for (unsigned i = 0; i < p->size(); i++) {
                auto [n, x] = (*p)[i];
                if (n)
                    cout << (p == &fail ? "F " : "H ") << i << " " << n << " " << x << "\n";
                total += n;
            }
        if (total != one(d - 4))
            throw logic_error("incomplete sweep");
        cout.flush();
    }
};
} // namespace
int main() try {
    unsigned lo, hi;
    if (!(std::cin >> lo >> hi) || lo < 4 || lo > hi || hi > 46)
        throw std::invalid_argument("need 4 <= lo <= hi <= 46");
    for (unsigned d = lo; d <= hi; d++)
        Sweep{d}.run();
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
