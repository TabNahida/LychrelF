// Independent finite checks for palindrome strings, using ordinary addition.
// For the long binary sweep, only generate palindromic initial words.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_set>

namespace {
using namespace std;
using U = uint64_t;
U reverse_base(U x, U b) {
    U y = 0;
    while (x) {
        y = b * y + x % b;
        x /= b;
    }
    return y;
}
U reflect(U x, unsigned w) {
    if (!w)
        return 0;
    x = ((x >> 1) & 0x5555555555555555ull) | ((x & 0x5555555555555555ull) << 1);
    x = ((x >> 2) & 0x3333333333333333ull) | ((x & 0x3333333333333333ull) << 2);
    x = ((x >> 4) & 0x0f0f0f0f0f0f0f0full) | ((x & 0x0f0f0f0f0f0f0f0full) << 4);
    return __builtin_bswap64(x) >> (64 - w);
}
U rev(U x, U b) { return b == 2 ? reflect(x, bit_width(x)) : reverse_base(x, b); }

void widths(U b, U limit) {
    for (U d = 1, lo = 1, hi = b; hi <= limit; lo = hi, hi *= b, ++d) {
        array<U, 32> lengths{};
        array<U, 2> hits{};
        array<unordered_set<U>, 2> images;
        for (U x = lo; x < hi; ++x) {
            U r = rev(x, b), y = x + r;
            if (y == rev(y, b)) {
                ++hits[y >= hi];
                images[y >= hi].insert(y);
            }
            if (r != x)
                continue;
            unsigned n = 1;
            while (y == rev(y, b)) {
                if (y > numeric_limits<U>::max() / 2 || ++n >= lengths.size())
                    throw overflow_error("chain");
                y += y;
            }
            ++lengths[n];
        }
        cout << "W " << b << " " << d << " " << hits[0] << " " << hits[1] << " " << images[0].size()
             << " " << images[1].size();
        for (unsigned i = 1; i < lengths.size(); ++i)
            if (lengths[i])
                cout << " " << i << " " << lengths[i];
        cout << "\n";
    }
}

// At most 57 input bits. For each palindrome generate the next two ordinary
// additions until a mismatch. Even 81*x then fits into 64 bits.
void spaced(unsigned d) {
    array<array<U, 2>, 5> tab{};
    unsigned m = d / 2;
    for (U h = U(1) << (d - m - 1); h < (U(1) << (d - m)); ++h) {
        U x = (h << m) + reflect(h >> (d % 2), m);
        U y = x;
        unsigned group = unsigned((x >> 1) & 1);
        ++tab[1][group];
        for (unsigned count = 2; count <= 5; ++count) {
            y += y;
            y += reflect(y, bit_width(y));
            if (y != reflect(y, bit_width(y)))
                break;
            if (count == 5)
                throw logic_error("fifth palindrome");
            ++tab[count][group];
        }
    }
    cout << "S " << d;
    for (unsigned i = 1; i <= 4; ++i)
        cout << " " << tab[i][0] << " " << tab[i][1];
    cout << endl;
}
} // namespace
int main() try {
    widths(2, U(1) << 28);
    for (U b = 3; b <= 128; ++b)
        widths(b, U(1) << 22);
    for (unsigned d = 1; d <= 57; ++d)
        spaced(d);
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
