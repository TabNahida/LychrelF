// Direct affine tests on all inputs in the requested width range.
// No conditions on the digits of x or on the exterior cut are used.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using U = std::uint64_t;
using namespace std;
template <unsigned R> struct Trial {
    static constexpr unsigned b = 1u << R;
    static constexpr unsigned chunk = 12 / R;
    static constexpr unsigned bits = R * chunk;
    array<unsigned, 1u << bits> rev{};

    Trial() {
        for (unsigned i = 1; i < rev.size(); ++i)
            rev[i] = (rev[i >> R] >> R) | ((i & (b - 1)) << (bits - R));
    }

    U step(U x) const {
        unsigned count = (bit_width(x) + R - 1) / R;
        U a = x, v = 0;
        while (count > chunk) {
            v = (v << bits) | rev[a & (rev.size() - 1)];
            count -= chunk;
            a >>= bits;
        }
        v = (v << (count * R)) + (rev[a] >> (bits - count * R));
        return x + v;
    }

    unsigned first(U x, unsigned d, unsigned top) const {
        U z = x;
        U c = (b + 1) * (U(1) << (R * (d - 2)));
        for (unsigned h = 1; h <= top; ++h) {
            const U p = U(1) << (R * h);
            const U goal = p * (x + c * (p - 1));
            const U limit = U(1) << (R * (d + 2 * h));
            for (unsigned i = 0; i < 2 * (R + 1); ++i) {
                z = step(z);
                // Every R+1 steps must increase the width at least once.
                // A premature extra digit at this checkpoint excludes all
                // later tests. The next reversal would also need more bits.
                if (z >= limit)
                    return 0;
            }
            if (z == goal)
                return h;
        }
        return 0;
    }

    void sweep(unsigned hi, unsigned hmax) const {
        for (unsigned d = 4; d <= hi; ++d) {
            unsigned top = min(hmax, (62 / R - d) / 2);
            if (!top)
                throw invalid_argument("test needs more than 62 bits");
            U stop = U(1) << (R * d), start = stop / b;
            for (U x = start; x < stop; ++x) {
                unsigned h = first(x, d, top);
                if (h)
                    cout << "W " << R << " " << d << " " << h << " " << x << "\n";
            }
            cout << "D " << R << " " << d << " " << top << " " << stop - start << endl;
        }
    }
};
} // namespace

int main() try {
    unsigned r, d, h;
    while (std::cin >> r) {
        if (!(std::cin >> d >> h) || r < 1 || r > 6 || d < 4 || d > 36 / r || !h || h > 24)
            throw std::invalid_argument("expected exponent, maximum width and maximum multiplier");
        switch (r) {
        case 1:
            Trial<1>().sweep(d, h);
            break;
        case 2:
            Trial<2>().sweep(d, h);
            break;
        case 3:
            Trial<3>().sweep(d, h);
            break;
        case 4:
            Trial<4>().sweep(d, h);
            break;
        case 5:
            Trial<5>().sweep(d, h);
            break;
        case 6:
            Trial<6>().sweep(d, h);
            break;
        }
    }
    if (!std::cin.eof())
        throw std::invalid_argument("invalid job");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
