// Exhaustive reverse-and-add preimage counts by reflected digit sums.
// Every split of a sum vector has the same image. Iterate that image by
// ordinary integer reversal until it first reaches seven or more digits.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using U = std::uint64_t;

struct Pair {
    int sum;
    U image, mass, least;
};

std::vector<Pair> choices(int b, int width, int column, const std::array<U, 7>& p) {
    if (column * 2 >= width) return {{0, 0, 1, 0}};
    const U hi = p[width-1-column], lo = p[column];
    const int lead = column == 0;
    std::vector<Pair> result;
    if (hi == lo) {
        for (int digit=lead; digit<b; ++digit)
            result.push_back({2*digit, 2*digit*lo, 1, digit*lo});
    } else {
        for (int s=lead; s<=2*b-2; ++s) {
            const int a = std::max(lead, s-(b-1));
            const int z = std::min(b-1, s);
            result.push_back({s, s*(hi+lo), U(z-a+1), a*hi+(s-a)*lo});
        }
    }
    return result;
}

template<bool binary>
U reverse(U n, int shift, U b) {
    U r = 0;
    while (n) {
        if constexpr (binary) {
            r = (r << shift) | (n & (b-1));
            n >>= shift;
        } else {
            r = r*b+n%b;
            n /= b;
        }
    }
    return r;
}

template<bool binary>
void scan(int b) {
    const int shift = std::countr_zero(unsigned(b));
    std::array<U, 7> p{1};
    for (int i=1; i<=6; ++i) p[i] = b*p[i-1];
    U goal = 0;
    for (int d : {1, 0, b-1, b-2, b-1, 0, 0}) goal = goal*b+d;
    // A seven-digit parent would produce both a low zero and a high
    // one without increasing width. Check both possible high carries.
    for (int sum=1; sum<=2*b-2; ++sum)
        for (int h : {0,1})
            if (sum % b == 0 && sum+h == 1)
                throw std::logic_error("possible equal-width parent");
    std::cout << "B " << b << ' ' << goal << '\n';
    for (int width=1; width<=6; ++width) {
        auto first = choices(b, width, 0, p);
        auto second = choices(b, width, 1, p);
        auto third = choices(b, width, 2, p);
        U tested = 0, total = 0, steps = 0;
        for (auto a : first) for (auto c : second) for (auto d : third) {
            ++tested;
            const U mass = a.mass*c.mass*d.mass;
            total += mass;
            U value = a.image+c.image+d.image;
            int depth = 1;
            while (value < p[6]) {
                value += reverse<binary>(value, shift, b);
                ++depth;
            }
            steps += depth;
            if (value != goal) continue;
            std::cout << "H " << width << ' ' << a.sum << ' ' << c.sum << ' ' << d.sum
                      << ' ' << depth << ' ' << mass << ' ' << a.least+c.least+d.least << '\n';
        }
        if (total != (b-1)*p[width-1]) throw std::logic_error("wrong digit mass");
        std::cout << "W " << width << ' ' << tested << ' ' << total << ' ' << steps << '\n';
    }
}
} // namespace

int main() {
    try {
        int b;
        while (std::cin >> b) {
            if (b < 2 || b > 256 || b % 2)
                throw std::invalid_argument("expected an even base from 2 through 256");
            if (std::has_single_bit(unsigned(b))) scan<true>(b);
            else scan<false>(b);
        }
        if (!std::cin.eof()) throw std::invalid_argument("invalid base");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
