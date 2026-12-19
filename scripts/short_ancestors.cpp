// Invert reverse-and-add on classes of equal reflected sums.
// Input records: first_base last_base mode. Both bounds are inclusive.
// Modes 0 and 1 emit short or all classes. Mode 2 adds the first positive
// palindrome on the incoming path. Mode 3 summarizes these times by width.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

namespace {
using I = std::int64_t;
using U = std::uint64_t;
using Sums = std::array<I, 3>;

struct Search {
    I base;
    int mode;
    std::array<U, 7> counts{};
    std::array<std::array<U, 64>, 7> histogram{};
    std::array<int, 7> maximum{};

    void check_time(int w, const Sums& row, int first) {
        const auto [x, y, z] = row;
        const I d = base/2;
        if (first > int(std::bit_width(U(base-1)))+3 || (base%2 == 0 && first))
            throw std::logic_error("incoming path bound");
        if (w == 6) {
            const bool safe = y+1 == base || y == 3*d+1 ||
                              (2*x == d && y == 3*x && z == 5*x);
            if (first != (safe ? 0 : std::max({x, y, z}) < base ? 1 : 2))
                throw std::logic_error("six-digit test");
        } else if ((w == 3 && first != int(x == 2*d || base == 3)) ||
                   (w == 4 && first != int(x == d))) {
            throw std::logic_error("short test");
        }
        ++histogram[w][first];
    }

    // A middle position in a word of odd length stores twice its digit.
    // The initial six-digit class is the unique predecessor class of A.
    void visit(int width, const Sums& parent, int depth, int first = 0) {
        if (counts[width] == std::numeric_limits<U>::max())
            throw std::overflow_error("class count overflow");
        ++counts[width];
        if (mode >= 2) check_time(width, parent, first);
        if ((mode == 0 && width < 5) || mode == 1 || mode == 2 || first > maximum[width]) {
            std::cout << "H " << base << ' ' << width << ' ' << depth << ' '
                      << parent[0] << ' ' << parent[1] << ' ' << parent[2];
            if (mode >= 2) std::cout << ' ' << first;
            std::cout << '\n';
        }
        maximum[width] = std::max(maximum[width], first);
        for (int w = width; w > 0 && w >= width-1; --w) {
            const bool grows = w < width;
            // Bit i is the carry into column i from the low end. Outer
            // bits are fixed. Determine the candidate sums inwards.
            for (int free=0; free < (1 << (w-1)); ++free) {
                const int mask = (free << 1) | (int(grows) << w);
                auto offset = [this,mask](int i) -> I {
                    return ((mask >> i) & 1) - base*((mask >> (i+1)) & 1);
                };
                Sums sums{};
                int i = 0;
                for (; 2*i < w; ++i) {
                    const I low = offset(i), high = offset(w-1-i);
                    I q = parent[i] - low;
                    if (grows) {
                        q -= i == 0 ? 1 : sums[i-1]+offset(w-i);
                    } else {
                        q -= high;
                        if (q%2 != 0) break;
                        q /= 2;
                    }
                    if (q < (i == 0) || q > 2*base-2 || (2*i+1 == w && q%2 != 0))
                        break;
                    if (q+low < 0 || q+low >= base || q+high < 0 || q+high >= base)
                        break;
                    sums[i] = q;
                }
                if (2*i < w) continue;
                // With even input width and growth, the last target sum
                // is at an unpaired position not used in the recurrence.
                if (grows && w%2 == 0 && 2*(sums[i-1]+offset(i)) != parent[i])
                    continue;
                int hit = 0;
                if (mode >= 2) {
                    // T sends every splitting of this row to the same actual
                    // word. Check its digits before inheriting the later time.
                    auto digit = [&](int j) -> I {
                        return j == w ? 1 : sums[std::min(j, w-1-j)]+offset(j);
                    };
                    bool palindrome = true;
                    for (int j=0; j<width/2; ++j)
                        if (digit(j) != digit(width-1-j)) palindrome = false;
                    hit = palindrome ? 1 : first ? first+1 : 0;
                }
                visit(w, sums, depth+1, hit);
            }
        }
    }
};

void run(I first, I last, int mode) {
    // Every expression is bounded in absolute value by 6*base.
    if (first < 2 || last < first || last > (I(1) << 60) || mode < 0 || mode > 3)
        throw std::invalid_argument("expected 2 <= first <= last <= 2^60 and mode in {0,1,2,3}");
    Search search{first, mode};
    std::cout << "B " << first << ' ' << last << ' ' << mode << '\n';
    for (; search.base <= last; ++search.base) {
        const I b = search.base;
        search.visit(6, {b, b-1, b-2}, 1);
    }
    if (mode == 3)
        for (int w=1; w<=6; ++w)
            for (int i=0; i<=search.maximum[w]; ++i)
                if (U count = search.histogram[w][i])
                    std::cout << "T " << w << ' ' << i << ' ' << count << '\n';
    std::cout << "E";
    for (int w=1; w<=6; ++w) std::cout << ' ' << search.counts[w];
    std::cout << '\n';
}
} // namespace

int main() {
    try {
        I first, last;
        int mode;
        while (std::cin >> std::ws && !std::cin.eof()) {
            if (!(std::cin >> first >> last >> mode)) throw std::invalid_argument("invalid job");
            run(first, last, mode);
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
