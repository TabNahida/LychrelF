// Count all third predecessors of 7436 0^gap 7436, with no assumed
// pattern for the input or its carries. The first addition depends only on
// the input pair sums. For the remaining two, reverse integers directly.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string_view>

namespace {
using U = std::uint64_t;
using Key = std::array<int, 4>;

U reverse(U x) {
    U y = 0;
    for (; x; x /= 10)
        y = 10 * y + x % 10;
    return y;
}

constexpr auto pow10 = [] {
    std::array<U, 18> a{1};
    for (std::size_t i = 1; i < a.size(); ++i)
        a[i] = 10 * a[i - 1];
    return a;
}();

struct Census {
    const int width, kept;
    const U target;
    U cases = 0, starts = 0;
    Key first{};
    std::map<Key, U> rows;

    Census(int n, int d) : width(n), kept(n == d + 8 ? 4 : 3), target(7436 * (pow10[d + 4] + 1)) {}

    void search(int j, U sum, U weight) {
        if (j == width / 2) {
            const int choices = width % 2 ? 10 : 1;
            cases += choices;
            starts += choices * weight;
            for (int c = 0; c < choices; ++c) {
                U y = sum + 2 * c * pow10[j];
                U ry = reverse(y);
                U z = y + ry;
                U rz = reverse(z);
                if (z + rz != target)
                    continue;
                if (first[0] % 2 == 0 || y == ry || z == rz)
                    throw std::logic_error("unexpected early symmetry");
                rows[first] += weight;
            }
            return;
        }
        const U places = pow10[j] + pow10[width - 1 - j];
        for (int q = (j == 0); q <= 18; ++q) {
            // Exclude a zero leading digit only at the outermost pair.
            U splits = std::min(q + 1, 19 - q) - (j == 0 && q <= 9);
            if (j < kept)
                first.at(j) = q;
            search(j + 1, sum + q * places, weight * splits);
        }
    }

    void run() {
        search(0, 0, 1);
        if (starts != 9 * pow10[width - 1])
            throw std::logic_error("wrong total weight");
        std::cout << "width " << width << ' ' << cases << ' ' << starts << '\n';
        for (const auto &[row, count] : rows) {
            std::cout << "row " << width << ' ' << count;
            for (int i = 0; i < kept; ++i)
                std::cout << ' ' << row.at(i);
            std::cout << '\n';
        }
    }
};
} // namespace

int main(int argc, char **argv) {
    if (argc != 2 || std::string_view(argv[1]).size() != 1 || argv[1][0] < '0' ||
        argv[1][0] > '6') {
        std::cerr << "usage: decimal_pell GAP  (0 to 6)\n";
        return 2;
    }
    // Each addition increases width by zero or one. The largest value
    // of width 14 is still below 10^17 after three additions.
    int gap = argv[1][0] - '0';
    for (int w = gap + 5; w <= gap + 8; ++w)
        Census(w, gap).run();
}
