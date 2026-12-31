// Check the number and least representative of both kinds of ten-step word.
// The Lean proof handles unbounded input widths.
#include <array>
#include <cstdint>
#include <iostream>

namespace {
using Integer = std::uint64_t;
struct Inputs {
    unsigned first = 0, count = 0;
    void record(unsigned x) {
        if (!count)
            first = x;
        ++count;
    }
};

Integer reverse(Integer n) {
    Integer r = 0;
    for (; n; n /= 10)
        r = 10 * r + n % 10;
    return r;
}
}  // namespace

int main() {
    constexpr unsigned steps = 10;
    std::array<std::array<Inputs, 2>, 1u << steps> rows{};
    for (unsigned power = 10; power <= 10'000'000; power *= 10) {
        for (unsigned x = power / 10; x < power; ++x) {
            // At most 17 digits. The threshold fits too.
            Integer n = x, bound = power, r = reverse(n);
            unsigned w = 0;
            bool visit = false;
            for (unsigned i = 0; i < steps; ++i) {
                n += r;
                w *= 2;
                if (n >= bound) {
                    ++w;
                    bound *= 10;
                }
                if (i + 1 < steps)
                    r = reverse(n);
                if (i == 0)
                    visit = n == r;
            }
            rows[w][visit].record(x);
        }
    }
    for (unsigned w = 0; w < rows.size(); ++w) {
        const auto& [miss, hit] = rows[w];
        if (miss.count || hit.count)
            std::cout << w << ' ' << miss.first << ' ' << hit.first
                      << ' ' << miss.count << ' ' << hit.count << '\n';
    }
}
