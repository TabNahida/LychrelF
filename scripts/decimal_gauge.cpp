// Exhaust the first seven widths using ordinary integer arithmetic.
// The proof that *no longer input* contributes another word is in GaugeGrowth.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
using Integer = std::uint64_t;
constexpr unsigned steps = 9;
struct Row {
    unsigned sum = 0;
    unsigned first = 0;
    std::array<unsigned, 7> counts{};
};

Integer reverse(Integer n) {
    Integer r = 0;
    while (n) {
        r = 10 * r + n % 10;
        n /= 10;
    }
    return r;
}

unsigned growth(Integer n, Integer bound) {
    // At most 7 + 9 digits, including the last output.
    unsigned w = 0;
    for (unsigned i = 0; i < steps; ++i) {
        n += reverse(n);
        w *= 2;
        if (n >= bound) {
            ++w;
            bound *= 10;
        }
    }
    return w;
}
}  // namespace

int main() {
    std::array<Row, 1u << steps> rows{};
    unsigned place = 1;
    for (unsigned k = 0; k < 7; ++k, place *= 10) {
        for (unsigned n = place; n < 10 * place; ++n) {
            auto& row = rows[growth(n, 10 * place)];
            const unsigned sum = n / place + n % 10;
            if (!row.first) {
                row.first = n;
                row.sum = sum;
            } else if (row.sum != sum) {
                throw std::logic_error("a growth word has two initial sums");
            }
            ++row.counts[k];
        }
    }
    for (unsigned w = 0; w < rows.size(); ++w) {
        const auto& row = rows[w];
        if (!row.first)
            continue;
        std::cout << w << ' ' << row.sum << ' ' << row.first;
        for (unsigned c : row.counts)
            std::cout << ' ' << c;
        std::cout << '\n';
    }
}
