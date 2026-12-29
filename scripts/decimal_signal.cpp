// Exhaust the 16 signed digits surviving the growth flip rule and the mod-2 test.
// Unlike the Python check, this visits every leaf and uses suffix products.
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

namespace {
using Wide = __int128_t;
constexpr std::string_view growth = "10101001010100101000100010101001001110000111000110000";
constexpr std::array<std::int64_t, 2> factors = {222871639, 572306041687};
constexpr int size = 53;
struct Search {
    std::array<Wide, 32> weights{};
    std::vector<int> active;
    std::string pattern = std::string(32, '0');
    std::uint64_t leaves = 0;

    bool prepare() {
        // Each group ends with one ordinary step. At a gain the next
        // difference has the opposite sign, including within runs of gains.
        std::array<Wide, size> suffix{};
        Wide h = 1;
        for (int i = size - 1; i >= 0; --i) {
            suffix[i] = h;
            h *= growth[i] == '1' ? 11 : 2;
        }
        int group = 0, sign = 1;
        Wide d = 1;
        for (int i = 0; i < size; ++i) {
            if (growth[i] == '1')
                d *= 10;
            weights.at(group) += sign * d * suffix[i];
            if (growth[i] == '0') {
                if (growth[(i + 1) % size] == '0')
                    active.push_back(group);
                ++group;
                sign = 1;
            } else
                sign = -sign;
        }
        return group == 32 && active.size() == 16;
    }

    void visit(std::size_t pos, Wide sum) {
        if (pos == active.size()) {
            ++leaves;
            for (auto p : factors)
                if (sum % p == 0)
                    std::cout << p << ' ' << pattern << '\n';
            return;
        }
        const int j = active[pos];
        for (int delta = -1; delta <= 1; ++delta) {
            pattern[j] = "-0+"[1 + delta];
            visit(pos + 1, sum + delta * weights[j]);
        }
    }
};
} // namespace

int main() {
    Search search;
    if (!search.prepare())
        return 1;
    search.visit(0, 0);
    std::cout << "leaves " << search.leaves << '\n';
}
