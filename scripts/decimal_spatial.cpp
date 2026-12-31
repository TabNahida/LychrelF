// Compute the least spatial period on each term of the decimal orbit of 196.
// A prefix-function pass gives the longest proper border, including overlap.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    using Digit = std::uint8_t;
    std::vector<Digit> low{6, 9, 1}, sums;
    std::vector<int> prefix;
    constexpr int steps = 10000;
    for (int t = 0; t <= steps; ++t) {
        const int w = static_cast<int>(low.size());
        sums.resize(w);
        for (int i = 0; i < w; ++i)
            sums[i] = low[i] + low[w-1-i];
        prefix.resize(w);
        prefix[0] = 0;
        for (int i = 1; i < w; ++i) {
            int j = prefix[i-1];
            while (j && sums[i] != sums[j])
                j = prefix[j-1];
            prefix[i] = j + (sums[i] == sums[j]);
        }
        std::cout << t << ' ' << w << ' ' << w-prefix.back() << '\n';
        int carry = 0;
        for (int i = 0; i < w; ++i) {
            const int z = sums[i] + carry;
            low[i] = z % 10;
            carry = z / 10;
        }
        if (carry)
            low.push_back(carry);
    }
}
