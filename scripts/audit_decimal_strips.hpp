#pragma once

// Audit the temporal columns by guessing the initial sum, retaining high
// digits rather than low digits. All output bits are given by the cuts.
#include <algorithm>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace check_strips {
using Key = __uint128_t;
inline int limit(int g) {
    int largest = g;
    for (int i = 1; i < g; i++)
        for (int j = 1; i + j <= g; j++) {
            int k = i;
            while (k % j)
                k += i;
            largest = std::max(largest, k);
        }
    return largest;
}

inline void accept(const std::string &word, int g, const std::vector<Key> &path,
                   std::set<std::string> &found) {
    const int p = word.size(), r = path.size();
    bool fixed = true;
    for (Key v : path)
        if (v != path[0])
            fixed = false;
    if (fixed) {
        Key u = path[0];
        std::string carries;
        for (char mode : word) {
            int len = mode == '0' ? 2 : 5;
            int a = (u >> 1) & ((1 << (len - 1)) - 1);
            int c = u & 1;
            if (a != (mode == '0' ? 1 - c : 10 * c))
                throw std::logic_error("unexpected constant radial cut");
            carries.push_back(char('0' + c));
            u >>= len;
        }
        found.insert(word + " " + carries);
        return;
    }
    std::vector<std::vector<int>> high(p);
    for (int k = 0; k < r; k++) {
        int count = 0;
        for (int seed = 0; seed <= 18; seed++) {
            int q = seed;
            Key prev = path[k], next = path[(k + 1) % r];
            std::vector<int> digits;
            for (char flag : word) {
                int x = q + int(prev & 1) - 10 * int(next & 1);
                int width = flag == '0' ? 2 : 5;
                int y;
                if (flag == '0')
                    y = q + int(next >> 1 & 1) - 10 * int(prev >> 1 & 1);
                else {
                    int A = int(next >> 1 & 15) - 1;
                    if (q != A && q != A + 10)
                        break;
                    y = int(prev >> 1 & 15) - 1 + (q != A);
                }
                if (x < 0 || x > 9 || y < 0 || y > 9)
                    break;
                digits.push_back(y);
                q = x + y;
                next >>= width;
                prev >>= width;
            }
            if (q == seed && int(digits.size()) == p) {
                ++count;
                for (int j = 0; j < p; j++)
                    high[j].push_back(digits[j]);
            }
        }
        if (count != 1)
            throw std::logic_error("ambiguous radial edge");
    }
    for (auto &row : high) {
        auto original = row;
        for (int n = 1; n <= g; n++) {
            std::rotate(row.begin(), row.begin() + 1, row.end());
            if (row == original)
                throw std::logic_error("short high word in " + word);
        }
    }
}
} // namespace check_strips
