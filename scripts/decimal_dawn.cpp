// Rebuild the two short certificates of the decimal growing-palindrome theorem.
// Neither table is trusted. DawnGate, DawnRank and DawnFollow verify the steps.
#include "decimal_layers.hpp"

#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <vector>

namespace {
using namespace std;
using namespace decimal_layers;
using U = uint64_t;
constexpr int depth = 8;
constexpr int age = 28;

// A key is 19^length plus a string of sums in base 19 (outside first,
// least significant). No key at one depth is a key at a different depth.
struct Bounds {
    struct State {
        vector<U> parents;
        // Negative means exact height -tag-1. Non-negative means at least tag.
        int tag = 0;
    };
    array<U, depth + 1> powers{1};
    vector<Move> inverse[2][26][19];
    unordered_map<U, State> graph;
    map<pair<int, U>, int> proof;

    Bounds() {
        for (int i = 0; i < depth; i++)
            powers[i + 1] = 19 * powers[i];
        for (int k = 0; k < 26; k++)
            for (auto m : rule.moves[k]) {
                inverse[0][k][m.after].push_back(m);
                if (m.before && m.after > m.before % 10)
                    inverse[1][k][m.after].push_back(m);
            }
    }

    void invert(vector<U> &dest, int d, int col, U x, U y, Id gate) const {
        if (col == d) {
            dest.push_back(y);
            return;
        }
        for (auto [q, r, next] : inverse[col == 0][gate][x % 19])
            invert(dest, d, col + 1, x / 19, y + powers[col] * q, next);
    }

    // The maximum incoming path length, truncated at limit. Recursive
    // calls use a strictly smaller horizon. Revisiting an in-progress state
    // therefore closes a cycle and supplies every requested shorter path.
    int height(U x, int d, int limit) {
        if (!limit)
            return 0;
        auto [it, fresh] = graph.try_emplace(powers[d] + x);
        auto &s = it->second;
        if (fresh)
            for (int factor : {1, 10})
                invert(s.parents, d, 0, x, 0, encode(factor, 0, 0));
        if (s.tag < 0)
            return min(limit, -s.tag - 1);
        if (s.tag >= limit)
            return limit;
        s.tag = limit;
        int n = 0;
        for (U y : s.parents) {
            n = max(n, 1 + height(y, d, limit - 1));
            if (n >= limit)
                return limit;
        }
        s.tag = -1 - n;
        return n;
    }

    // Use the shortest prefix already sufficient to prove each subgoal.
    void retain(U x, int d, int limit) {
        int k = 1;
        while (k <= d && height(x % powers[k], k, limit) >= limit)
            ++k;
        check(k <= d, "the predecessor test did not exclude this profile");
        x %= powers[k];
        int h = height(x, k, limit);
        U packed = 0;
        for (int j = 0; j < k; j++)
            packed |= ((x / powers[j]) % 19) << (5 * j);
        if (!proof.try_emplace(pair{k, packed}, h + 1).second)
            return;
        for (U y : graph.at(powers[k] + x).parents)
            retain(y, k, h);
    }

    void build() {
        // 1 denotes eleven, 0 denotes zero. Ignore the four permitted
        // eight-column extensions of 110000 (first bit stored at the bottom).
        for (int bits = 1; bits < 256; bits += 2) {
            if (bits % 64 == 3)
                continue;
            U x = 0;
            for (int j = 0; j < depth; j++)
                x += powers[j] * 11 * ((bits >> j) & 1);
            int h = height(x, depth, age);
            cout << "height " << bits << ' ' << h << '\n';
            retain(x, depth, age);
        }
        for (auto [address, h] : proof)
            cout << "rank " << address.first << ' ' << address.second << ' ' << h << '\n';
    }
};

struct Plans {
    // We have already taken the growing step and the two doublings.
    // Of the next 32 steps only the first 22 must exclude a palindrome.
    static constexpr string_view word = "01010101010101001001010101010010";
    using Sums = vector<int>;
    using Position = pair<int, Sums>;
    map<Position, bool> holds;
    map<Position, int> names;

    static Sums successor(const Sums &s, int bit, int time) {
        int n = s.size(), gain = bit;
        Sums hi(n), out(n);
        for (int i = n; i-- > 0;) {
            int total = s[i] + gain;
            hi[i] = total % 10;
            gain = total / 10;
        }
        if (gain != word.at(time) - '0')
            return {};
        bool different = false;
        int c = 0;
        for (int i = 0; i < n; i++) {
            int total = s[i] + c;
            c = total / 10;
            int a = gain ? (i ? hi[i - 1] : 1) : hi[i];
            different |= a != total % 10;
            out[i] = a + total % 10;
        }
        if (!different && time < 22)
            return {};
        return out;
    }
    bool prove(const Sums &q, int t) {
        if (t == int(word.size()))
            return true;
        auto [it, fresh] = holds.try_emplace({t, q}, false);
        if (!fresh)
            return it->second;
        for (int carry : {0, 1}) {
            auto s = successor(q, carry, t);
            if (s.empty() || !prove(s, t + 1))
                return false;
        }
        it->second = true;
        return true;
    }
    int number(Sums q, int t) {
        if (t == int(word.size()))
            return -1;
        for (size_t d = 1; d < q.size(); d++) {
            if (prove(Sums(q.begin(), q.begin() + d), t)) {
                q.resize(d);
                break;
            }
        }
        check(prove(q, t), "forward proof failed");
        if (auto it = names.find({t, q}); it != names.end())
            return it->second;
        int a = number(successor(q, 0, t), t + 1);
        int b = number(successor(q, 1, t), t + 1);
        int i = names.size();
        names[{t, q}] = i;
        cout << "plan " << i << ' ' << a << ' ' << b << ' ' << t;
        for (int x : q)
            cout << ' ' << x;
        cout << '\n';
        return i;
    }
    void build() {
        for (int last : {0, 8}) {
            int root = number({8, 16, 8, 0, 0, 0, last}, 0);
            cout << "root " << last << ' ' << root << '\n';
        }
    }
};
} // namespace

int main() {
    Bounds{}.build();
    Plans{}.build();
}
