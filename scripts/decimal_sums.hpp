#pragma once
// Walk through a time word, peeling one opposite pair at a time.
// For a finite center, emit exact hits including the central digit.
// In open mode stop at one more freely evolving pair, with no closing
// condition on that pair or any carry from what might lie beyond it.
#include "exterior_middle.hpp"
#include <cstring>
#include <string_view>
namespace middle {

using Row = array<unsigned short, 26>;
struct Dfa {
    vector<Row> follow;
    vector<Mask> sets;
    template <size_t stride> explicit Dfa(const Mask (&table)[26][stride]) {
        vector<int> id(1 << 19, -1);
        sets = {0, sums};
        id[0] = 0;
        id[sums] = 1;
        for (unsigned i = 0; i < sets.size(); ++i) {
            Row r{};
            for (int u = 0; u < 26; u++) {
                Mask m = Automaton::step(table[u], sets[i]);
                if (id[m] < 0) {
                    id[m] = sets.size();
                    sets.push_back(m);
                }
                require(id[m] < 65536, "carry set overflow");
                r[u] = id[m];
            }
            follow.push_back(r);
        }
    }
};
using Word = array<char, maxTime>;
struct Entry {
    Word s;
    unsigned char n = 0, width = 0;
};
struct Solver : Automaton {
    const bool openEnd;
    Dfa fwd{dest}, bwd{pre};
    vector<Entry> dead;

    // Optional prefix restriction on the initial sums. A null pointer
    // means every suffix is allowed. Only unrestricted failures may
    // populate the cache, which has no prefix component in its key.
    struct Branch {
        int next[19]{};
        bool accept = false;
    };
    vector<Branch> trie;
    void restrictTo(const vector<string> &prefixes) {
        trie.clear();
        trie.emplace_back();
        for (const auto &word : prefixes) {
            int id = 0;
            for (char c : word) {
                int q = c - 'a';
                require(q >= 0 && q < 19, "initial sum");
                if (!trie[id].next[q]) {
                    trie[id].next[q] = int(trie.size());
                    trie.emplace_back();
                }
                id = trie[id].next[q];
            }
            trie[id].accept = true;
        }
    }
    // Return false if the requested digit cannot extend this prefix.
    bool choose(const Branch *node, int q, const Branch *&dest) const {
        if (!node) {
            dest = nullptr;
            return true;
        }
        int j = node->next[q];
        if (!j)
            return false;
        dest = trie[j].accept ? nullptr : &trie[j];
        return true;
    }
    string prefix;
    uint64_t count = 0, visits = 0;
    explicit Solver(bool openEnd) : openEnd(openEnd), dead(1 << 19) {}
    virtual ~Solver() = default;
    virtual void emit(int center) = 0;

    void hit(int center) {
        emit(center);
        ++count;
    }
    void any(int width, const Branch *node) {
        if (openEnd && width == 2) {
            hit(-1);
            return;
        }
        if (width <= 1) {
            if (node)
                return;
            for (int z = width ? 0 : -1; z <= (width ? 9 : -1); ++z)
                hit(z);
        } else {
            for (int q = 0; q <= 18; q++) {
                const Branch *dest;
                if (!choose(node, q, dest))
                    continue;
                prefix.push_back('a' + q);
                any(width - 2, dest);
                prefix.pop_back();
            }
        }
    }
    void center(const Word &s, int n, int width) {
        for (int z = width ? 0 : -1; z <= (width ? 9 : -1); z++) {
            int64_t x = max(z, 0), m = width ? 10 : 1;
            bool ok = true;
            for (int i = 0; i < n; i++) {
                int u = s[i];
                int64_t y = x + offset[u] * m + (u & 1);
                for (int64_t k = m / 10; k; k /= 10) {
                    y += x % 10 * k;
                    x /= 10;
                }
                if (u >= 4)
                    m *= 10;
                if (y < 0 || y >= m) {
                    ok = false;
                    break;
                }
                x = y;
            }
            if (ok)
                hit(z);
        }
    }
    // With a gain and offset 0..8 every finite interior is valid.
    static int trim(const Word &s, int n) {
        while (n > 0 && 6 <= s[n - 1] && s[n - 1] <= 23)
            --n;
        return n;
    }
    struct Walker {
        Solver &self;
        const Word &s;
        int n, width;
        const Branch *node, *dest;
        States suffix;
        Word child;
        template <bool tiny> void step(int i, int q, Mask open) {
            int u = s[i];
            // Away from nine the last outside sum decides the final
            // overflow regardless of the digits still inside.
            if (!self.openEnd && i == n - 1 && q != 9) {
                if (!self.arc[u][q].empty())
                    self.solve(child, i, width - 2, dest);
                return;
            }
            for (auto [a, k] : self.arc[u][q]) {
                if (!(suffix[i + 1] >> a & 1))
                    continue;
                Mask next =
                    tiny ? Automaton::step(self.dest[int(k)], open) : self.fwd.follow[open][int(k)];
                if (!next)
                    continue;
                child[i] = k;
                if (i == n - 1)
                    self.solve(child, n, width - 2, dest);
                else
                    step<tiny>(i + 1, a, next);
            }
        }
        void run() {
            unsigned state = 1;
            suffix[n] = sums;
            for (int i = n; i-- > 0;) {
                state = self.bwd.follow[state][int(s[i])];
                if (!state)
                    return;
                suffix[i] = self.bwd.sets[state];
            }
            for (Mask left = suffix[0]; left; left &= left - 1) {
                int q = countr_zero(left);
                if (!self.choose(node, q, dest))
                    continue;
                self.prefix.push_back(char('a' + q));
                if (width >= 4)
                    step<false>(0, q, 1);
                else
                    step<true>(0, q, width == 2 ? 1u << 19 : all ^ sums);
                self.prefix.pop_back();
            }
        }
    };
    void solve(const Word &s, int n, int width, const Branch *node = nullptr) {
        if (openEnd && width == 2) {
            hit(-1);
            return;
        }
        if (!openEnd)
            n = trim(s, n);
        if (!n) {
            any(width, node);
            return;
        }
        if (width < 2) {
            if (!node)
                center(s, n, width);
            return;
        }
        // At a neutral growth step, strip pairs of sum nine. The
        // next non-nine pair forces an overflow (or its complement)
        // in the next sum. This argument needs a finite center.
        if (!openEnd)
            for (int j = 1; j < n; j++) {
                if ((s[j - 1] == 25 && s[j] < 2) || (s[j - 1] == 4 && (s[j] == 2 || s[j] == 3)))
                    return;
            }
        // Cache only proven failures. An eviction costs work but has
        // no effect on the returned profiles or the validity of a hit.
        size_t key = hash<string_view>{}(string_view(s.data(), n)) ^ size_t(width) * 9431;
        Entry &e = dead[key % dead.size()];
        if (e.n == n && e.width == width && !memcmp(s.data(), e.s.data(), n))
            return;
        ++visits;
        auto before = count;
        Walker w{*this, s, n, width, node, nullptr, {}, {}};
        w.run();
        if (!node && count == before) {
            e.n = n;
            e.width = width;
            memcpy(e.s.data(), s.data(), n);
        }
    }
};
} // namespace middle
