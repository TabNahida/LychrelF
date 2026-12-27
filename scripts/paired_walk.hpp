#pragma once

// A pair of groups with the same four gates L,O,H,O. Interchanging
// the groups preserves acceptance. Record the order change at each
// chosen branch when lifting a path to actual cuts.
#include "paired_join.hpp"
#include "paired_meet.hpp"
#include <cstdint>

namespace lychrel::alternating {
using namespace joins;
using Alt = uint16_t;

template <class Key, int Bits> struct Navigator {
    static_assert(2 * Bits <= int(sizeof(Key) * 8) && Bits < 64);
    static constexpr U mask = (U(1) << Bits) - 1;
    static Key pack(U a, U b) {
        if (a > b)
            swap(a, b);
        if (b >> Bits)
            throw length_error("center width");
        return a + (Key(b) << Bits);
    }
    int base;
    string c;
    Center center;
    Group &g;
    Navigator(int b, string carry)
        : base(b), c(carry), center(b, "01010101", c, 0), g(center.cols[0]) {
        if (g.nodes[0].x != center.cols[1].nodes[0].x)
            throw logic_error("initial groups");
    }
    Key root() { return pack(g.nodes[0].x, center.cols[1].nodes[0].x); }
    template <class F> bool children(Key x, F callback) {
        auto k = g.inspect(U(x) & mask), y = g.inspect(U(x >> Bits));
        if (k.final == y.demand && y.final == k.demand)
            return true;
        U values[128];
        int n = 0;
        auto emit = [&](U u) {
            if (n == 128)
                throw logic_error("too many options");
            values[n++] = u;
        };
        g.undo(emit, k, 3, y.demand, 0);
        if (n) {
            int index = 0;
            auto join = [&](U v) {
                for (int j = 0; j < n; j++)
                    callback(values[j], v, ++index);
            };
            g.undo(join, y, 3, k.demand, 0);
        }
        return false;
    }
    void lift(Key target, const vector<Alt> &steps, bool flip = false) {
        outer::Match outside("01");
        string carries = c;
        if (flip) {
            for (char &k : carries)
                k = k == '0' ? '1' : '0';
        }
        if (outside.run(base, {carries.substr(0, 2)}, 4000000, false) != 'H')
            throw runtime_error("no exterior");
        cout << base << " 01010101 " << carries << " " << outside.digits.size() << " 0 " << steps.size()
             << "\nO";
        for (auto [a, d] : outside.digits)
            cout << " " << a << " " << d;
        cout << "\nP";
        bool sw = false;
        auto emit = [&](Key x) {
            Cut cuts[8]{};
            for (int j = 0; j < 2; j++) {
                U s = U(x >> (Bits * (int(sw) ^ j))) & mask;
                for (int i = 0; i < 4; i++)
                    cuts[(center.shift + 4 * j + i) % 8] = g.at(s, i);
            }
            // Reflect the entire center to serve the complementary exterior.
            // Phase indices here refer to 01010101, before the group rotation.
            for (int i = 0; i < 8; ++i) {
                auto v = cuts[i];
                if (flip) {
                    v.a = (i % 4 == 1 ? base : 1) - 2 - v.a;
                    v.d = 2 - (i % 4 == 3 ? base : 1) - v.d;
                }
                cout << " " << v.a << " " << v.d;
            }
        };
        Key x = root();
        emit(x);
        for (auto rank : steps) {
            bool found = false;
            Key next = 0;
            children(x, [&](U l, U r, int j) {
                if (rank == j) {
                    next = pack(l, r);
                    sw ^= l > r;
                    found = true;
                }
            });
            if (!found)
                throw logic_error("bad rank");
            x = next;
            emit(x);
        }
        if (x != target)
            throw logic_error("target mismatch");
        cout << endl;
    }
};
} // namespace lychrel::alternating
