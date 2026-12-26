#pragma once
#include "return_cuts.hpp"
namespace lychrel::outer {
using namespace lychrel::returns;
using namespace std;
// Two-ended search for an exterior ending at any one of the specified
// carry vectors. Each inverse record represents a product of choices
// at the overflows. Lifting the path recovers actual exterior digits.
struct Match {
    Inward in;
    Outward out;
    Side left, right;
    vector<Key> path;
    vector<pair<I, I>> digits;
    string root;
    Match(string bits) : in(bits), out(bits) {}
    Key tail(const string &c) const {
        Key goal = 0;
        if (int(c.size()) != in.p || c.find_first_not_of("01") != string::npos)
            throw invalid_argument("size");
        for (int i = 0; i < in.p; i++) {
            int j = in.index[i], v = c[i] - '0';
            goal |= j < 0 ? in.plain(i, v, 1 - v) : in.slot(j, (in.b + 1) * v - 1, 1 << v);
        }
        return goal;
    }
    void lift(Id l, Id r, bool audit) {
        path.clear();
        digits.clear();
        for (Id i = l; i != none; i = left.parent[i])
            path.push_back(left.keys[i]);
        reverse(path.begin(), path.end());
        for (; right.parent[r] != none;) {
            r = right.parent[r];
            path.push_back(right.keys[r]);
        }
        Key prev = 0;
        for (Key next : path) {
            bool ok = false;
            for (auto e : in.edges(prev, digits.empty(), audit)) {
                if (!meet(e.to, next, in.choices))
                    continue;
                digits.emplace_back(e.high, e.low);
                prev = e.to;
                ok = true;
                break;
            }
            if (!ok)
                throw logic_error("path lift");
        }
        if (prev != path.back())
            throw logic_error("tail");
        root = "";
        for (int i = 0; i < in.p; i++) {
            int j = in.index[i], bit = j < 0 ? (prev >> in.shift[i]) & 1 : in.bits(prev, j) == 2;
            root += char('0' + bit);
        }
        if (tail(root) != prev)
            throw logic_error("wrong carry target");
    }
    char run(I b, const vector<string> &targets, Id limit, bool audit) {
        in.radix(b);
        out.radix(b);
        root.clear();
        digits.clear();
        left.clear(in.choices);
        right.clear(in.choices);
        for (auto &e : in.edges(0, true, audit))
            left.add(e.to, none);
        for (auto &c : targets) {
            Key t = tail(c);
            Id r = right.add(t, none), l = left.match(t, false);
            if (r != none && l != none) {
                lift(l, r, audit);
                return 'H';
            }
        }
        while (left.pending() && right.pending()) {
            bool forward =
                (audit ? left.pending() <= right.pending() : 2 * left.head <= right.head);
            Side &which = forward ? left : right;
            auto stop = which.keys.size();
            while (which.head < stop) {
                if (left.keys.size() + right.keys.size() > limit)
                    return '?';
                Id parent = which.head++;
                Key k = which.keys[parent];
                if (forward) {
                    for (auto &e : in.edges(k, false, audit)) {
                        Id x = left.add(e.to, parent);
                        if (x == none)
                            continue;
                        Id y = right.match(e.to, true);
                        if (y != none) {
                            lift(x, y, audit);
                            return 'H';
                        }
                    }
                } else {
                    for (auto v : out.edges(k, audit)) {
                        Id y = right.add(v, parent);
                        if (y == none)
                            continue;
                        Id x = left.match(v, false);
                        if (x != none) {
                            lift(x, y, audit);
                            return 'H';
                        }
                    }
                }
            }
        }
        return left.pending() ? 'O' : 'I';
    }
};
} // namespace lychrel::outer
