// Find a price F with hit + 2*gain - 1 <= F(input) - F(output).
// Discovery only. The Python reader uses ordinary decimal arithmetic and
// the Lean proof uses neither the search nor the packed image routine.
#include "decimal_image.hpp"
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using namespace std;
using U = uint32_t;
using W = decimal::Word;
constexpr U dead = ~U(0);
constexpr U limit = 24000000;
constexpr int price[] = {0, 0, 0, 0, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 3};

// Each internal vertex dominates all its children. A leaf dominates
// the bound at each image prefix plus the weight of that transition.
struct State {
    W x;
    U k, child, who, bound;
    State(W q = 0, U d = 0, U b = 0) : x(q), k(d), child(0), who(0), bound(b) {}
};
struct Task {
    U i, back = 0, route = dead, strict = 0, stamp = 0;
};
struct Arrow {
    U v, next;
};

struct Search {
    bool shifted = true;
    int cap = 7;
    vector<State> tree;
    vector<Task> req;
    vector<Arrow> rev;
    vector<U> work, bad, more;

    // The shifted search subtracts the 18-entry potential from F.
    // The unshifted pass starts with a feasible solution and reduces
    // its range, forcing every initial price down to at most five.
    void split(U v) {
        State s = tree[v];
        assert(!s.child);
        U k = s.k;
        if (k >= decimal::depth_limit || tree.size() + 19 > limit)
            throw runtime_error("limit");

        tree[v].child = tree.size();
        for (int d = !k; d < 19; d++) {
            if (shifted ? s.bound >= U(cap) : s.bound > U(cap))
                bad.push_back(tree.size());
            tree.emplace_back(s.x + (W(d) << (5 * k)), k + 1, s.bound);
        }
    }
    U find(W x, U k) {
        U v = 0;
        while (k-- && tree[v].child) {
            v = tree[v].child + int(x & 31) - !v;
            x >>= 5;
        }
        return v;
    }
    U item(U i) {
        State &s = tree[i];
        if (s.who)
            return s.who;
        req.push_back({i});
        return s.who = req.size() - 1;
    }
    int weight(W q, decimal::Image z) const {
        int a = q & 31, b = z.sums & 31;
        // No carry out gives b=2*a or 2*a+1. With a carry the
        // leading digit becomes 1, a>=9 and the units digit is a mod 10.
        int g = a > 1 && b == a % 10 + 1;
        return int(z.match) + 2 * g - 1 + (shifted ? price[b] - price[a] : 0);
    }
    template <class F> void transitions(U v, F f) {
        auto [q, k, c, u, t] = tree[v];
        if (c) {
            for (U i = c; i < c + 19; i++)
                f(i, 0);
        } else {
            for (int d = 0; d < 2; d++) {
                auto z = decimal::image(q, k, d);
                f(find(z.sums, k), weight(q, z));
            }
        }
    }
    // Collect only tight dependencies reachable from violated constraints
    // or from leaves still above the requested ceiling. Edges are reversed
    // for propagation from the leaves which cannot be decreased.
    void start() {
        req.clear();
        rev.clear();
        work.clear();
        req.push_back({0});
        rev.push_back({0, 0});
        if (shifted) {
            U put = 0;
            for (U i : bad)
                if (!tree[i].child) {
                    transitions(i, [&](U v, int w) {
                        if (int(tree[v].bound) + w > int(tree[i].bound)) {
                            auto t = item(i), s = item(v);
                            if (!req[t].strict) {
                                work.push_back(t);
                                bad[put++] = i;
                            }
                            req[t].strict = s;
                            req[t].route = s;
                        }
                    });
                }
            bad.resize(put);
        } else
            for (U i : bad)
                item(i);
        for (U j = 1; j < req.size(); j++) {
            U i = req[j].i, t = tree[i].bound;
            if (t == 0) {
                req[j].route = 0;
                work.push_back(j);
            } else if (!req[j].strict)
                transitions(i, [&](U v, int w) {
                    int v0 = int(tree[v].bound) + w;
                    if (int(t) < v0)
                        throw runtime_error("missed");
                    if (int(t) == v0) {
                        U k = item(v);
                        rev.push_back({j, req[k].back});
                        req[k].back = rev.size() - 1;
                    }
                });
        }
    }
    U drops = 0;
    // Every other reachable bound can drop by one at the same time.
    void solve() {
        for (U e = 0; e < work.size(); e++) {
            auto u = work[e];
            for (U f = req[u].back; f; f = rev[f].next) {
                auto v = rev[f].v;
                if (req[v].route == dead) {
                    req[v].route = u;
                    work.push_back(v);
                }
            }
        }
        drops = 0;
        for (auto &r : req)
            if (r.i) {
                auto &s = tree[r.i];
                s.who = 0;
                if (r.route == dead) {
                    s.bound--;
                    drops++;
                }
            }
    }
    // In the second pass, leave the terminal zero-price state intact.
    void select(U v, U end) {
        U k = v, d = 99;
        do {
            auto &a = tree[req[k].i];
            if (!a.child && (shifted || req[k].route))
                d = min(d, a.k);
            k = req[k].route;
        } while (k != end);
        k = v;
        do {
            U i = req[k].i;
            if (!tree[i].child && tree[i].k == d && (shifted || req[k].route))
                more.push_back(i);
            k = req[k].route;
        } while (k != end);
    }
    // Iterative Tarjan traversal. Split shallowest leaves of every
    // component containing a strictly violated internal edge.
    vector<U> label, low, active, calls;
    void scc() {
        for (U j = 1; j < req.size(); j++)
            if (req[j].strict) {
                auto k = req[j].strict;
                rev.push_back({j, req[k].back});
                req[k].back = rev.size() - 1;
            }
        label.assign(req.size(), 0);
        low.resize(req.size());
        active.clear();
        calls.clear();
        U timer = 1;
        auto enter = [&](U j) {
            label[j] = low[j] = timer++;
            calls.push_back(j);
            active.push_back(j);
        };
        for (U root = 1; root < req.size(); root++)
            if (req[root].strict && !label[root]) {
                enter(root);
                while (!calls.empty()) {
                    auto v = calls.back();
                    auto &a = req[v];
                    if (a.back) {
                        auto [w, k] = rev[a.back];
                        a.back = k;
                        if (!label[w])
                            enter(w);
                        else
                            low[v] = min(low[v], label[w]);
                    } else {
                        if (low[v] == label[v]) {
                            bool positive = false;
                            U d = 99, j = active.size();
                            do {
                                U w = active[--j];
                                auto &s = tree[req[w].i];
                                if (!s.child)
                                    d = min(d, s.k);
                                if (req[w].strict && label[req[w].strict] != dead &&
                                    label[req[w].strict] >= label[v])
                                    positive = true;
                            } while (active[j] != v);
                            while (active.size() > j) {
                                U w = active.back();
                                active.pop_back();
                                auto &s = tree[req[w].i];
                                if (positive && !s.child && s.k == d)
                                    more.push_back(req[w].i);
                                label[w] = dead;
                            }
                        }
                        calls.pop_back();
                        if (!calls.empty()) {
                            U b = calls.back();
                            low[b] = min(low[b], low[v]);
                        }
                    }
                }
            }
    }
    // Trace the selected witness paths as well as the components. Each
    // unresolved route either reaches zero or enters a cycle.
    bool cycles() {
        more.clear();
        if (bad.empty())
            return true;
        for (U v = 1; v < req.size(); v++)
            if (req[v].strict && !req[v].stamp) {
                U j = v, a = v;
                while (j && j != dead && !req[j].stamp) {
                    req[j].stamp = v;
                    if (req[j].strict)
                        a = j;
                    j = req[j].route;
                }
                if (!j)
                    select(a, 0);
                else if (j != dead && req[j].stamp == v)
                    select(j, j);
            }
        scc();
        if (more.empty() && !drops)
            throw runtime_error("stuck");
        sort(more.begin(), more.end());
        more.erase(unique(more.begin(), more.end()), more.end());
        return false;
    }
    bool paths() {
        more.clear();
        U put = 0;
        for (U j = 1; j <= bad.size(); j++) {
            U i = req[j].i;
            if (tree[i].bound <= U(cap))
                continue;
            bad[put++] = i;
            if (req[j].route == dead)
                continue;
            select(j, 0);
        }
        bad.resize(put);
        if (!put)
            return true;
        if (more.empty() && !drops)
            throw runtime_error("stuck");
        sort(more.begin(), more.end());
        more.erase(unique(more.begin(), more.end()), more.end());
        return false;
    }
    U reset(U i) {
        auto &t = tree[i];
        if (!t.child) {
            if (shifted)
                t.bound += price[t.x & 31];
            if (t.bound > 5)
                bad.push_back(i);
            return t.bound;
        }
        U u = 0;
        for (U j = 0; j < 19 - !i; j++)
            u = max(u, reset(t.child + j));
        if (!shifted && i && u > t.bound)
            throw runtime_error("bad branch bound");
        return t.bound = u;
    }
    void refine() {
        for (U round = 0; round < 100000; round++) {
            start();
            solve();
            if (shifted ? cycles() : paths())
                return;
            for (U i : more)
                split(i);
            bad.erase(remove_if(bad.begin(), bad.end(), [&](U i) { return tree[i].child; }),
                      bad.end());
        }
        throw runtime_error("no convergence");
    }
    void check() {
        for (U i = 1; i < tree.size(); i++) {
            if (tree[i].bound > U(cap))
                throw runtime_error("credit ceiling");
            transitions(i, [&](U j, int w) {
                if (int(tree[j].bound) + w > int(tree[i].bound))
                    throw runtime_error("invalid price");
            });
        }
    }

    // The least nonnegative prices on this graph are obtained by
    // propagating lower bounds from zero in reverse edge order. Each
    // packed edge stores its source and the two-bit weight plus one.
    void cheapest() {
        U n = tree.size();
        vector<U> cut(n + 1), queue;
        for (U i = 1; i < n; i++)
            transitions(i, [&](U j, int) { cut[j + 1]++; });
        for (U i = 1; i <= n; i++)
            cut[i] += cut[i - 1];
        vector<U> revs(cut[n]);
        vector<unsigned char> val(n, 0);
        for (U i = 1; i < n; i++) {
            transitions(i, [&](U j, int w) {
                assert(w >= -1 && w <= 2);
                revs[cut[j]++] = i + (U(w + 1) << 30);
                if (w > int(val[i]))
                    val[i] = w;
            });
            if (val[i])
                queue.push_back(i);
        }
        for (U j = 0; j < queue.size(); j++) {
            U v = queue[j];
            for (U u = cut[v - 1]; u < cut[v]; u++) {
                U i = revs[u] & ((1u << 30) - 1);
                int c = int(revs[u] >> 30) - 1 + int(val[v]);
                if (c > int(val[i])) {
                    if (c > int(tree[i].bound))
                        throw runtime_error("invalid trial");
                    val[i] = c;
                    queue.push_back(i);
                }
            }
        }
        for (U i = 1; i < n; i++)
            tree[i].bound = val[i];
    }
    // A requested upper bound on a source needs a suitable bound on
    // each image prefix. Try the shortest supporting prefix. When no
    // such prefix fits, retain the source branch and ask its children.
    vector<char> branch;
    vector<unsigned char> need;
    vector<U> queue;

    void ask(U i, int upper) {
        if (upper < 0 || int(tree[i].bound) > upper)
            throw runtime_error("demand");
        if (upper < int(need[i])) {
            need[i] = upper;
            queue.push_back(i);
        }
    }
    void compress() {
        branch.assign(tree.size(), 0);
        need.assign(tree.size(), cap + 1);
        queue.clear();
        for (U i = 1; i <= 18; i++)
            ask(i, cap);
        for (U q = 0; q < queue.size(); q++) {
            U i = queue[q];
            int t = need[i];
            auto [x, k, c, who, s] = tree[i];
            int target[2];
            U next[2];
            bool accepted = true;
            for (int d = 0; d < 2; d++) {
                auto z = decimal::image(x, k, d);
                int w = weight(x, z);
                target[d] = t - w;
                if (t - w >= cap) {
                    next[d] = 0;
                    continue;
                }
                W y = z.sums;
                U u = 0;
                for (U j = 0; j < k && tree[u].child; j++) {
                    u = tree[u].child + int(y & 31) - !u;
                    y >>= 5;
                    if (int(tree[u].bound) <= target[d])
                        break;
                }
                next[d] = u;
                if (int(tree[u].bound) > target[d]) {
                    accepted = false;
                    break;
                }
            }
            if (accepted) {
                for (U d = 0; d < 2; d++)
                    if (next[d])
                        ask(next[d], target[d]);
            } else {
                if (!c)
                    throw runtime_error("unavailable expansion");
                branch[i] = 1;
                for (U d = c; d < c + 19; d++)
                    ask(d, t);
            }
        }
        branch[0] = 1;
        fold(0, cap);
    }
    bool fold(U i, U v) {
        auto &t = tree[i];
        U scope = min(v, U(need[i])), mx = 0;
        bool grow = branch[i];
        if (t.child) {
            for (U l = 0; l < 19 - !i; l++) {
                U j = t.child + l;
                grow |= fold(j, scope);
                mx = max(mx, tree[j].bound);
            }
        }
        if (!grow)
            t.child = 0;
        t.bound = grow ? mx : scope;

        return grow || scope < v;
    }
    // Verify the folded tree again before emitting preorder bytes.
    void emit(U i) {
        auto &t = tree[i];
        cout.put(t.child ? 255 : t.bound);
        if (t.child) {
            for (U d = 0; d < 19 - !i; d++)
                emit(t.child + d);
        } else
            transitions(i, [&](U v, int w) {
                if (w + int(tree[v].bound) > int(t.bound))
                    throw runtime_error("invalid compressed price");
            });
    }
    void run() {
        tree.reserve(limit);
        tree.emplace_back(0, 0, cap);
        split(0);
        refine();
        check();
        reset(0);
        shifted = false;
        cap = 5;
        refine();
        reset(0);
        check();
        cheapest();
        check();
        compress();
        emit(0);
    }
};
} // namespace

int main() {
    try {
        ios::sync_with_stdio(false);
        cout.exceptions(ios::badbit | ios::failbit);
        Search{}.run();
        cout.flush();
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
