// Search for integer upper bounds on the number of independent subintervals
// needed to protect a strip of decimal reverse-and-add.  The verifier uses
// ordinary digits, constructs its own automata and checks the inequalities.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace std;
using Transitions = array<int, 19>;
using Costs = vector<int>;
constexpr int unit = 10'000'000;
constexpr int labels = 18;          // parity of length, sum modulo nine
constexpr int choices = 2 * labels; // also flip the next anchor

int sign(int x) {
    return (x > 0) - (x < 0);
}

struct Language {
    // -1 denotes success. A live state means the word seen so far still
    // fails to expose a non-nine at the requested depth.
    vector<Transitions> edge;

    explicit Language(const string &bits) : edge(1) {
        edge[0].fill(-1);
        edge[0][9] = 0;
        for (auto it = bits.rbegin(); it != bits.rend(); ++it)
            prepend(*it == '1');
    }

    int step(int state, int centered) const {
        return state < 0 ? -1 : edge[state].at(centered + 9);
    }

    void reduce(const vector<Transitions> &raw) {
        // Live states start in one class. Number each new class at its
        // first occurrence in breadth-first order, even on the final pass.
        Costs id(raw.size()), next(raw.size());
        size_t previous = 1;
        for (;;) {
            map<Transitions, int> classes;
            for (size_t i = 0; i < raw.size(); ++i) {
                auto key = raw[i];
                for (auto &u : key)
                    if (u >= 0)
                        u = id[u];
                next[i] = classes.emplace(key, int(classes.size())).first->second;
            }
            id.swap(next);
            if (classes.size() == previous)
                break;
            previous = classes.size();
        }
        edge.resize(previous);
        for (size_t i = 0; i < raw.size(); ++i)
            for (int d = 0; d < 19; ++d) {
                int j = raw[i][d];
                edge[id[i]][d] = j < 0 ? -1 : id[j];
            }
    }

    int cap() const {
        // The only unbounded emission is a run of one of these three
        // symbols. One neutral column may be used up at the left edge.
        int bound = 1;
        for (int start = 0; start < int(edge.size()); ++start)
            for (int y : {-9, 0, 9}) {
                int i = start, count = 0;
                while (i != step(i, y)) {
                    i = step(i, y);
                    if (++count > int(edge.size()))
                        throw logic_error("nonconstant tail");
                }
                bound = max(bound, count + 1);
            }
        return bound;
    }

    void prepend(bool grow) {
        // Center at 9. State = last stop, sign of preceding stop (0 if
        // absent), length of pending neutral run, suffix automaton state.
        using State = array<int, 4>;
        vector<Transitions> raw;
        map<State, int> index;
        vector<State> bfs;
        auto lookup = [&](State s) {
            auto [p, fresh] = index.emplace(s, int(bfs.size()));
            if (fresh)
                bfs.push_back(s);
            return p->second;
        };
        lookup({0, 0, 0, 0});
        const int limit = cap();
        for (int i = 0; i < int(bfs.size()); ++i) {
            auto [v, prev, k, j] = bfs[i];
            Transitions row{};
            for (int x = -9; x <= 9; ++x) {
                if (!x) {
                    row[9] = !v ? i : lookup({v, prev, min(k + 1, limit), j});
                    continue;
                }
                if (!v) {
                    row[x + 9] = lookup({x, 0, 0, j});
                    continue;
                }
                int a = sign(v), b = sign(x), mid = (a + b) / 2, u = j;
                auto emit = [&](int y) { u = step(u, y); };
                if (!grow) {
                    if (prev)
                        emit(2 * v - 10 * a + (prev + b) / 2);
                    for (int m = 0; m < k; ++m)
                        emit(-9 * mid);
                } else if (k) {
                    emit(v + mid - 10 * a);
                    for (int m = 1; m < k; ++m)
                        emit(-9 * mid);
                    emit(x + mid - 10 * b);
                } else
                    emit(x + v - 9 * mid);
                row[x + 9] = u < 0 ? -1 : lookup({x, grow ? 0 : a, 0, u});
            }
            raw.push_back(row);
        }
        reduce(raw);
    }
};

struct Prices {
    const Language &dfa;
    int tags, n;
    Costs dual;
    vector<vector<pair<int, int>>> incoming;
    Costs seen, pending;
    vector<int64_t> sums;
    vector<pair<int, int>> sources;

    int flip(int i) const {
        return dual[i / tags] * tags + tags - 1 - i % tags;
    }
    int tag(int a, int q) const {
        return tags == 1 ? 0 : (q + 12 - a) % 11;
    }

    Prices(const Language &lang, int h)
        : dfa(lang), tags(h), n(int(dfa.edge.size()) * tags), dual(dfa.edge.size(), -1),
          incoming(n), seen(labels * n), sums(n) {
        vector<int> bfs{0};
        dual[0] = 0;
        for (size_t k = 0; k < bfs.size(); ++k) {
            int i = bfs[k];
            for (int x = 0; x < 19; ++x) {
                int u = dfa.edge[i][x], r = dfa.edge[dual[i]][18 - x];
                if ((u < 0) != (r < 0))
                    throw logic_error("asymmetric language");
                if (u < 0)
                    continue;
                if (dual[u] < 0) {
                    dual[u] = r;
                    bfs.push_back(u);
                }
                if (dual[u] != r)
                    throw logic_error("bad involution");
            }
        }
        if (bfs.size() != dual.size())
            throw logic_error("unused state");
        for (int i = 0; i < n; ++i)
            for (int x = 0; x < 19; ++x) {
                int u = dfa.edge[i / tags][x];
                if (u >= 0)
                    incoming[u * tags + tag(i % tags, x)].emplace_back(i, x % 9);
            }
    }

    void charge(const Costs &v, int digit, int a, Costs &worst) {
        // For every possible preceding state, maximize over ALL finite
        // gaps of a given length parity and sum, including the empty gap.
        // Propagating in decreasing order makes the first visit optimal.
        sources.clear();
        for (int j = 0; j < int(dfa.edge.size()); ++j) {
            int u = dfa.edge[j][digit];
            if (u >= 0)
                sources.emplace_back(v[u * tags + tag(a, digit)], (j * tags + a) * labels);
        }
        sort(sources.rbegin(), sources.rend());
        fill(seen.begin(), seen.end(), 0);
        fill(sums.begin(), sums.end(), 0);
        for (auto [price, start] : sources) {
            if (seen[start] || price == 0)
                continue;
            seen[start] = price;
            pending.push_back(start);
            while (!pending.empty()) {
                int q = pending.back();
                pending.pop_back();
                int i = q / labels, r = q % 9, parity = (q / 9) % 2;
                sums[i] += price;
                for (auto [b, c] : incoming[i]) {
                    int k = b * labels + 9 * (1 - parity) + (c + r) % 9;
                    if (!seen[k]) {
                        seen[k] = price;
                        pending.push_back(k);
                    }
                }
            }
        }
        for (int i = 0; i < n; ++i) {
            // Flip both endpoints and the intervening word to price the
            // complementary type with the same 18 equally likely labels.
            int64_t cost = unit + (sums[i] + sums[flip(i)] + choices - 1) / choices;
            if (cost > 100LL * unit)
                throw overflow_error("unbounded price");
            worst[i] = max(worst[i], int(cost));
        }
    }

    Costs solve() {
        Costs v(n), w(n);
        for (int iteration = 0; iteration < 200; ++iteration) {
            fill(w.begin(), w.end(), 0);
            for (int d = 0; d < 9; ++d)
                for (int a = 0; a < tags; ++a)
                    charge(v, d, a, w);
            if (v == w)
                return v;
            v.swap(w);
        }
        throw runtime_error("iteration did not close");
    }

    int bound(const Costs &v, bool triple) {
        if (!triple) {
            int top = 0;
            for (int d = 0; d < 9; ++d)
                for (int a = 0; a < tags; ++a)
                    top = max(top, v[dfa.edge[0][d] * tags + a]);
            return unit + top;
        }
        // The first three types are iid. Average over their order before
        // taking a worst case. Each gap may still be chosen adversarially.
        if (tags != 1)
            throw logic_error("tagged triple");
        map<array<int, 3>, pair<int64_t, int>> cases;
        for (int z = 0; z < 9; ++z) {
            Costs end(n);
            charge(v, z, 0, end);
            for (int y = 0; y < 9; ++y) {
                Costs mid(n);
                charge(end, y, 0, mid);
                for (int x = 0; x < 9; ++x) {
                    array<int, 3> key{x, y, z};
                    sort(key.begin(), key.end());
                    auto &[sum, count] = cases[key];
                    sum += unit + mid[dfa.edge[0][x]];
                    ++count;
                }
            }
        }
        int high = 0;
        for (const auto &[key, entry] : cases) {
            auto [sum, count] = entry;
            high = max(high, int((sum + count - 1) / count));
        }
        return high;
    }
};
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc != 2)
            throw invalid_argument("usage: decimal_samples BITS");
        string bits = argv[1];
        if (bits.empty() || bits.size() > 4 || bits.find_first_not_of("01") != string::npos)
            throw invalid_argument("expected one to four bits");
        int tags = bits.front() == '0' && bits.size() > 1 ? 11 : 1;
        bool triple = bits == "100" || bits == "101" || bits == "1000";
        Language lang(bits);
        Prices game(lang, tags);
        auto v = game.solve();
        cout << bits << ' ' << tags << ' ' << lang.edge.size() << ' ' << game.bound(v, triple)
             << '\n';
        for (int i = 0; i < game.n; ++i)
            cout << v[i] << ((i + 1) % tags ? ' ' : '\n');
        return 0;
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
