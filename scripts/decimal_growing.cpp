// Test gaps between growing palindromes, or between a late one and a
// second occurrence of its 35-bit growth record. All widths are allowed.
#include "decimal_layers.hpp"

#include <iostream>
#include <string>
#include <string_view>

namespace {
using namespace decimal_layers;
using namespace std;
constexpr string_view dawn = "10001010101010101001001010101010010";
constexpr Id eleven = 1u << 11;
struct Request {
    string kind;
    int lag;
    int depth; // Protect the whole window except in a record test.
    string growth;
    bool possible = true;

    Request(string name, int n) : kind(name), lag(n), depth(kind == "record" ? 0 : 64),
                                 growth(lag + (depth ? 0 : 35), '?') {
        check(kind == "any" || kind == "late" || kind == "record", "unknown test");
        auto put = [&](int t, int count) {
            for (int j = 0; j < count && t+j < int(growth.size()); ++j) {
                auto &bit = growth[t+j];
                if (bit != '?' && bit != dawn[j])
                    possible = false;
                bit = dawn[j];
            }
        };
        put(0, kind == "any" ? 10 : 35);
        if (kind == "record")
            put(lag, 35);
    }
    Id allowed(int t, int col) const {
        if (t != 0 && (t != lag || kind == "record"))
            return col ? all_sums : all_sums - 1;
        if (col == 0)
            return eleven;
        if (col < 6 && (t ? lag >= 28 : kind != "any"))
            return col == 1 ? eleven : 1;
        return eleven | 1;
    }
};

// Seed the first column separately to enforce positivity. At this cut
// the input units pair sums to q, so the low output digit is q % 10.
Graph start(const Request &r) {
    Graph g(r.growth.size());
    for (auto &row : g.rows)
        row.size = 18;
    for (int t = 0; t < g.length(); ++t)
        for (int gain : {0, 1}) {
            if (r.growth[t] == '0' + (1-gain))
                continue;
            for (auto [q, s, k] : rule.moves[encode(gain ? 10 : 1, 0, 0)])
                if (s > q%10 && (r.allowed(t, 0) >> q & 1) &&
                    (r.allowed(t+1, 0) >> s & 1))
                    g.rows[t].edges.push_back({q-1, s-1, k});
        }
    return g;
}

void exclude(const Request &r, size_t cap) {
    size_t peak = 0;
    int end = int(r.growth.size()), cols = 0;
    if (r.possible) {
        Graph g = start(r);
        for (cols = 2; cols <= 64; ++cols) {
            // An empty depth-one graph is also empty at depth two.
            if (!Lift(g, r, cols-1).apply(cap, nullptr, true))
                break;
            end = g.length();
            check(g.begin == 0 && end >= r.lag, "budget lost the requested lag");
            size_t mass = 0;
            for (auto &row : g.rows)
                mass += row.size;
            peak = max(peak, mass);
        }
        check(cols <= 64, "no exclusion");
    }
    cout << r.kind << ' ' << r.lag << ' ' << cols << ' ' << end << ' ' << peak << endl;
}
} // namespace

int main() {
    try {
        string kind;
        int lag;
        size_t limit;
        while (cin >> kind >> lag >> limit) {
            check(lag > 0 && lag <= 512 && limit > 0 && limit <= 100000000, "invalid budget");
            exclude(Request(kind, lag), limit);
        }
        check(cin.eof(), "invalid job");
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
