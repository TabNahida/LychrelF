// Remove histories which cannot lead to a matching output. Refine the
// remaining paths from the original prefix, carrying the old vertex id.
// A node has two outgoing choices (the high carry from deeper inside).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using Id = uint32_t;
constexpr Id marked = 1u << 30, absent = marked - 1;

void require(bool ok, const char *message) {
    if (!ok)
        throw runtime_error(message);
}
int number(string s, int limit) {
    size_t used = 0;
    int x = stoi(s, &used);
    require(used == s.size() && 0 < x && x <= limit, "invalid argument");
    return x;
}

struct Row {
    int depth;
    Id matches = 0, kept = 0, live = 0;
    vector<Id> to;
};
using Graph = vector<Row>;
struct State {
    string q;
    Id old, edge;
};

// Convert one high carry at the new, deeper cut to the carry at the
// shallower cut. Compute both end digits even on a width gain.
struct Result {
    int prior;
    bool equal;
};
Result step(const string &v, int h, int depth, string &dest) {
    int n = int(v.size()), g = h;
    for (int x : v)
        if (x != 9) {
            g = x > 9;
            break;
        }
    int low = 0;
    dest.resize(n);
    for (int i = 0; i < n; ++i) {
        int x = v[i] + low;
        low = x / 10;
        dest[i] = char(x % 10);
    }
    bool equal = true;
    int prior = h;
    for (int j = n; j-- > 0;) {
        if (j + 1 == depth)
            prior = h;
        int x = v[j] + h;
        h = x / 10;
        if (j + g < n) {
            equal &= x % 10 == dest[j + g];
            dest[j + g] += char(x % 10);
        }
    }
    require(g == h, "inconsistent growth");
    if (g) {
        equal &= dest[0] == 1;
        ++dest[0];
    }
    return {prior, equal};
}

// Shortening every word by the same amount can only add paths.
void coalesce(Row &r, vector<State> &input, vector<State> &next, Id cap, int minimum) {
    sort(next.begin(), next.end(), [](const State &a, const State &b) { return a.q < b.q; });
    int width = r.depth;
    if (next.size() > cap) {
        for (;;) {
            Id size = 1;
            for (size_t j = 1; j < next.size(); ++j)
                size += next[j].q.compare(0, width, next[j - 1].q, 0, width) != 0;
            if (size <= cap)
                break;
            require(--width >= minimum, "insufficient capacity to preserve the earlier projection");
        }
    }
    input.clear();
    input.reserve(next.size());
    for (auto &v : next) {
        v.q.resize(width);
        const auto edge = v.edge;
        if (input.empty() || input.back().q != v.q)
            input.push_back(std::move(v));
        else
            require(input.back().old == v.old, "ambiguous previous vertex");
        r.to[edge] = (r.to[edge] & marked) | Id(input.size() - 1);
    }
}

Graph extend(const Graph &prior, const string &start, int limit, Id cap) {
    Graph graph;
    vector<State> group{{start, 0, 0}}, next;
    for (int t = 0; t < limit && !group.empty(); ++t) {
        auto &r = graph.emplace_back();
        r.depth = int(group.front().q.size());
        r.to.assign(2 * group.size(), absent);
        next.clear();
        next.reserve(2 * group.size());
        string q;
        int m = prior.empty() ? r.depth : prior.at(t).depth;
        require(m <= r.depth, "projection width");
        for (Id i = 0; i < group.size(); ++i) {
            const auto &v = group[i];
            for (int bit : {0, 1}) {
                auto [h, match] = step(v.q, bit, m, q);
                Id a = prior.empty() ? marked : prior[t].to.at(2 * v.old + h);
                Id j = 2 * i + bit;
                if (match && (a & marked)) {
                    r.to[j] |= marked;
                    ++r.matches;
                }
                if (t + 1 < limit && (a & absent) != absent)
                    next.push_back({q, a & absent, j});
            }
        }
        if (next.empty())
            break;
        int minimum = prior.empty() ? 1 : prior.at(t + 1).depth;
        coalesce(r, group, next, cap, minimum);
    }
    return graph;
}

// Record both alternatives. An addition may itself be marked and also
// allow a later mark on the same path.
void filter(Graph &g) {
    vector<bool> live;
    for (size_t t = g.size(); t-- > 0;) {
        auto &r = g[t];
        vector<bool> good(r.to.size() / 2);
        for (size_t j = 0; j < r.to.size(); ++j) {
            auto &e = r.to[j];
            if ((e & absent) != absent) {
                require((e & absent) < live.size(), "bad target");
                if (!live[e & absent])
                    e |= absent;
            }
            if ((e & absent) != absent)
                ++r.kept;
            if ((e & marked) || (e & absent) != absent)
                good[j / 2] = true;
        }
        r.live = Id(count(good.begin(), good.end(), true));
        live.swap(good);
    }
}
} // namespace

int main(int argc, char **argv) try {
    require(argc == 4, "expected STEPS BUDGET PASSES");
    int limit = number(argv[1], 2000), cap = number(argv[2], 1000000), passes = number(argv[3], 32);
    string start, extra;
    require(bool(cin >> start) && !(cin >> extra) && start.size() <= 4096, "expected a sum word");
    for (auto &z : start) {
        require(('0' <= z && z <= '9') || ('A' <= z && z <= 'I'), "unknown sum");
        z = char(z <= '9' ? z - '0' : z - 'A' + 10);
    }
    require(start[0] != 0, "zero outer sum");
    Graph g;
    for (int p = 0; p < passes; ++p) {
        g = extend(g, start, limit, cap);
        filter(g);
        cout << "pass " << p << " " << g.size() << '\n';
        for (const auto &r : g)
            cout << r.depth << " " << r.to.size() / 2 << " " << r.matches << " " << r.live << " "
                 << r.kept << '\n';
        cout.flush();
        if (!g.front().live)
            break;
    }
    require(bool(cout), "write failure");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
