// Time-layered automata for fixed decimal end sums at multiples of 53.
// Each vertex describes ONE joint vector of sums. An edge carries the gate
// on its inner side. Horizontal extension keeps the temporal endpoints open
// unless the problem explicitly prescribes the current sum at a checkpoint.
#include "decimal_layers.hpp"

#include <charconv>
#include <iostream>
#include <string>
#include <string_view>

namespace {
using namespace std;
using namespace decimal_layers;
int integer(string_view s, int lo, int hi) {
    int n = 0;
    auto [p, e] = from_chars(s.data(), s.data() + s.size(), n);
    check(e == errc{} && p == s.data() + s.size() && lo <= n && n <= hi,
          "numeric argument out of range");
    return n;
}
string next_word(const string &x) {
    string y(x.size(), '0');
    int c = 0;
    for (size_t i = 0; i < x.size(); ++i) {
        const size_t j = x.size() - 1 - i;
        int v = x[i] + x[j] - 96 + c;
        y[j] += v % 10;
        c = v / 10;
    }
    if (c)
        y.insert(y.begin(), '1');
    return y;
}
struct Frame {
    int factor = 1;
    vector<unsigned char> sums, labels;
};
struct Reference {
    int depth;
    array<Frame, period> rows;
    explicit Reference(const string &seed, int d) : depth(d) {
        check(seed.size() >= 2u * d && seed.size() <= 1000000 && seed[0] != '0' &&
                  seed.find_first_not_of("0123456789") == string::npos,
              "invalid reference");
        string x = seed;
        for (auto &row : rows) {
            string y = next_word(x);
            int f = row.factor = x.size() == y.size() ? 1 : 10;
            int a = 0, c = 0;
            for (int j = 0; j < depth; ++j) {
                int q = x[j] + x[x.size() - 1 - j] - 96;
                row.sums.push_back(q);
                row.labels.push_back(encode(f, a, c));
                a = q + 10 * a - f * (y[j] - 48);
                c = (q + c) / 10;
                check(-1 <= a && a < f, "bad offset");
            }
            x = move(y);
        }
        check(x.substr(0, d) == seed.substr(0, d) &&
                  x.substr(x.size() - d) == seed.substr(seed.size() - d),
              "reference is not a 53-step digit return at this depth");
    }
};
struct Cone {
    int depth, first, phase;
    const Reference &ref;
    array<int, period> known;
    const Frame &at(int t) const { return ref.rows[(phase + t) % period]; }
    Cone(const Reference &reference, int s)
        : depth(reference.depth), first(depth), phase(s), ref(reference) {
        int n = depth;
        for (int t = 0; t < period; t++) {
            known[t] = n;
            const auto &row = at(t);
            while (n && row.sums[n - 1] == 9)
                --n;
            check(n > 1, "reference does not force an exterior");
            // The last non-nine sum determines the carry sent outwards.
            // The low stream is fixed. The high stream gains one place
            // on a growth, so one extra output pair then stays known.
            --n;
            first = min(first, n);
            n += row.factor == 10;
        }
    }
    Id allowed(int t, int col) const {
        if (col >= depth || col >= known[t % period])
            return all_sums;
        return 1u << at(t).sums[col];
    }
};
Graph exterior(const Cone &c, int rounds) {
    Graph g(period);
    for (int t = 0; t < period; ++t)
        g.rows[t].edges.push_back({0, 0, c.at(t).labels[c.first]});
    for (int j = c.first; j < c.depth; j++)
        check(Lift(g, c, j).apply(8000000), "reference does not close");
    g.repeat(rounds);
    return g;
}
void bound(const Cone &c, int rounds, size_t cap) {
    auto outer = exterior(c, rounds);
    for (size_t budget = min<size_t>(cap, 3000);; budget = min(cap, 2 * budget)) {
        auto g = outer;
        string path;
        for (int j = 0; j < min(50, c.depth); ++j) {
            try {
                if (!Lift(g, c, c.depth + j).apply(budget)) {
                    cout << "B " << c.phase << " " << c.depth - c.first << " " << j + 1 << path
                         << "\n";
                    return;
                }
            } catch (const length_error &) {
                break;
            }
            path += " " + to_string(g.begin) + " " + to_string(g.begin + g.length());
        }
        if (budget == cap)
            break;
    }
    throw runtime_error("no exclusion in the checked columns");
}

// If the middle is specified, its last high carry selects a unique edge.
// At a gain the alternatives for the signed offset differ by ten.
// The untrimmed graph checks all survivors of a possibly shorter prefix.
struct Step {
    int low = -1;
    bool gain = false;
    array<Id, 2> dst{missing, missing};
    array<int, 2> high{};
    void attach(Arc e) {
        int c = e.gate & 1;
        check(low < 0 || (low == c && gain == (e.gate >= 4)), "non-deterministic input");
        low = c;
        gain = e.gate >= 4;
        for (int bit = 0; bit <= 1; ++bit) {
            int h = offset(e.gate) + bit;
            if (h < 0 || h >= (gain ? 10 : 1))
                continue;
            check(dst[bit] == missing, "duplicate transition");
            dst[bit] = e.dst;
            high[bit] = h;
        }
    }
};
using Digits = array<unsigned char, 96>;
struct Machine {
    vector<vector<Step>> rows;
    explicit Machine(const Graph &g) {
        for (int t = 0; t < g.length(); ++t) {
            auto &row = rows.emplace_back(g.rows[t].size);
            for (auto e : g.rows[t].edges)
                row[e.src].attach(e);
            for (const auto &s : row)
                check(s.low >= 0, "dead vertex");
        }
    }
    bool accepts(Id initial, Digits &start, int width) const {
        Id v = initial;
        Digits scratch;
        auto x = start.data(), y = scratch.data();
        for (const auto &layer : rows) {
            const Step &s = layer[v];
            int c = s.low;
            for (int j = 0; j < width; ++j) {
                int z = x[j] + x[width - 1 - j] + c;
                c = z >= 10;
                y[j] = z - 10 * c;
            }
            v = s.dst[c];
            if (v == missing)
                return false;
            if (s.gain)
                y[width++] = s.high[c];
            swap(x, y);
        }
        return true;
    }
};
// The words are stored from the units end. The sum of a pair determines
// the entire next image, so any one splitting suffices for the search.
void inner(Digits &a, int r, int width, Key key) {
    for (int j = 0; j < width / 2; ++j) {
        int q = key % 19;
        key /= 19;
        a[r + j] = min(q, 9);
        a[r + width - 1 - j] = max(0, q - 9);
    }
    if (width & 1)
        a[r + width / 2] = key;
}
string middle(Key prefix, int r, int width, Key key) {
    Digits d;
    inner(d, r, width, key);
    int n = width + 2 * r;
    for (int j = r; j-- > 0;) {
        int q = prefix % 19;
        prefix /= 19;
        d[j] = min(q, 9);
        d[n - 1 - j] = max(0, q - 9);
    }
    string x;
    for (int i = 0; i < n; ++i)
        x += char(48 + d[i]);
    return x;
}
void one_width(int w, int r, const vector<Key> &keys, const Machine &boundary,
               const Machine &full) {
    int m = w - 2 * r;
    Key options = m % 2 ? 10 : 1;
    for (int j = 0; j < m / 2; j++)
        options *= 19;
    vector<string> hits;
#pragma omp parallel
    {
        vector<string> local;
        Digits a;
#pragma omp for schedule(dynamic, 512)
        for (Id i = 0; i < keys.size(); ++i) {
            for (Key q = 0; q < options; ++q) {
                inner(a, 0, m, q);
                if (!boundary.accepts(i, a, m))
                    continue;
                string s = middle(keys[i], r, m, q);
                for (int j = 0; j < w; ++j)
                    a[j] = s[j] - 48;
                if (full.accepts(0, a, w))
                    local.push_back(move(s));
            }
        }
#pragma omp critical
        hits.insert(hits.end(), local.begin(), local.end());
    }
    sort(hits.begin(), hits.end());
    cout << "C " << w << " " << r << " " << keys.size() << " " << boundary.rows.size() << " "
         << options * keys.size() << " " << hits.size() << "\n";
    for (auto &x : hits)
        cout << "H " << (x.empty() ? "-" : x) << "\n";
}
void census(const Cone &c, int rounds, int max_middle, int max_pairs, Id cap) {
    Graph g = exterior(c, rounds);
    const Machine full(g);
    vector<Key> keys{0};
    int w = 0;
    for (int r = 0; r <= max_pairs; ++r) {
        if (r > 0 && !Lift(g, c, c.depth + r - 1).apply(cap, &keys)) {
            cout << "E " << r << "\n";
            return;
        }
        Machine tail(g);
        while (w <= max_middle && (r == max_pairs || w < 2 * r + 2)) {
            one_width(w, r, keys, tail, full);
            ++w;
        }
    }
}
} // namespace
int main(int argc, char **argv) try {
    check(argc >= 2, "usage: decimal_laps bound DEPTH ROUNDS PHASE|-1 CAP or census DEPTH ROUNDS "
                     "PHASE CAP MAX_MIDDLE PAIRS");
    bool upper = string_view(argv[1]) == "bound";
    check((upper && argc == 6) || (!upper && string_view(argv[1]) == "census" && argc == 8),
          "invalid options");
    int d = integer(argv[2], 100, 500000);
    // For a sweep, accept a separate exclusion order for each phase.
    string_view orders(argv[3]);
    bool schedule = upper && orders.size() == period;
    if (schedule)
        check(orders.find_first_not_of("123456") == string_view::npos, "invalid order");
    int rounds = schedule ? 0 : integer(orders, 1, upper ? 6 : 2);
    int phase = integer(argv[4], upper ? -1 : 0, period - 1);
    Id cap = integer(argv[5], 2, 20000000);
    string word, extra;
    check(bool(cin >> word) && !(cin >> extra), "expected one reference");
    Reference ref(word, d);
    if (upper) {
        for (int t = 0; t < period; t++)
            if (phase == -1 || phase == t)
                bound(Cone(ref, t), schedule ? orders[t] - '0' : rounds, cap);
    } else {
        int m = integer(argv[6], 0, 30), pairs = integer(argv[7], 0, m / 2);
        check(m - 2 * pairs <= 12, "too many unrestricted digits");
        census(Cone(ref, phase), rounds, m, pairs, cap);
    }
    check(bool(cout), "write failed");
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
