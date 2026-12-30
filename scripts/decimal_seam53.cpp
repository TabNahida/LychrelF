// The 53-letter seam at depth 55,143. Check actual additions, exclude
// finite open rectangles and compute the recurrent six-column matrix.
// There is no imposed time period on the newly attached sums.
#include "decimal_layers.hpp"

#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>

namespace {
using namespace decimal_layers;
using namespace std;

constexpr size_t depth = 55143;
constexpr int anchor = 10;
constexpr int phases = decimal_layers::period;
constexpr size_t width = 2 * depth + 13;
constexpr char middle[] = "911499901791998942070000005090006";

char letter(int gate) {
    return char('A' + (gate < 4 ? gate ^ 2 : gate));
}
Id decode(char letter) {
    Id z = Id(letter - 'A');
    check(z < 26, "invalid boundary");
    return z < 4 ? z ^ 2 : z;
}
bool aligned(Id g) {
    int a = offset(g);
    return (!a && !(g & 1)) || (radix(g) == 10 && a == 1 && (g & 1));
}

struct Addition {
    string next;
    vector<unsigned char> carries;
    explicit Addition(const string &x) : next(x.size(), '0'), carries(x.size() + 1) {
        for (size_t i = 0; i < x.size(); ++i) {
            size_t j = x.size() - 1 - i;
            int q = x[i] + x[j] - 96 + carries[i];
            next[j] += char(q % 10);
            carries[i + 1] = q / 10;
        }
        if (carries.back())
            next.insert(next.begin(), '1');
    }
    Id gate(size_t j) const {
        size_t n = carries.size() - 1;
        check(j < n, "cut past input");
        int a = (carries.back() ? next[j] - '0' : 0) - carries[n - j];
        return encode(carries.back() ? 10 : 1, a, carries[j]);
    }
};

bool ends(const string &x, const string &y) {
    return !x.compare(0, depth, y, 0, depth) &&
           !x.compare(x.size() - depth, depth, y, y.size() - depth, depth);
}

string literal(string x) {
    check(x.size() == width && x.front() != '0' &&
              x.find_first_not_of("0123456789") == string::npos, "reference input");
    vector<string> base;
    string left, right;
    for (int i = 0; i < 153; ++i) {
        if (i < phases)
            base.push_back(x);
        if (i == phases)
            check(ends(x, base[0]), "lost reference return");
        Addition a(x);
        left += letter(a.gate(depth));
        right += letter(a.gate(depth + 1));
        x = move(a.next);
    }
    cout << "reference " << left << ' ' << right << '\n';
    string word = left.substr(0, phases);
    for (auto [phase, inside, n] : {tuple{48, middle, 135}, tuple{0, "989498020106", 31}}) {
        const auto &b = base[phase];
        string y = b.substr(0, depth) + inside + b.substr(b.size() - depth);
        for (int i = 0; i <= n; ++i) {
            int p = (phase + i) % phases;
            check(ends(y, base[p]), "earlier end mismatch");
            Addition a(y);
            char z = letter(a.gate(depth));
            check((word[p] == z) == (i < n), "wrong failure time");
            if (i < n)
                check(!aligned(a.gate(3)) || !aligned(a.gate(9)), "missing mark");
            else {
                check(!ends(a.next, base[(p + 1) % phases]), "missing failure");
                cout << "break " << phase << ' ' << n + 1 << ' ' << z << '\n';
            }
            y = move(a.next);
        }
    }
    return word;
}

struct Free {
    int depth = 0;
    Id allowed(int, int) const { return all_sums; }
};

// Truncate only after both reachability passes. A discarded time layer
// weakens the test. A budget failure always stops the program.
void exclude(const string &word, int phase, int n, int k, size_t cap) {
    Graph g(n);
    Free free;
    for (int t = 0; t < n; ++t)
        g.rows[t].edges.push_back({0, 0, decode(word[(phase + t) % phases])});
    cout << "open " << phase << ' ' << n << ' ' << k;
    for (int i = 0; i < k; ++i) {
        bool survives = Lift(g, free, i).apply(cap);
        check(survives == (i + 1 != k), "wrong obstruction depth");
        if (survives)
            cout << ' ' << g.begin << ' ' << g.begin + g.length();
    }
    cout << '\n';
}

// Vertices are (phase, base-19 word). Keep entire vectors of sums.
// Any infinite path has a suffix with no sources or sinks in the
// finite graph. Iteration of the lift therefore preserves such a suffix.
struct Edge {
    Key u, v;
    Id gate;
};
using Ring = array<vector<Edge>, phases>;
using Node = pair<int, Key>;
struct Vertex {
    vector<size_t> in, out;
    size_t incoming = 0, outgoing = 0;
    bool live = true;
};

Ring extend(const Ring &base) {
    map<Node, size_t> index;
    vector<Vertex> nodes;
    struct Link {
        int phase;
        Edge e;
        size_t a, b;
    };
    vector<Link> links;
    auto at = [&](int p, Key k) {
        auto [it, inserted] = index.try_emplace({p, k}, nodes.size());
        if (inserted)
            nodes.emplace_back();
        return it->second;
    };
    for (int t = 0; t < phases; ++t)
        for (auto [u, v, g] : base[t])
            for (auto [q, s, label] : rule.moves[g]) {
                Edge e{u * 19 + q, v * 19 + s, label};
                size_t a = at(t, e.u), b = at((t + 1) % phases, e.v);
                nodes[a].out.push_back(links.size());
                nodes[b].in.push_back(links.size());
                links.push_back({t, e, a, b});
            }
    deque<size_t> retired;
    for (size_t v = 0; v < nodes.size(); ++v) {
        auto &a = nodes[v];
        a.incoming = a.in.size();
        a.outgoing = a.out.size();
        if (!a.incoming || !a.outgoing)
            retired.push_back(v);
    }
    while (!retired.empty()) {
        size_t v = retired.front();
        retired.pop_front();
        if (!nodes[v].live)
            continue;
        nodes[v].live = false;
        for (size_t j : nodes[v].out) {
            auto target = links[j].b;
            if (nodes[target].live && !--nodes[target].incoming)
                retired.push_back(target);
        }
        for (size_t j : nodes[v].in) {
            auto source = links[j].a;
            if (nodes[source].live && !--nodes[source].outgoing)
                retired.push_back(source);
        }
    }
    Ring result;
    for (auto &q : links)
        if (nodes[q.a].live && nodes[q.b].live)
            result[q.phase].push_back(q.e);
    return result;
}

void transfer(const Ring &g) {
    set<Key> starts;
    for (auto e : g[anchor])
        starts.insert(e.u);
    check(starts.size() == 10, "wrong cross-section");
    cout << "anchor " << anchor;
    for (auto k : starts)
        cout << ' ' << k;
    cout << '\n';
    // Count paths backwards, one terminal vertex at a time.
    for (Key j : starts) {
        map<Key, uint64_t> weights{{j, 1}};
        for (int t = phases; t-- > 0;) {
            map<Key, uint64_t> prev;
            for (auto e : g[(t + anchor) % phases]) {
                auto v = weights[e.v];
                auto &u = prev[e.u];
                check(numeric_limits<uint64_t>::max() - u >= v, "matrix overflow");
                u += v;
            }
            weights.swap(prev);
        }
        cout << "column";
        for (Key u : starts)
            cout << ' ' << weights[u];
        cout << '\n';
    }
}

void layers(const string &word) {
    Ring g;
    for (int i = 0; i < phases; ++i)
        g[i].push_back({0, 0, decode(word[i])});
    for (int k = 1; k <= 7; ++k) {
        g = extend(g);
        size_t vertices = 0, edges = 0;
        for (const auto &layer : g) {
            set<Key> keys;
            edges += layer.size();
            for (auto e : layer)
                keys.insert(e.u);
            vertices += keys.size();
        }
        cout << "ring " << k << ' ' << vertices << ' ' << edges << '\n';
        check((k == 7) == !edges, "unexpected recurrent depth");
        if (k == 6)
            transfer(g);
    }
}
} // namespace

int main() try {
    std::string x;
    if (!(std::cin >> x))
        throw std::runtime_error("expected the 110299-digit input");
    auto word = literal(x);
    exclude(word, 47, 84, 12, 32000);
    exclude(word, 29, 125, 7, 50000);
    layers(word);
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
