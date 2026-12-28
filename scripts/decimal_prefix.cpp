// Open rows for the 62-step decimal palindrome search. Read each
// time strip in either direction. At each new row, test whether three
// more rows can still be filled, with no closure condition on any row.
#include "exterior_middle.hpp"
#include <bitset>
#include <deque>
#include <unordered_map>

namespace {
using namespace middle;
constexpr int states = 19 * 19 * 19;
using Bits = bitset<states>;
constexpr Mask even = 0x55555;
struct Node {
    Bits bits;
    int next[52]{};
    int previous;
};

struct Rows : Automaton {
    bool reverse;
    // The middle time transition is either unconstrained, or required
    // to land on two equal digits. Each edge carries a cut for the next row.
    vector<Arc> edges[52][19];
    Mask previous[52][19]{};
    deque<Node> nodes;
    unordered_map<size_t, int> chains;
    Bits evenStart;
    int full, paired;
    explicit Rows(bool backwards) : reverse(backwards) {
        for (int u = 0; u < 26; u++)
            for (int q = 0; q < 19; q++)
                for (auto [r, v] : arc[u][q]) {
                    int source = reverse ? r : q, target = reverse ? q : r;
                    bool same = r == 2 * ((q + (u & 1)) % 10);
                    for (int j = 0; j <= int(same); j++) {
                        edges[u + 26 * j][source].push_back({target, char(v + 26 * j)});
                        previous[u + 26 * j][target] |= 1u << source;
                    }
                }
        for (int i = 0; i < states; i++)
            if (!(i % 19 % 2 || i / 19 % 19 % 2 || i / 361 % 2))
                evenStart.set(i);
        nodes.push_back({});
        Bits allTriples;
        full = intern(allTriples.set());
        paired = intern(evenStart);
    }
    // Hash collisions are resolved by comparing the full subset.
    int intern(const Bits &b) {
        if (b.none())
            return -1;
        int &first = chains[hash<Bits>{}(b)];
        for (int i = first; i; i = nodes[i].previous)
            if (nodes[i].bits == b)
                return i;
        require(nodes.size() < 1500000, "three-row state limit, no decision");
        nodes.push_back({b, {}, first});
        return first = int(nodes.size()) - 1;
    }
    // Base 19, outermost coordinate first. Strip the equality flag
    // when writing the physical child, but keep it for the next test.
    int advance(int from, int u) {
        int &answer = nodes[from].next[u];
        if (answer)
            return answer;
        Bits result;
        const Bits &b = nodes[from].bits;
        for (int t = 0; t < states; t++)
            if (b[t])
                for (auto [x, a] : edges[u][t % 19])
                    for (auto [y, c] : edges[int(a)][t / 19 % 19])
                        for (auto [z, d] : edges[int(c)][t / 361])
                            result.set(x + 19 * y + 361 * z);
        return answer = intern(result);
    }
};

struct Search : Rows {
    using Rows::Rows;
    Total visits = 0;
    int p = 0, mark = 0;
    string seq;
    // At the return end, the first inward sum different from nine
    // determines the carry entering the 37th high digit.
    Mask decisive = 0;
    set<string> prefixes;
    map<string, Bits> extra;
    void walk(const string &w, int depth, int first) {
        States suffix;
        Mask m = (!mark && reverse) ? even : sums;
        for (int i = p; i-- > 0;) {
            suffix[i + 1] = m;
            m = step(previous[int(w[i])], m);
            if (!m)
                return;
        }
        if (!mark && !reverse)
            m &= even;
        string child(p, 0);
        for (; m; m &= m - 1) {
            int initial = countr_zero(m);
            auto expand = [&](auto &&self, int i, int q, int live) -> void {
                require(++visits <= 6000000000ull, "path limit, no decision");
                for (auto [r, u] : edges[int(w[i])][q]) {
                    if (!(suffix[i + 1] >> r & 1))
                        continue;
                    int state = advance(live, int(u));
                    if (state < 0)
                        continue;
                    child[i] = u;
                    if (i + 1 < p) {
                        self(self, i + 1, r, state);
                        continue;
                    }
                    const Bits &rest = nodes[state].bits;
                    if (reverse && !mark && (rest & evenStart).none())
                        continue;
                    int start = reverse ? r : initial, finish = reverse ? initial : r;
                    int carryTest = first == 9 ? finish : first;
                    seq.push_back(char('a' + start));
                    if (depth > 1)
                        walk(child, depth - 1, carryTest);
                    else {
                        decisive |= 1u << carryTest;
                        if (reverse) {
                            auto &found = extra[seq];
                            found |= mark ? rest : (rest & evenStart);
                        } else
                            prefixes.insert(seq);
                    }
                    seq.pop_back();
                }
            };
            expand(expand, 0, initial, mark || reverse ? full : paired);
        }
    }
    void run(int depth) {
        int id = 0;
        string s, w;
        while (cin >> s) {
            require(cin >> w >> mark && s.size() >= 2 && s.size() <= maxTime &&
                        s.size() == w.size() && mark >= 0 && mark <= int(s.size()),
                    "cut header");
            p = int(w.size());
            for (int i = 0; i < p; i++) {
                int u = w[i] - 'a', g = s[i] - '0';
                require((g == 0 || g == 1) && u >= 0 && u < (g ? 22 : 4), "cut symbol");
                w[i] = char(u + 4 * g + 26 * (i + 1 == mark));
            }
            if (reverse)
                std::reverse(w.begin(), w.end());
            visits = decisive = 0;
            prefixes.clear();
            extra.clear();
            walk(w, depth, 9);
            // On a backward walk the terminal subset also gives the
            // initial sums of the three rows used for lookahead.
            if (reverse)
                for (auto &[base, b] : extra)
                    for (int i = 0; i < states; i++)
                        if (b[i]) {
                            string key = base;
                            for (int j = 0, t = i; j < 3; j++, t /= 19)
                                key += char('a' + t % 19);
                            require(prefixes.size() < 1000000, "prefix limit, no decision");
                            prefixes.insert(key);
                        }
            for (const auto &v : prefixes)
                cout << "F " << v << "\n";
            cout << "D " << id << " " << prefixes.size() << " " << decisive << " " << visits
                 << endl;
            ++id;
        }
        require(id && cin.eof(), "empty or invalid input");
    }
};
} // namespace

int main(int argc, char **argv) try {
    require(argc == 3, "decimal_prefix DEPTH REVERSE");
    int depth = stoi(argv[1]), direction = stoi(argv[2]);
    require(depth >= 1 && depth <= 8 && (direction == 0 || direction == 1), "arguments");
    Search(direction).run(depth);
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
