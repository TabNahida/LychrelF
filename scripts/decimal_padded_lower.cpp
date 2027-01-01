// Prefix proofs for two copies of 196 with an arbitrary decimal middle.
// The free graph may choose its high carry again at every addition.
// A proof can be shortened by retaining only the part of each successor
// used by that successor's proof. Numbers in the output are local node IDs.
#include <algorithm>
#include <array>
#include <charconv>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace {
using namespace std;
using Index = unordered_map<string, int>;
struct Edge {
    string next;
    bool different = false;
    bool lock = false;
};

// A word contains sums in [0,18], outermost first. We can scan the
// low columns immediately. Start the high columns with each input bit.
array<Edge, 2> successors(const string &q, int width) {
    string low(width, 0);
    int bottom = 0;
    for (int i = 0; i < width; i++) {
        int z = q[i] + bottom;
        low[i] = z % 10;
        bottom = z / 10;
    }
    array<Edge, 2> out;
    string high(width + 1, 0);
    for (int bit = 0; bit < 2; bit++) {
        int top = bit;
        for (int i = width - 1; i >= 0; i--) {
            int z = q[i] + top;
            high[i + 1] = z % 10;
            top = z / 10;
        }
        high[0] = top;
        Edge &e = out[bit];
        e.lock = top && bit && !bottom && high[width] == 0;
        e.next.resize(width);
        for (int i = 0; i < width; i++) {
            int y = high[i + 1 - top];
            e.different |= low[i] != y;
            e.next[i] = low[i] + y;
        }
    }
    return out;
}

struct Node {
    string word;
    int steps;
    vector<int> children;
};

class Solver {
    // A zero index is the proof of zero steps. Negative means the
    // requested proof failed. No negative index is ever printed.
    vector<Node> nodes{{"", 0, {}}};
    vector<Index> prefixes, failed, plain, locked;
    vector<int> labels;
    int printed = 0;

    int add(const string &q, int n, vector<int> refs) {
        int id = nodes.size();
        nodes.push_back({q, n, move(refs)});
        return id;
    }

    int known(const string &q, int n) const {
        string part;
        part.reserve(q.size());
        for (char c : q) {
            part += c;
            auto it = prefixes[n].find(part);
            if (it != prefixes[n].end())
                return it->second;
        }
        return 0;
    }

    // Find the shortest prefix excluding all free marks in steps 1..n.
    // Each full successor needs at least its own minimal depth, since
    // cropping a legal transition yields a legal transition at that cut.
    // At a shorter cut the available bits can give additional outcomes.
    // Check both explicitly before accepting a smaller depth.
    int least(const string &q, int n) {
        if (!n)
            return 0;
        if (int id = known(q, n))
            return id;
        if (failed[n].contains(q))
            return -1;
        int width = q.size(), low = 1;
        auto edges = successors(q, width);
        array<int, 2> ids;
        for (int bit = 0; bit < 2; bit++) {
            const auto &e = edges[bit];
            if (!e.different || (ids[bit] = least(e.next, n - 1)) < 0) {
                failed[n].emplace(q, bit);
                return -1;
            }
            low = max(low, int(nodes[ids[bit]].word.size()));
        }
        for (int k = low; k < width; k++) {
            auto shorter = successors(q, k);
            array<int, 2> child{};
            bool ok = true;
            for (int bit = 0; bit < 2; bit++) {
                auto &e = shorter[bit];
                if (!e.different) {
                    ok = false;
                    break;
                }
                if (e.next.starts_with(nodes[ids[0]].word))
                    child[bit] = ids[0];
                else if (e.next.starts_with(nodes[ids[1]].word))
                    child[bit] = ids[1];
                else if ((child[bit] = least(e.next, n - 1)) < 0) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                width = k;
                ids = child;
                break;
            }
        }
        string part = q.substr(0, width);
        int id = add(part, n, {ids[0], ids[1]});
        return prefixes[n][part] = id;
    }

    // A unary node assumes that the carry at this exact cut is zero.
    // A parent may invoke it only when the decimal one-step rule fires.
    int guarded(const string &q, int n, bool zero, bool exact) {
        if (!n)
            return 0;
        auto &cache = (zero ? locked : plain)[n];
        auto old = cache.find(q);
        if (old != cache.end() && (!exact || old->second < 0 || nodes[old->second].word == q))
            return old->second;
        if (zero) {
            int both = guarded(q, n, false, false);
            if (both >= 0)
                return both;
        }
        int id = least(q, n);
        if (id > 0 && (!exact || nodes[id].word == q))
            return cache[q] = id;
        auto e = successors(q, q.size());
        vector<int> ids;
        for (int i = 0; i < (zero ? 1 : 2); i++) {
            if (!e[i].different)
                return cache[q] = -1;
            int child = guarded(e[i].next, n - 1, e[i].lock, false);
            if (child < 0)
                return cache[q] = -1;
            ids.push_back(child);
        }
        if (!zero && !exact && q.size() > 1) {
            int shorter = guarded(q.substr(0, q.size() - 1), n, false, false);
            if (shorter >= 0)
                return cache[q] = shorter;
        }
        return cache[q] = add(q, n, move(ids));
    }

    // At time zero every next sum is possible. Cover all nineteen
    // alternatives, including those of overlapping or padded inputs.
    int split(const string &q, int n, int budget) {
        int id = guarded(q, n, false, true);
        if (id >= 0 || !budget)
            return id;
        vector<int> ids;
        for (char z = 0; z < 19; z++) {
            int child = split(q + z, n, budget - 1);
            if (child < 0)
                return -1;
            ids.push_back(child);
        }
        return add(q, n, move(ids));
    }

    int emit(int id) {
        if (!id || labels[id])
            return labels[id];
        const Node &v = nodes[id];
        vector<int> ids;
        for (int child : v.children)
            ids.push_back(emit(child));
        for (int c : v.word)
            cout << "0123456789ABCDEFGHI"[c];
        cout << " " << v.steps;
        for (int i : ids)
            cout << " " << i;
        cout << '\n';
        return labels[id] = ++printed;
    }

public:
    explicit Solver(int n) : prefixes(n + 1), failed(n + 1), plain(n + 1), locked(n + 1) {}
    // A search filter. Output every unresolved prefix after pruning the
    // ones with a lower proof. The survivors need not have any actual hit.
    void frontier(int k, int n, int pairs) {
        const string root = string({7, 18, 7}) + string(k, 0);
        vector<string> level{root};
        for (int i = 0; i < pairs; ++i) {
            vector<string> next;
            for (const auto &q : level)
                for (char v = 0; v <= 18; ++v) {
                    string row = q + v;
                    if (guarded(row, n, false, false) < 0)
                        next.push_back(move(row));
                }
            level.swap(next);
        }
        for (auto &q : level) {
            for (char c : q.substr(root.size()))
                cout << "0123456789ABCDEFGHI"[int(c)];
            cout << '\n';
        }
    }

    void run(int k, int n, int budget) {
        string q = string({7, 18, 7}) + string(k, 0);
        int id = budget < 0 ? least(q, n) : split(q, n, budget);
        if (id < 0) {
            if (budget >= 0)
                throw runtime_error("inconclusive with this split budget");
            // This trace need not be realizable by a single integer.
            cout << "? ";
            for (; n; n--) {
                int bit = failed[n].at(q);
                cout << bit;
                auto e = successors(q, q.size())[bit];
                if (!e.different) {
                    cout << '\n';
                    return;
                }
                q = move(e.next);
            }
            throw logic_error("missing mark");
        }
        labels.resize(nodes.size());
        emit(id);
    }
};
int number(string_view s, int lo, int hi) {
    int v = 0;
    auto [p, ec] = from_chars(s.data(), s.data() + s.size(), v);
    if (ec != errc() || p != s.data() + s.size() || v < lo || v > hi)
        throw invalid_argument("invalid parameter");
    return v;
}
} // namespace

int main(int argc, char **argv) try {
    if (argc == 5 && string_view(argv[1]) == "--frontier") {
        int k = number(argv[2], 0, 80), n = number(argv[3], 1, 256);
        Solver(n).frontier(k, n, number(argv[4], 1, 6));
        if (!cout.flush())
            throw runtime_error("write error");
        return 0;
    }
    if (argc != 3 && argc != 4)
        throw invalid_argument("decimal_padded_lower zeros horizon [max_splits] or "
                               "decimal_padded_lower --frontier zeros horizon pairs");
    int k = number(argv[1], 0, 80), t = number(argv[2], 1, 256);
    int budget = argc == 3 ? -1 : number(argv[3], 0, 16);
    Solver(t).run(k, t, budget);
    if (!cout.flush())
        throw runtime_error("write error");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
