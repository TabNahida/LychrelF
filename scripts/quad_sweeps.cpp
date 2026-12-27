// Derive prefix partitions for the all-width quaternary proofs.
// Only the final inclusions in QuadFour through QuadSeven are needed by
// the kernels. The partitions and every choice of a cutoff are hints.
#include "quad_sums.hpp"
#include <iostream>
#include <string>
#include <vector>

namespace {
using namespace std;
using namespace lychrel::quaternary::prefix;
constexpr int N = 40;
constexpr int upper(int k) { return k == 0 ? 0 : k == 1 ? 9 : k == 2 ? 11 : 2 * k + 8; }

// At one time, split only at sums that a retained predicate inspects.
struct Partition {
    vector<Tree> cells{{}};
    unordered_map<Tree, I, Hash> index;
    unordered_map<I, I> seen;
    unordered_map<Key, I> merged;
    I intern(Tree s) {
        auto [it, fresh] = index.emplace(s, cells.size());
        if (fresh)
            cells.push_back(s);
        return it->second;
    }
    I shape(const deque<Tree> &trees, I j) {
        if (j < 2)
            return 0;
        if (auto it = seen.find(j); it != seen.end())
            return it->second;
        Tree r = trees[j];
        r.ends = 0;
        for (auto &v : r.ch)
            v = shape(trees, v);
        return seen[j] = intern(r);
    }
    I refine(I a, I b) {
        if (!a || a == b)
            return b;
        if (!b)
            return a;
        if (a > b)
            swap(a, b);
        Key k = Key(a) << 32 | b;
        if (auto it = merged.find(k); it != merged.end())
            return it->second;
        Tree row;
        for (int j = 0; j < 7; j++)
            row.ch[j] = refine(cells[a].ch[j], cells[b].ch[j]);
        return merged[k] = intern(row);
    }
    void emit(int target, const vector<I> &roots) const {
        cout << target << " " << cells.size() << " " << roots.size() << "\n";
        for (I i = 1; i < cells.size(); i++) {
            for (int j = 0; j < 7; j++)
                cout << cells[i].ch[j] << (j == 6 ? '\n' : ' ');
        }
        for (auto v : roots)
            cout << v << " ";
        cout << "\n";
    }
};

struct Row {
    int k, i;
    I a, b;
};
struct Trace : Projections<N> {
    vector<Row> log;
    vector<I> live;
    unordered_map<Key, I> both, inc;
    I meet(I a, I b) {
        if (a == b || b == 1 || !a)
            return a;
        if (a == 1 || !b)
            return b;
        if (a > b)
            swap(a, b);
        Key k = Key(a) << 32 | b;
        auto i = both.find(k);
        if (i != both.end())
            return i->second;
        Tree z;
        auto &x = trees[a], &y = trees[b];
        for (int j = 0; j < 7; j++)
            z.ch[j] = meet(x.ch[j], y.ch[j]);
        z.ends = x.ends & y.ends;
        return both[k] = node(z);
    }
    bool sub(I a, I b) {
        if (!a || b == 1 || a == b)
            return true;
        if (!b || a == 1)
            return false;
        Key k = Key(a) << 32 | b;
        auto i = inc.find(k);
        if (i != inc.end())
            return i->second;
        auto &x = trees[a], &y = trees[b];
        bool ok = (x.ends & ~y.ends) == 0;
        for (int j = 0; ok && j < 7; j++)
            ok = sub(x.ch[j], y.ch[j]);
        inc[k] = ok;
        return ok;
    }
    I guard(int k) {
        if (!k)
            return 0;
        Tree a = trees[1];
        a.ch[3] = guard(k - 1);
        Tree b = trees[1], c = b, d = c;
        d.ch[5] = 0;
        c.ch[3] = node(d);
        b.ch[4] = node(c);
        a.ch[6] = node(b);
        return node(a);
    }
    bool update(int k, int i) {
        I a = live[i], b = live[i + 1];
        auto [c, d] = transfer(k, G, a, b);
        if (c != a || d != b) {
            log.push_back({k, i, a, b});
            live[i] = c;
            live[i + 1] = d;
        }
        return c && d;
    }

    // Walk one projection backwards. Find relaxed predicates on its two
    // inputs that still force the requested conclusions c and d.
    Pair trim(int k, int p, I a, I b, I c, I d) {
        if (c == 1 && d == 1)
            return {1, 1};
        if (!a)
            return {0, 1};
        if (!b)
            return {1, 0};
        if (k == 0) {
            if (!sub(a, c) || !sub(b, d))
                throw logic_error("boundary");
            return {c, d};
        }
        Tree x = trees[1], y = trees[1];
        auto &u = trees[a], &v = trees[b], &l = trees[c], &r = trees[d];
        for (int j = 0; j <= 4; j++) {
            int t = g[p].end[j];
            if (t < 0)
                continue;
            int bit = 1 << j;
            int low = j ? (trees[v.ch[t]].ends & 1) : ((v.ends >> (t + 1)) & 1);
            int need = j ? (trees[r.ch[t]].ends & 1) : ((r.ends >> (t + 1)) & 1);
            if ((l.ends & bit) && need)
                continue;
            if (!(u.ends & bit))
                x.ends &= ~bit;
            else if (!low) {
                if (!j)
                    y.ends &= ~(1 << (t + 1));
                else {
                    Tree e = trees[1];
                    e.ends ^= 1;
                    y.ch[t] = node(e);
                }
            } else
                throw logic_error("term");
        }
        for (int s = 0; s < 7; s++)
            for (auto e : g[p].next[s]) {
                I t = e.t;
                auto [m, n] = trim(k - 1, e.q, u.ch[s], v.ch[t], l.ch[s], r.ch[t]);
                x.ch[s] = meet(x.ch[s], m);
                y.ch[t] = meet(y.ch[t], n);
            }
        return {node(x), node(y)};
    }

    void partitions(int target) {
        vector<I> need(live.size(), all);
        auto failed = find(live.begin(), live.end(), 0);
        need.at(failed - live.begin()) = 0;
        Partition p;
        vector<I> roots(live.size());
        auto include = [&](int i, I n) { roots[i] = p.refine(roots[i], p.shape(trees, n)); };
        int last = 0;
        for (auto it = log.rbegin(); it != log.rend(); it++) {
            auto [k, i, a, b] = *it;
            I c = need[i], d = need[i + 1];
            if (sub(a, c) && sub(b, d))
                continue;
            auto [x, y] = trim(k, G, a, b, c, d);
            if (!sub(a, x) || !sub(b, y))
                throw logic_error("unsound relaxation");
            include(i, x);
            include(i + 1, y);
            include(i, c);
            include(i + 1, d);
            last = max(last, i + 1);
            need[i] = x;
            need[i + 1] = y;
        }
        roots.resize(last + 1);
        p.emit(target, roots);
    }
};

void attempt(int target) {
    Trace z;
    const int tau = upper(target) + 1, steps = tau + 6;
    for (int i = 0; i <= steps; i++) {
        int j = 1;
        while (j <= target && i + upper(target - j) >= tau)
            j++;
        z.live.push_back(j <= target ? z.guard(j) : Trace::all);
    }
    // Increasing depth gradually avoids expanding an unrestricted middle.
    constexpr int depth = 16;
    for (int k = 5; k <= depth + target; k++) {
        auto cap = [&](int i) {
            return max(5, min(k, depth + max(i / 2 - 4, 0) - max(0, i - (tau - 5))));
        };
        for (int i = 0; i < steps; i++)
            if (!z.update(cap(i), i))
                return z.partitions(target);
        for (int i = steps - 1; i >= 0; i--)
            if (!z.update(cap(i), i))
                return z.partitions(target);
        if (z.visited > 500000)
            z.clear();
    }
    throw logic_error("incomplete exclusion");
}
} // namespace

int main(int argc, char **) try {
    if (argc != 1)
        throw invalid_argument("no arguments expected");
    init();
    for (int n = 4; n <= 7; n++)
        attempt(n);
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
