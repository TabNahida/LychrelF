// Reverse-and-add in a fixed decimal cut with complementary outside digits.
// The input selects a finite partition of possible cores. Every score printed
// here is checked by decimal_lifetime.py with ordinary integer arithmetic.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using std::string;
using std::vector;
constexpr int limit = 26; // indices of the auxiliary minimum-width bounds
constexpr int max_depth = 15;
constexpr int max_steps = 160;
constexpr int missing = -1000000;
constexpr char alphabet[] = "0123456789ABCDEFGHI";
using Scores = std::array<int, limit + 1>;
using Sums = vector<int>;
const Sums signature{14, 14, 9, 9, 4, 12, 14, 13};

void require(bool ok, const char *message) {
    if (!ok)
        throw std::runtime_error(message);
}

string spell(const Sums &q) {
    string s;
    for (int x : q)
        s += alphabet[x];
    return s;
}

struct Node;
struct Arc {
    Node *dest;
    int loss;
};

struct Node {
    Sums prefix;
    vector<Node> child;
    Scores score{};
    vector<Arc> arcs;
    int fee{};
    int depth() const { return int(prefix.size()); }

    void split() {
        if (!child.empty())
            return;
        require(depth() < max_depth, "tree too deep");
        for (int j = depth() ? 0 : 10; j <= 18; j++) {
            auto &n = child.emplace_back();
            n.prefix = prefix;
            n.prefix.push_back(j);
        }
    }
    Node &follow(int x) {
        int first = depth() ? 0 : 10;
        require(first <= x && x <= 18 && !child.empty(), "bad sum");
        return child[x - first];
    }
    Node &lookup(const Sums &d) {
        Node *ptr = this;
        for (int x : d) {
            if (ptr->child.empty())
                break;
            ptr = &ptr->follow(x);
        }
        return *ptr;
    }
    void reduce() {
        for (auto &branch : child)
            for (int u = 0; u <= limit; u++)
                score[u] = std::max(score[u], branch.score[u]);
    }
    bool relax(int period) {
        bool changed = false;
        for (auto [dest, loss] : arcs)
            for (int u = 0; u <= limit; u++) {
                int next = std::min(limit, std::max(u, 2 * depth()) - loss);
                int bound = fee - period * loss + dest->score[next];
                if (score[u] < bound) {
                    score[u] = bound;
                    changed = true;
                }
            }
        return changed;
    }
};

struct Solver {
    int period, bonus, weight;
    string growth, carry;
    vector<Node> roots;
    vector<vector<Node *>> leaves, inside;

    Solver(int p, int extra)
        : period(p), bonus(extra), weight(p == 11 ? 4 : 1),
          growth(p == 11 ? "00001110001" : "000100010001"),
          carry(p == 11 ? "00111010011" : "001010110101"), roots(p), leaves(p), inside(p) {}

    int next(int i) const { return (i + 1) % period; }
    int gain(int i) const { return growth[i] - '0'; }
    bool flip(int i) const { return carry[i] != carry[next(i)]; }

    void read() {
        for (auto &root : roots)
            root.split();
        int i;
        string s;
        while (std::cin >> i) {
            require(0 <= i && i < period && bool(std::cin >> s), "bad tree record");
            Node *x = &roots[i];
            for (char c : s) {
                auto a = string(alphabet).find(c);
                require(a <= 18, "bad letter");
                x = &x->follow(int(a));
                x->split();
            }
        }
        require(std::cin.eof(), "bad input");
    }

    // No unknown columns remain. Use both halves of the symmetric sum word.
    // Return the exact accumulated score including the last valid addition.
    int play(int i, const Sums &q, int middle) const {
        constexpr int room = 2 * max_depth + max_steps + 3;
        std::array<int, room> a{}, digit{};
        int k = int(q.size()), m = 2 * k + (middle >= 0);
        for (int j = 0; j < k; j++)
            a[j] = a[m - 1 - j] = q[j];
        if (middle >= 0)
            a[k] = 2 * middle;
        int earned = 0;
        for (int t = 0; t < max_steps; t++) {
            if (!m || a[0] < 10)
                return earned;
            earned += weight;
            if (!i && (m < 16 || !std::equal(signature.begin(), signature.end(), a.begin())))
                earned += bonus;
            int h = 0;
            for (int j = 0; j < m; j++) {
                int v = a[j] + h;
                digit[j] = v % 10;
                h = v / 10;
            }
            require(h == 1, "normalization");
            if (gain(i))
                digit[m++] = 0;
            for (int j = 0; j < m; j++) {
                int v = digit[j] + digit[m - 1 - j];
                a[j] = flip(i) ? 18 - v : v;
            }
            int r = 0;
            while (r < m && a[r] == 9)
                ++r;
            if (r == m)
                return earned;
            m -= 2 * r;
            for (int j = 0; j < m; j++)
                a[j] = a[j + r];
            i = next(i);
        }
        throw std::runtime_error("short-word check exceeded its budget");
    }

    // One possible high incoming carry. Bits run from the two ends in
    // opposite orders. The new leading zero shifts the high side at a gain.
    template <class Visit> void advance(int i, const Sums &q, Visit visit) const {
        int k = int(q.size()), c = 0;
        Sums lo(k), hi(k + 1);
        for (int j = 0; j < k; j++) {
            int v = q[j] + c;
            lo[j] = v % 10;
            c = v / 10;
        }
        for (int h0 : {0, 1}) {
            int h = h0;
            for (int j = k; j-- > 0;) {
                int v = q[j] + h;
                hi[j + gain(i)] = v % 10;
                h = v / 10;
            }
            Sums out;
            for (int j = 0; j < k; j++) {
                int v = lo[j] + hi[j];
                if (flip(i))
                    v = 18 - v;
                if (!out.empty() || v != 9)
                    out.push_back(v);
            }
            if (out.empty() || out.front() > 9)
                visit(out, 2 * (k - int(out.size())) - gain(i));
        }
    }

    void prepare(Node &node, int i) {
        auto &q = node.prefix;
        int k = node.depth();
        node.score.fill(missing);
        if (!node.child.empty()) {
            for (auto &x : node.child)
                prepare(x, i);
            inside[i].push_back(&node);
            for (int z = -1; z <= 9; z++) {
                if (!k && z >= 0 && z < 5)
                    continue;
                int value = play(i, q, z);
                for (int u = 0; u <= limit; u++)
                    node.score[u] =
                        std::max(node.score[u], value - period * std::max(u, 2 * k + (z >= 0)));
            }
            node.reduce();
            return;
        }
        leaves[i].push_back(&node);
        node.fee = weight;
        if (!i && (k < 8 || !std::equal(signature.begin(), signature.end(), q.begin())))
            node.fee += bonus;
        for (int u = 0; u <= limit; u++)
            node.score[u] = node.fee - period * std::max(2 * k, u);
        advance(i, q, [&](const Sums &d, int loss) {
            node.arcs.push_back({&roots[next(i)].lookup(d), loss});
        });
    }

    void solve() {
        for (int i = 0; i < period; i++)
            prepare(roots[i], i);
        for (int pass = 0; pass < 200; pass++) {
            bool changed = false;
            for (int i = period; i-- > 0;) {
                for (auto x : leaves[i])
                    changed |= x->relax(period);
                for (auto x : inside[i])
                    x->reduce();
            }
            if (!changed)
                return;
        }
        throw std::runtime_error("partition has not proved the requested slope");
    }

    // Incoming excess indexed by the starting phase. If a step removes
    // at least l digits, its charge minus the drop in width is at most
    // fee - period*l. A transition to an internal node permits every
    // extension of its known prefix. Unreachable entries stay at missing.
    void incoming() {
        for (int i = 0; i < period; i++) {
            for (auto *z : leaves[i])
                z->score.fill(missing);
            for (auto *z : inside[i])
                z->score.fill(missing);
            roots[i].score[i] = 0;
        }
        for (int pass = 0; pass < 200; ++pass) {
            bool changed = false;
            auto transfer = [&](const Node *src, Node *dst, int delta) {
                for (int s = 0; s < period; s++) {
                    int v = src->score[s];
                    if (v > missing && dst->score[s] < v + delta) {
                        dst->score[s] = v + delta;
                        changed = true;
                    }
                }
            };
            for (int i = 0; i < period; i++) {
                // 'inside' is postorder, so distribute from the top down.
                for (auto j = inside[i].rbegin(); j != inside[i].rend(); ++j)
                    for (auto &child : (*j)->child)
                        transfer(*j, &child, 0);
                for (auto *z : leaves[i])
                    for (auto [dest, loss] : z->arcs)
                        transfer(z, dest, z->fee - period * loss);
            }
            if (!changed) {
                for (int i = 0; i < period; i++)
                    for (auto z : leaves[i]) {
                        std::cout << i << " " << spell(z->prefix);
                        for (int j = 0; j < period; j++)
                            std::cout << " " << z->score[j];
                        std::cout << "\n";
                    }
                return;
            }
        }
        throw std::runtime_error("incoming iteration limit");
    }

    // Optional finite search. Reject a prefix only if every possible next
    // prefix already violates a certified bound or cannot take another step.
    bool possible(int i, const Sums &q, int m, int steps, int budget) {
        if (steps <= 0)
            return true;
        if (m <= 0 || weight * steps - period * m > roots[i].lookup(q).score[std::min(m, limit)])
            return false;
        if (!budget || q.empty() || steps == 1)
            return true;
        bool ok = false;
        advance(i, q, [&](const Sums &d, int loss) {
            if (!ok)
                ok = possible(next(i), d, m - loss, steps - 1, budget - 1);
        });
        return ok;
    }
    void scan(int i, Sums &q, int m, int steps) {
        if (!possible(i, q, m, steps, 12))
            return;
        if (2 * int(q.size()) >= m - 1) {
            for (int z = m % 2 ? 0 : -1; z <= (m % 2 ? 9 : -1); z++)
                if (play(i, q, z) >= weight * steps)
                    std::cout << i << " " << spell(q) << " " << z << "\n";
            return;
        }
        for (int x = q.empty() ? 10 : 0; x <= 18; x++) {
            q.push_back(x);
            scan(i, q, m, steps);
            q.pop_back();
        }
    }
    void print() const {
        for (int i = 0; i < period; i++)
            for (auto x : leaves[i]) {
                std::cout << i << " " << spell(x->prefix);
                for (int a : x->score)
                    std::cout << " " << a;
                std::cout << "\n";
            }
    }
};
} // namespace

int main(int argc, char **argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    require(3 <= argc && argc <= 5, "decimal_lifetime PERIOD BONUS [WIDTH ROUNDS | incoming]");
    int p = std::stoi(argv[1]), extra = std::stoi(argv[2]);
    require((p == 11 || p == 12) && ((extra == 11 && p == 11) || extra == 0), "unknown case");
    Solver solver(p, extra);
    solver.read();
    solver.solve();
    if (argc == 3)
        solver.print();
    else if (argc == 4) {
        require(string(argv[3]) == "incoming", "invalid potential request");
        solver.incoming();
    } else {
        int m = std::stoi(argv[3]), rounds = std::stoi(argv[4]);
        require(extra == 0 && m >= 2 && m <= 30 && rounds >= 1 && rounds <= 12, "bad query");
        Sums q;
        for (int i = 0; i < p; i++)
            solver.scan(i, q, m, rounds * p);
    }
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
