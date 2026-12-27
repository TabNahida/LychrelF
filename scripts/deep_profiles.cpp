// Five inverse additions with growth 10101. Each layer is a DAG of
// possible opposite sums, with one last node for the center.
// A failed budget is an error; every word found is checked in Python.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using namespace std;
using U = uint64_t;
using I = int64_t;
using Row = vector<pair<int, int>>;
struct Hash {
    size_t operator()(const Row &v) const {
        U h = v.size();
        for (auto [q, u] : v)
            h = (h ^ ((U(q) << 32) | u)) * 0xc6a4a7935bd1e995ULL;
        return h ^ (h >> 32);
    }
};
struct Profiles {
    int b, w, s, root = 0;
    vector<Row> rows = {{}};
    unordered_map<Row, int, Hash> nodes;
    unordered_map<U, int> memo;
    int id(Row &r) {
        if (r.empty())
            return 0;
        sort(r.begin(), r.end());
        r.erase(unique(r.begin(), r.end()), r.end());
        auto [it, ok] = nodes.emplace(r, int(rows.size()));
        if (ok)
            rows.push_back(move(r));
        return it->second;
    }

    // The first layer is a literal numeral. The two carries at
    // a pair are uniquely determined by the high and low digits.
    Profiles(int base, const vector<int> &x) : b(base), w(int(x.size()) - 1), s(b) {
        if (x.front() != 1)
            return;
        int h = 1, c = 0;
        vector<int> qs;
        for (int i = 0; i < w / 2; i++) {
            int v = x[w - i] - c;
            int t = x[i + 1] + b * h - v;
            if (t < 0 || t % b > 1 || t / b > 1)
                return;
            c = t / b;
            h = t % b;
            int q = v + b * c;
            if (q < int(i == 0) || q > 2 * b - 2)
                return;
            qs.push_back(q);
        }
        int d = b;
        if (w % 2) {
            d = x[1 + w / 2] + b * h - c;
            if (d < 0 || d > 2 * b - 2 || d % 2)
                return;
            d /= 2;
        } else if (h != c)
            return;
        rows.push_back({{d, 0}});
        root = 1;
        for (auto it = qs.rbegin(); it != qs.rend(); it++) {
            rows.push_back({{*it, root}});
            root++;
        }
    }
    // The unprocessed input has n digits. Its value plus its fixed
    // reversal plus a*b^n+c equals the unprocessed output. The scale
    // is b for a growing step, 1 otherwise. A zero child is terminal.
    int expand(const Profiles &y, int k, int a, int c, int n) {
        if (memo.size() >= 3000000)
            throw length_error("profile limit");
        U key = (U(k) << 32) | unsigned((a + 1) * 2 + c);
        auto it = memo.find(key);
        if (it != memo.end())
            return it->second;
        Row out;
        for (auto [t, v] : y.rows[k]) {
            if (!n) {
                // The empty word is marked by b in a terminal node.
                if ((s == 1 && a + c == 0 && t == b) || (s == b && t == a + c))
                    out.push_back({b, 0});
            } else if (n == 1) {
                for (int f = 0; f < 1 + (s > 1); f++) {
                    int z = s == 1 ? t - a * b - c : t - a - c + (b - 1) * f;
                    if (z < 0 || z > 2 * b - 2 || z % 2)
                        continue;
                    int top = (z + c) / b;
                    if (top + a < 0 || top + a >= s || (s == b && top != f))
                        continue;
                    out.push_back({z / 2, 0});
                }
            } else
                for (int C = 0; C < 2; C++) {
                    // At most one integer q can satisfy
                    // -1 <= (s+1)*q - m <= s-1 at this low carry C.
                    I m = I(s) * (t - c + b * C) - I(b) * a;
                    int q = (m + s - 1) / (s + 1);
                    int l = q + c - b * C, h = t - l;
                    I aa = I(q) + I(b) * a - I(s) * h;
                    if (aa < -1 || aa >= s || l < 0 || l >= b || h < 0 || h >= b ||
                        q < int(n == w) || q > 2 * b - 2)
                        continue;
                    if (n == w && s == b && h != 1)
                        continue;
                    int u = expand(y, v, int(aa), C, n - 2);
                    if (u)
                        out.push_back({q, u});
                }
        }
        int u = id(out);
        memo.emplace(key, u);
        return u;
    }
    Profiles(const Profiles &y, int growth) : b(y.b), w(y.w - growth), s(growth ? b : 1) {
        if (y.root)
            root = expand(y, y.root, 0, 0, w);
        decltype(nodes)().swap(nodes);
        decltype(memo)().swap(memo);
    }
    void emit() const {
        if (!root)
            throw runtime_error("no profile");
        vector<int> low;
        for (int v = root; v;) {
            auto [q, next] = rows[v].front();
            if (!next) {
                if (q != b)
                    cout << q << " ";
                break;
            }
            int high = max(int(low.empty()), q + 1 - b);
            cout << high << " ";
            low.push_back(q - high);
            v = next;
        }
        for (auto i = low.rbegin(); i != low.rend(); ++i)
            cout << *i << " ";
        cout << "\n";
    }
};
} // namespace
int main() try {
    int b, n;
    while (cin >> b) {
        if (!(cin >> n) || n < 8 || n > 6500 || b < 3 || b > 1000000)
            throw invalid_argument("base or length");
        vector<int> x(n);
        for (int &v : x)
            if (!(cin >> v) || v < 0 || v >= b)
                throw invalid_argument("digit");
        Profiles p(b, x);
        for (int growth : {0, 1, 0, 1})
            p = Profiles(p, growth);
        p.emit();
    }
    if (!cin.eof())
        throw invalid_argument("malformed job");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
