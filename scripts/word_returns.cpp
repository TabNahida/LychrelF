// The remaining growth-three and growth-four searches for short
// returns with any number of repeating blocks. See docs/word-returns.md.
#include "return_cuts.hpp"
#include <set>

namespace {
using namespace std;
using namespace lychrel::returns;
using Keys = set<Key>;

void require(bool ok, const string &message) {
    if (!ok)
        throw runtime_error(message);
}

// In a single repeated triple let m be the digit on the reflection
// axis and D the sum of all three digits. Enumerate a complete circuit
// of ordinary column carries at each phase. j counts from the low end.
Key raw(const Inward &in, int D, int m, int j) {
    const int b = in.b;
    int initial = D, start = m, axis = j;
    Key key = 0;
    for (int i = 0; i < in.p; i++) {
        int sum[3], next[3], c[4];
        for (int k = 0; k < 3; k++)
            sum[k] = k == j ? 2 * m : D - m;
        // One pass settles the cyclic bit because at least one sum
        // differs from b-1. Run the settled pass explicitly.
        int carry = 0;
        for (int u : sum)
            carry = (u + carry) / b;
        c[0] = carry;
        for (int k = 0; k < 3; k++) {
            next[k] = (sum[k] + c[k]) % b;
            c[k + 1] = (sum[k] + c[k]) / b;
        }
        require(c[0] == c[3], "unsettled carry");
        int high = 2 * j % 3;
        if (in.index[i] < 0)
            key |= in.plain(i, c[0], c[high + 1]);
        else {
            // The stored offset concerns the preceding high column.
            int h = (high + 1) % 3;
            int z = sum[h] - b * c[h + 1];
            key |= in.slot(in.index[i], z + c[0], 1 << c[0]);
            j = (j + 2) % 3;
        }
        D = next[0] + next[1] + next[2];
        m = next[j];
    }
    return D == initial && m == start && axis == j ? key : 0;
}

Keys all_triples(const Inward &in) {
    Keys out;
    for (int m = 0; m <= in.n; m++) {
        // Only one alignment and orientation are needed for rejection.
        if (!raw(in, in.n, m, 0))
            continue;
        for (int j = 0; j < 3; j++) {
            out.insert(raw(in, in.n, m, j));
            out.insert(raw(in, 2 * in.n, in.n - m, j));
        }
    }
    require(!out.count(0), "failed rotation or complement");
    return out;
}

// Independent construction. Normalize each triple to digit sum n by
// complementing when necessary. Enumerate affine branches in time and
// solve for the only possible starting digit before testing the branch.
Keys affine(const Layout &layout, const string &bits) {
    const int n = layout.n, b = n + 1, p = layout.p;
    Keys out;
    for (int mask = 0; mask < 1 << p; mask++) {
        if ((p - popcount(unsigned(mask))) % 2)
            continue;
        int a = 1, d = 0;
        for (int i = 0; i < p; i++) {
            bool large = mask >> i & 1;
            if (bits[i] == '0') {
                a *= large ? 2 : -2;
                d = large ? 2 * d - b : n - 2 * d;
            } else if (large) {
                a = -a;
                d = n - d;
            }
        }
        if (d % (1 - a))
            continue;
        int value = d / (1 - a);
        if (value < 0 || value > n)
            continue;
        for (int alignment = 0; alignment < 3; alignment++)
            for (int inv = 0; inv < 2; inv++) {
                int m = value, j = alignment, flip = inv;
                Key key = 0;
                for (int i = 0; i < p; i++) {
                    int large = mask >> i & 1;
                    if (large != (2 * m >= b)) {
                        key = 0;
                        break;
                    }
                    // In normalized digits only the axis can produce a carry.
                    int c = (j == 2 && large) ^ flip;
                    if (bits[i] == '0') {
                        int h = (j == 0 && large) ^ flip;
                        key |= layout.plain(i, c, h);
                        m = large ? 2 * m - b : n - 2 * m;
                    } else {
                        int z = j == 2 ? 2 * m - b * large : n - m;
                        if (flip)
                            z = n - 1 - z;
                        key |= layout.slot(layout.index[i], z + c, 1 << c);
                        if (large)
                            m = n - m;
                        j = (j + 2) % 3;
                    }
                    if (!large)
                        flip ^= 1;
                }
                if (!key)
                    continue;
                require(m == value && j == alignment && flip == inv, "failed affine closure");
                out.insert(key);
            }
    }
    return out;
}

struct WordSearch {
    string bits;
    Inward in;
    Outward out;
    Side left, right;
    explicit WordSearch(string s) : bits(s), in(s), out(s) {}

    // A tree gives an immediate negative answer. A merge (even an
    // acyclic one) and a size cutoff both trigger the full second test.
    vector<Key> images(Key state, bool first, bool audit) {
        vector<Key> result;
        for (auto e : in.edges(state, first, audit))
            result.push_back(e.to);
        sort(result.begin(), result.end());
        result.erase(unique(result.begin(), result.end()), result.end());
        return result;
    }

    bool step(Id i) {
        Key state = i == none ? 0 : left.keys[i];
        auto targets = images(state, i == none, false);
        require(targets == images(state, i == none, true), "inward solvers disagree");
        for (auto k : targets)
            if (left.add(k, i) == none)
                return false;
        return true;
    }
    bool tree() {
        left.clear(0);
        if (!step(none))
            return false;
        for (Id i = 0; i < left.keys.size(); i++) {
            if (left.keys.size() > 5000 || !step(i))
                return false;
        }
        return true;
    }

    void exclude(const Keys &targets, bool audit) {
        left.clear(in.choices);
        right.clear(in.choices);
        for (auto e : in.edges(0, true, audit))
            left.add(e.to, none);
        for (auto tail : targets) {
            require(left.match(tail, false) == none, "one-pair witness");
            right.add(tail, none);
        }
        while (left.pending() && right.pending()) {
            bool forward = (audit ? 2 : 3) * left.head <= right.head;
            Side &q = forward ? left : right;
            for (Id end = q.keys.size(); q.head < end;) {
                require(left.keys.size() + right.keys.size() < 5000000,
                        "incomplete at base " + to_string(in.b) + " " + bits);
                Id i = q.head++;
                if (forward) {
                    for (auto e : in.edges(q.keys[i], false, audit))
                        if (left.add(e.to, i) != none)
                            require(right.match(e.to, true) == none, "meet from outside");
                } else {
                    for (auto k : out.edges(q.keys[i], audit))
                        if (right.add(k, i) != none)
                            require(left.match(k, false) == none, "meet from inside");
                }
            }
        }
    }
    void run(int lo, int hi) {
        long long trees = 0, visits = 0, extra = 0, back = 0, keys = 0, unresolved = 0;
        for (int b = lo; b <= hi; b++) {
            in.radix(b);
            if (tree()) {
                ++trees;
                visits += left.keys.size();
                continue;
            }
            // The non-tree reduction is only invoked at prime periods
            // with growth three, when the square of 2^p-1 does not divide n.
            int m = (1 << in.p) - 1;
            require((in.p == 5 || in.p == 7) && in.g == 3 && in.n % (m * m) != 0,
                    "no reduction at base " + to_string(b) + " " + bits);
            Keys predicted = affine(in, bits);
            require(predicted == all_triples(in), "triple mismatch");
            keys += predicted.size();
            ++unresolved;
            if (predicted.empty())
                continue;
            out.radix(b);
            exclude(predicted, false);
            extra += left.head + right.head;
            exclude(predicted, true);
            back += left.head + right.head;
        }
        cout << bits << " " << lo << " " << hi << " " << trees << " " << visits << " " << unresolved
             << " " << keys << " " << extra << " " << back << endl;
    }
};
} // namespace
int main() try {
    int lo, hi;
    string bits;
    while (cin >> bits >> lo >> hi) {
        require(3 <= lo && lo <= hi && hi <= 1000001 && bits.size() <= 7, "range");
        WordSearch(bits).run(lo, hi);
    }
    if (!cin.eof())
        throw runtime_error("input");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
