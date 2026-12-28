// For each target N, count the positive y with T(y)=N which have
// at least one predecessor. A y reached from two widths counts once.
// Output per input: same, shorter, both, union at y widths n and n-1,
// where n is the width of N. The first three columns concern x -> y.
#include <gmpxx.h>
#include <array>
#include <compare>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
struct Counts {
    mpz_class same = 0, shorter = 0, both = 0;
    void print() const {
        if (same < both || shorter < both)
            throw logic_error("inconsistent counts");
        cout << same << ' ' << shorter << ' ' << both << ' ' << same + shorter - both;
    }
};
struct Arc {
    int digit, to, sum;
};

// State 2*H+C (outgoing high carry, incoming low carry).
template <class F> void incoming(int state, int low, int least, F each) {
    if (state == 4 || low < 0 || low > 9)
        return;
    for (int c = 0; c < 2; c++) {
        int sum = low + 10 * c - (state % 2);
        if (sum < least || sum > 18)
            continue;
        for (int h = 0; h < 2; h++) {
            int x = sum + h - 10 * (state / 2);
            if (x >= 0 && x <= 9)
                each(Arc{x, 2 * h + c, sum});
        }
    }
}
Arc fixed(int state, int high, int low, int least) {
    Arc out{-1, 4, -1};
    incoming(state, low, least, [&](Arc edge) {
        if (edge.digit != high)
            return;
        if (out.to != 4)
            throw logic_error("ambiguous fixed column");
        out = edge;
    });
    return out;
}
int center(int state, int digit, int least = 0) {
    if (state == 4 || digit < 0 || digit > 9)
        return -1;
    int z = digit + 10 * (state / 2) - (state % 2);
    return z >= 2 * least && z <= 18 && z % 2 == 0 ? z / 2 : -1;
}

struct Profile {
    vector<int> q;
    int mid = -1;
    // Recover the unique sequence of sums for a specified width.
    bool read(const string &s, int extra) {
        int n = int(s.size()) - extra;
        if (!n || (extra && s.front() != '1'))
            return false;
        int state = extra ? 2 : 0;
        for (int i = 0; i < n / 2; i++) {
            auto e = fixed(state, s[i + extra] - '0', s[s.size() - i - 1] - '0', i == 0);
            if (e.to == 4)
                return false;
            q.push_back(e.sum);
            state = e.to;
        }
        if (n % 2) {
            mid = center(state, s[extra + n / 2] - '0', n == 1);
            return mid >= 0;
        }
        return state == 0 || state == 3;
    }
    bool end(int state) const {
        return mid < 0 ? state == 0 || state == 3 : center(state, mid, q.empty()) >= 0;
    }

    mpz_class countSame() const {
        array<mpz_class, 4> r{1, 0, 0, 0};
        for (size_t i = 0; i < q.size(); i++) {
            array<mpz_class, 4> next{};
            for (int state = 0; state < 4; state++)
                if (r[state] != 0)
                    for (int b = 0; b < 10; b++)
                        incoming(state, b, i == 0, [&](Arc e) {
                            if (e.digit + b == q[i])
                                next[e.to] += r[state];
                        });
            r.swap(next);
        }
        mpz_class total;
        for (int j = 0; j < 4; j++)
            if (end(j))
                total += r[j];
        return total;
    }

    // Shorter paths expose the next high digit. Follow the only possible
    // same-width path for the same y alongside it, or 4 if it has died.
    struct Key {
        int high, shortState, sameState;
        auto operator<=>(const Key &) const = default;
    };
    Counts run() const {
        Counts counts;
        counts.same = countSame();
        if (q.empty() || q.front() > 10)
            return counts;
        map<Key, mpz_class> states;
        states[{1, 2, 0}] = 1;
        for (size_t i = 0; i < q.size(); i++) {
            map<Key, mpz_class> next;
            for (const auto &[k, m] : states) {
                int b = q[i] - k.high;
                if (b < 0 || b > 9)
                    continue;
                int same = fixed(k.sameState, k.high, b, i == 0).to;
                if (mid < 0 && i + 1 == q.size()) {
                    if (center(k.shortState, b, i == 0) >= 0) {
                        counts.shorter += m;
                        if (end(same))
                            counts.both += m;
                    }
                } else {
                    incoming(k.shortState, b, i == 0,
                             [&](Arc e) { next[{e.digit, e.to, same}] += m; });
                }
            }
            states.swap(next);
            if (states.empty())
                break;
        }
        if (mid >= 0) {
            for (const auto &[k, m] : states)
                if (k.high == mid && (k.shortState == 0 || k.shortState == 3)) {
                    counts.shorter += m;
                    if (end(k.sameState))
                        counts.both += m;
                }
        }
        return counts;
    }
};
} // namespace
int main() try {
    string w;
    while (cin >> w) {
        if (w.empty() || w.front() == '0' || w.find_first_not_of("0123456789") != string::npos ||
            w.size() > 10000000)
            throw invalid_argument(
                "positive decimal target of at most ten million digits required");
        for (int i : {0, 1}) {
            Profile p;
            (p.read(w, i) ? p.run() : Counts{}).print();
            cout << (i ? '\n' : ' ');
        }
    }
    cout.flush();
    if (!cout || cin.bad() || !cin.eof())
        throw runtime_error("I/O error");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
