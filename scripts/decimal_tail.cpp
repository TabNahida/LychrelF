// Retain every possible prefix of opposite sums, shortening the common
// length when necessary. Store a range of growth counts for each prefix.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
constexpr char digits[] = "0123456789ABCDEFGHI";

void check(bool ok, const char *message) {
    if (!ok)
        throw runtime_error(message);
}

int number(const string &s, int limit) {
    size_t end = 0;
    int n = stoi(s, &end);
    check(end == s.size() && 0 < n && n <= limit, "argument out of range");
    return n;
}

struct Prefix {
    string q; // one byte per sum, outside first
    int least, most;
};

// The low addition has no unknown carry. On the high side a carry
// coming from the unobserved interior can be 0 or 1.
void extend(const Prefix &v, vector<Prefix> &dest, uint64_t &gains, uint64_t &matches) {
    int n = int(v.q.size()), c = 0;
    string low(n, 0), high(n + 1, 0);
    for (int i = 0; i < n; ++i) {
        int z = v.q[i] + c;
        c = z / 10;
        low[i] = char(z % 10);
    }
    for (int bit : {0, 1}) {
        c = bit;
        for (int i = n; i-- > 0;) {
            int z = v.q[i] + c;
            c = z / 10;
            high[i + 1] = char(z % 10);
        }
        high[0] = char(c);
        gains += c;
        auto &p = dest.emplace_back(low, v.least + c, v.most + c);
        bool equal = true;
        for (int i = 0; i < n; ++i) {
            char a = high[i + 1 - c];
            equal &= low[i] == a;
            p.q[i] += a;
        }
        matches += equal;
    }
}

void reduce(vector<Prefix> &v, size_t cap) {
    sort(v.begin(), v.end(), [](const Prefix &a, const Prefix &b) { return a.q < b.q; });
    // Truncation preserves the sort order, even if it introduces ties.
    for (;;) {
        size_t n = 0;
        for (auto &p : v) {
            if (n && v[n - 1].q == p.q) {
                auto &q = v[n - 1];
                q.least = min(q.least, p.least);
                q.most = max(q.most, p.most);
            } else {
                if (&v[n] != &p)
                    v[n] = move(p);
                ++n;
            }
        }
        v.resize(n);
        if (n <= cap)
            return;
        check(v.front().q.size() > 1, "no positive length fits the budget");
        for (auto &p : v)
            p.q.pop_back();
    }
}

void display(const vector<Prefix> &v) {
    for (const auto &p : v) {
        for (unsigned char a : p.q)
            cout << digits[a];
        cout << ' ' << p.least << ' ' << p.most << '\n';
    }
}
} // namespace

int main(int argc, char **argv) try {
    check(argc == 3, "expected a state budget and a step limit");
    int cap = number(argv[1], 2000000), limit = number(argv[2], 1000000);
    string q, junk;
    check(bool(cin >> q) && !(cin >> junk) && q.size() <= 10000, "expected one short sum word");
    for (char &x : q) {
        check('0' <= x && x <= 'I' && !(x > '9' && x < 'A'), "invalid sum");
        x = char(x <= '9' ? x - '0' : x - 'A' + 10);
    }
    check(q.front() != 0, "leading zero");
    vector<Prefix> states{{q, 0, 0}}, next;
    for (int t = 1; t <= limit; ++t) {
        next.clear();
        next.reserve(2 * states.size());
        uint64_t gains = 0, matches = 0;
        for (const auto &v : states)
            extend(v, next, gains, matches);
        reduce(next, cap);
        cout << t << ' ' << next.front().q.size() << ' ' << states.size() << ' ' << next.size()
             << ' ' << gains << ' ' << matches << '\n';
        // Return the last set for which all additions have been cleared.
        if (matches)
            break;
        states.swap(next);
    }
    cout << "prefixes\n";
    display(states);
    check(bool(cout), "output failed");
    return 0;
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
