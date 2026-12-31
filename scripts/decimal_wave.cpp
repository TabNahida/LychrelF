// One interval in the eight-phase decimal construction. The Python
// verifier checks the column equations, repeats every transition with
// ordinary decimal blocks, and verifies the two-sum interface.
#include "decimal_frontier.hpp"
#include <array>
#include <iostream>
#include <string>

namespace {
using namespace std;
using namespace guard_frontier;
constexpr string_view alphabet = "0123456789ABCDEFGHI";
constexpr int period = 64, start = 53;
constexpr int cap = 6144;
using Phases = array<string, 8>;

int decode(char c) {
    auto i = alphabet.find(c);
    if (i == string_view::npos)
        throw invalid_argument("invalid opposite sum");
    return int(i);
}

int get(const Phases &rows, int p, int i) {
    if (i < 0)
        throw invalid_argument("negative index");
    return decode(rows[p][i < start ? i : start + (i - start) % period]);
}

void verify(const Phases &rows, int phase, int depth, int steps, int count) {
    if (phase < 0 || phase >= 8 || depth < 1 || depth > 10000 || steps < 1 || steps > 2000 ||
        count < 0 || count > cap)
        throw invalid_argument("invalid interval");
    Frontier f(depth, cap);
    if (count) {
        f.tails.clear();
        f.len = 2;
        while (count--) {
            string s;
            if (!(cin >> s) || s.size() != 2)
                throw invalid_argument("invalid interface");
            f.tails.push_back(U(decode(s.front())) + 32 * U(decode(s.back())));
        }
    }
    for (int t = 0;; ++t) {
        int p = (phase + t) % 8;
        auto q = [&](int i) { return get(rows, p, i); };
        reference(f, q);
        if (t == steps)
            break;
        if (!f.update(q, p % 2, 1))
            throw runtime_error("lost the last protected pair");
    }
    cout << f.m << ' ' << f.len << ' ' << f.tails.size() << ' ' << f.work << ' ' << f.layers
         << '\n';
    for (auto v : f.tails) {
        for (int j = 0; j < f.len; ++j) {
            if ((v & 31) > 18)
                throw runtime_error("invalid stored sum");
            cout << alphabet[v & 31];
            v >>= 5;
        }
        cout << '\n';
    }
    if (!cout)
        throw runtime_error("output error");
}
} // namespace

int main() try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    Phases rows;
    for (auto &s : rows) {
        if (!(cin >> s) || s.size() != start + period)
            throw invalid_argument("expected eight rows");
        for (char c : s)
            decode(c);
    }
    int phase, depth, steps, count;
    if (!(cin >> phase >> depth >> steps >> count))
        throw invalid_argument("missing interval");
    verify(rows, phase, depth, steps, count);
    cin >> ws;
    if (!cin.eof() || !cout.flush())
        throw invalid_argument("trailing data or output error");
} catch (const exception &err) {
    cerr << err.what() << '\n';
    return 1;
}
