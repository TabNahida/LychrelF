// Test all central replacements of length 0, 1 or 2 in prefixes of a
// decimal 53-step return. Read the seed on stdin. When a short middle
// leaves its prescribed exterior, restart with fewer fixed pairs. The
// final fallback uses the entire integer without any growth assumption.
#include "decimal_add.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using namespace std;
using orbit_digits::Byte;
constexpr int period = 53;

void require(bool ok, const char *message) {
    if (!ok)
        throw invalid_argument(message);
}

int arg(string_view text, int hi) {
    int x = 0;
    auto [p, ec] = from_chars(text.data(), text.data() + text.size(), x);
    require(ec == errc{} && p == text.data() + text.size() && x >= 0 && x <= hi, "argument");
    return x;
}

struct Cut {
    int a, b, growth;
};
struct Frame {
    vector<Byte> high, low;
    vector<Cut> edge;
};

struct Return {
    int depth;
    array<Frame, period> row;
    vector<Byte> u, v;
    decltype(orbit_digits::routine()) add;
    // -1 for a failed comparison, -2 if some prescribed exterior digit
    // changed and the comparison has to be repeated with a wider middle.
    static constexpr int no = -1, retry = -2;

    Return(int depth, const string &word, bool scalar)
        : depth(depth), add(orbit_digits::routine(scalar)) {
        int n = int(word.size());
        u.resize(n + period + 3);
        v.resize(u.size());
        for (int i = 0; i < n; ++i)
            u[i] = word[n - 1 - i] - '0';
        for (auto &f : row) {
            int e = add(u.data(), v.data(), n);
            f.high.resize(depth);
            f.low.resize(depth);
            f.edge.reserve(depth + 1);
            int a = 0, b = 0;
            f.edge.push_back({a, b, e});
            for (int j = 0; j < depth; j++) {
                f.high[j] = u[n - 1 - j];
                f.low[j] = u[j];
                int s = f.high[j] + f.low[j];
                a = 10 * a + s - (e ? 10 : 1) * v[n + e - 1 - j];
                require((s + b) % 10 == v[j], "low position");
                b = (s + b) / 10;
                require(-1 <= a && a < (e ? 10 : 1), "high offset");
                f.edge.push_back({a, b, e});
            }
            n += e;
            u.swap(v);
        }
        for (int j = 0; j < depth; j++)
            require(row[0].high[j] == u[n - 1 - j] && row[0].low[j] == u[j], "no return at depth");
    }

    int test(int d, int phase, int m, int q, int keep, string &middle) {
        const auto &source = row[phase];
        int outside = d - keep, w = 2 * outside + m;
        for (int i = 0; i < outside; ++i) {
            u[i] = source.low[keep + i];
            u[w - 1 - i] = source.high[keep + i];
        }
        if (m == 1)
            u[outside] = q;
        if (m == 2) {
            u[outside] = min(9, q);
            u[outside + 1] = q - u[outside];
        }
        int step = phase;
        for (int j = 0; j < period; ++j) {
            int c = add(u.data(), v.data(), w);
            if (keep) {
                const auto &p = row[step].edge[keep];
                if (p.b) {
                    int i = 0;
                    while (i < w && v[i] == 9)
                        v[i++] = 0;
                    if (i < w)
                        ++v[i];
                    else
                        ++c;
                }
                c += p.a;
                if (c < 0 || c >= (p.growth ? 10 : 1))
                    return retry;
                if (p.growth)
                    v[w++] = c;
            } else {
                w += c;
            }
            u.swap(v);
            if (++step == period)
                step = 0;
        }
        bool same = true;
        for (int i = 0; i < outside; i++) {
            int a = u[w - 1 - i] - source.high[keep + i];
            int b = u[i] - source.low[keep + i];
            if (a + b != 0)
                return no;
            same &= (a == 0);
        }
        middle.clear();
        for (int i = w - outside; i > outside; --i)
            middle += char('0' + u[i - 1]);
        return same;
    }

    void run(int lo, int hi, bool whole) {
        for (int m = lo; m <= hi; m++) {
            long long samples = 0, matches = 0, digits = 0;
            int count = m == 0 ? 1 : m == 1 ? 10 : 19;
            string middle;
            for (int d = 1; d <= depth; d++) {
                for (int phase = 0; phase < period; phase++)
                    for (int q = 0; q < count; q++) {
                        int margin = whole ? d : 0, flag;
                        while ((flag = test(d, phase, m, q, d - margin, middle)) == retry) {
                            require(margin < d, "full-word fallback");
                            margin = min(d, max(16, margin * 2));
                        }
                        ++samples;
                        if (flag == no)
                            continue;
                        cout << "F " << d << " " << phase << " " << m << " " << q << " " << flag
                             << " " << (middle.empty() ? "-" : middle) << "\n";
                        ++matches;
                        digits += flag;
                    }
                if (d % 5000 == 0)
                    cerr << d << " " << m << " " << samples << " " << matches << " " << digits
                         << "\n";
            }
            cout << "D " << m << " " << samples << " " << matches << " " << digits << "\n";
        }
    }
};
} // namespace

int main(int argc, char **argv) try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    bool whole = argc == 5 && string(argv[4]) == "--whole";
    require(argc == 4 || whole,
            "usage: decimal_splices DEPTH MIN_MIDDLE MAX_MIDDLE [--whole] < seed");
    int n = arg(argv[1], 1000000), lo = arg(argv[2], 2), hi = arg(argv[3], 2);
    string x, extra;
    require(n >= 1 && lo <= hi && (cin >> x) && !(cin >> extra) && x.size() >= 2u * n &&
                x.size() <= 2000001 && x[0] != '0' &&
                x.find_first_not_of("0123456789") == string::npos,
            "seed");
    Return(n, x, whole).run(lo, hi, whole);
    if (!cout)
        throw runtime_error("write");
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
