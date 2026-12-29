// Test all central replacements of up to ten digits in prefixes of a
// decimal 53-step return. Read the seed on stdin. When a short middle
// leaves its prescribed exterior, restart with fewer fixed pairs. The
// final fallback uses the entire integer without any growth assumption.
#include "decimal_add.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <fstream>
#include <iostream>
#include <tuple>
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

// From outside in, pair sums have radix 19. A central digit has radix 10.
int choices(int m) {
    int n = m % 2 ? 10 : 1;
    for (int i = 0; i < m / 2; ++i)
        n *= 19;
    return n;
}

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
        u.resize(n + 3 * period + 11);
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

    int test(int d, int phase, int m, int q, int keep, string &middle, const string *given) {
        const auto &source = row[phase];
        int outside = d - keep, w = 2 * outside + m;
        for (int i = 0; i < outside; ++i) {
            u[i] = source.low[keep + i];
            u[w - 1 - i] = source.high[keep + i];
        }
        if (given) {
            require(int(given->size()) == m, "middle length");
            for (int i = 0; i < m; ++i)
                u[outside + i] = (*given)[m - 1 - i] - '0';
        } else {
            for (int i = 0; i < m / 2; ++i) {
                int t = q % 19;
                q /= 19;
                u[outside + i] = min(9, t);
                u[w - 1 - outside - i] = t - u[outside + i];
            }
            if (m % 2)
                u[outside + m / 2] = q;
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

    int check(int d, int phase, int m, int q, bool whole, string &middle,
              const string *given = nullptr) {
        int margin = whole ? d : 0, flag;
        while ((flag = test(d, phase, m, q, d - margin, middle, given)) == retry) {
            require(margin < d, "full-word fallback");
            margin = min(d, max(16, margin * 2));
        }
        return flag;
    }

    // For a fixed width, all splits of the same sums have identical images.
    // Even if individual outer digits differ after the first round, restoring
    // those digits leaves the second image unchanged whenever their sums agree.
    void review(istream &stream, int start, int lo, int hi, bool whole) {
        for (int m = lo; m <= hi; ++m) {
            const int options = choices(m);
            long long hits = 0, digits = 0, both = 0, exact = 0, triple = 0;
            tuple<int, int, int> prev{0, 0, 0};
            for (;;) {
                string tag;
                int width;
                require(bool(stream >> tag), "missing totals");
                if (tag == "D") {
                    long long count, f, k;
                    require(bool(stream >> width >> count >> f >> k) && width == m &&
                                count == 1LL * (depth - start + 1) * period * options &&
                                f == hits && k == digits,
                            "totals");
                    cout << "D " << m << " " << count << " " << hits << " " << digits << " " << both
                         << " " << exact << " " << triple << "\n";
                    break;
                }
                int d, t, q, flag;
                require(tag == "F" && bool(stream >> d >> t >> width >> q >> flag) && width == m &&
                            start <= d && d <= depth && 0 <= t && t < period && 0 <= q &&
                            q < options && (flag == 0 || flag == 1) && tuple{d, t, q} > prev,
                        "bad return");
                prev = {d, t, q};
                ++hits;
                digits += flag;
                string first, second, third;
                require(check(d, t, m, q, whole, first) == flag, "first return");
                int b = check(d, t, int(first.size()), 0, whole, second, &first);
                if (b < 0)
                    continue;
                ++both;
                exact += flag && b;
                int c = check(d, t, int(second.size()), 0, whole, third, &second);
                triple += c >= 0;
                cout << "S " << d << " " << t << " " << m << " " << q << " " << flag << b;
                if (c >= 0)
                    cout << c;
                cout << " " << (first.empty() ? "-" : first) << " "
                     << (second.empty() ? "-" : second) << "\n";
            }
        }
        string trailing;
        require(!(stream >> trailing) && stream.eof(), "trailing data");
    }

    void run(int start, int lo, int hi, bool whole, bool census) {
        for (int m = lo; m <= hi; m++) {
            long long samples = 0, matches = 0, digits = 0;
            int count = choices(m);
            string middle;
            for (int d = start; d <= depth; d++) {
                for (int phase = 0; phase < period; phase++)
                    for (int q = 0; q < count; q++) {
                        int flag = check(d, phase, m, q, whole, middle);
                        ++samples;
                        if (flag == no)
                            continue;
                        cout << "F " << d << " " << phase << " " << m << " " << q << " " << flag;
                        if (!census)
                            cout << " " << (middle.empty() ? "-" : middle);
                        cout << "\n";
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
    require(argc >= 4, "usage: decimal_splices DEPTH MIN_MIDDLE MAX_MIDDLE [--start N] [--whole] "
                       "[--census | --review FILE] < seed");
    int n = arg(argv[1], 1000000), lo = arg(argv[2], 10), hi = arg(argv[3], 10);
    int start = 1;
    bool whole = false, census = false;
    string replay;
    for (int i = 4; i < argc; i++) {
        string_view flag(argv[i]);
        if (flag == "--whole")
            whole = true;
        else if (flag == "--census")
            census = true;
        else if (flag == "--start" && i + 1 < argc)
            start = arg(argv[++i], n);
        else if (flag == "--review" && i + 1 < argc)
            replay = argv[++i];
        else
            throw invalid_argument("option");
    }
    require(start > 0 && start <= n && (replay.empty() || !census), "options");
    string x, extra;
    require(n >= 1 && lo <= hi && (cin >> x) && !(cin >> extra) && x.size() >= 2u * n &&
                x.size() <= 2000001 && x[0] != '0' &&
                x.find_first_not_of("0123456789") == string::npos,
            "seed");
    Return ref(n, x, whole);
    if (replay.empty())
        ref.run(start, lo, hi, whole, census);
    else {
        ifstream input(replay);
        require(bool(input), "cannot open census");
        ref.review(input, start, lo, hi, whole);
    }
    if (!cout)
        throw runtime_error("write");
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
