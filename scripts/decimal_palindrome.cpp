// Decimal end matches with a palindrome at one of the temporal phases.
// An all-even sum prefix is necessary even for a palindromic input,
// which need not repeat its actual digits.
#define main unused_frontier_driver
#ifdef REVERSE_SEGMENTS
#include "audit_one_run_frontiers.cpp"
#else
#include "one_run_frontiers.cpp"
#endif
#undef main
#include "decimal_depth.hpp"

namespace {
using namespace depth_test;
#ifdef REVERSE_SEGMENTS
using Cut = Key;
#else
using Cut = Word;
#endif
#include "decimal_raw.hpp"

constexpr int unfiltered = 27, max_depth = unfiltered + 2;
struct Row {
    U even = 0, same = 0;
    int q[48];
    void add(int i, int p, int t, int y, int x, bool first) {
        if (x < 0 || x > 9 || y < int(first) || y > 9 || t < 0 || t > 18)
            throw std::logic_error("invalid pair");
        q[i] = t;
        if (!(t & 1))
            even |= U(1) << i;
        if (x == y)
            same |= U(1) << ((i + 1) % p);
    }
    // A bit of same refers to the pair *entering* that phase.
    void read(const string &bits, Cut a, Cut z, bool first) {
        int p = int(bits.size());
#ifdef REVERSE_SEGMENTS
        // Start immediately after the final overflow, then apply the
        // equations in increasing time order. Enumerating its input sum
        // also distinguishes the two possible high carries.
        int shift = 2 * p + 3 * int(std::count(bits.begin(), bits.end(), '1')) - 5;
        int low = (a >> shift) & 1, h = first ? 0 : int(a >> (shift + 1)) - 1;
        int v = int(z >> shift);
        int t = -1;
        for (int s = 0; s < 19; s++) {
            if ((s + low) / 10 != (v & 1))
                continue;
            int f = s - (v / 2 - 1);
            if (f == 0 || f == 10) {
                if (t >= 0)
                    throw std::logic_error("ambiguous final sum");
                t = (s + low) % 10 + h + f / 10;
            }
        }
        if (t < 0)
            throw std::logic_error("invalid final sum");
        int start = t;
        for (int i = 0; i < p; ++i) {
            bool g = bits[i] == '1';
            int width = g ? 5 : 2, mask = (1 << width) - 1;
            int before = a & mask, after = z & mask;
            int A = g ? (after >> 1) - 1 : -(after >> 1);
            int old = first ? 0 : (g ? (before >> 1) - 1 : -(before >> 1));
            int high = t + 10 * old - A;
            if (g && high % 10)
                throw std::logic_error("nonintegral digit");
            int y = g ? high / 10 : high, x = t + (before & 1) - 10 * (after & 1);
            add(i, p, t, y, x, first);
            t = x + y;
            a >>= width;
            z >>= width;
        }
        if (t != start)
            throw std::logic_error("open row");
#else
        // Undo each ordinary phase from its two output digits' sum.
        // At an overflow the offset and low carries determine the
        // old sum uniquely, including the two boundary cases -1 and 9.
        int shift = 2 * p + 3 * int(std::count(bits.begin(), bits.end(), '1'));
        int after = -1, initial = -1;
        for (int i = p - 1; i >= 0; i--) {
            bool g = bits[i] == '1';
            shift -= 2 + 3 * g;
            int bound = g ? 31 : 3, x = int(a >> shift) & bound, y = int(z >> shift) & bound;
            int c = x & 1, d = y & 1, h = first ? 0 : (g ? (x >> 1) - 1 : -(x >> 1));
            int offset = g ? (y >> 1) - 1 : -(y >> 1);
            int t, l, r;
            if (g) {
                t = offset + 10 * d;
                if (offset + c < 0)
                    t += 10;
                if (offset + c >= 10)
                    t -= 10;
                l = t + c - 10 * d;
                r = h + (t - offset) / 10;
            } else {
                t = after - c - 10 * h + offset + 10 * d;
                if (t & 1)
                    throw std::logic_error("nonintegral sum");
                t /= 2;
                l = t + c - 10 * d;
                r = t + 10 * h - offset;
            }
            add(i, p, t, r, l, first);
            if (after >= 0 && after != r + l)
                throw std::logic_error("mismatched sum");
            if (after < 0)
                initial = r + l;
            after = t;
        }
        if (after != initial)
            throw std::logic_error("open row");
#endif
        if (same & ~even)
            throw std::logic_error("pair mismatch");
    }
};

struct Survey {
    U steps = 0, roots = 0, cases = 0;
    int depth = 0, equal = 0;
    vector<string> records;
    vector<Cut> rows[max_depth];
    Row digits[max_depth];

    void record(const string &s, Cut v, int n, U possible, U matched) {
        string label;
        for (char c : s) {
            int k = c == '1' ? 5 : 2;
            label += char('a' + int(v & ((1 << k) - 1)));
            v >>= k;
        }
        for (; possible; possible &= possible - 1) {
            int i = std::countr_zero(possible);
            string h;
            for (int j = 0; j < n; ++j)
                h += char('0' + digits[j].q[i] / 2);
            if (records.size() >= 350000)
                throw std::runtime_error("report capacity, undecided");
            records.push_back(s.substr(i) + s.substr(0, i) + " " + label.substr(i) +
                              label.substr(0, i) + " " + h + " " +
                              std::to_string((matched >> i) & 1));
        }
    }

    template <class Expand>
    void visit(const string &s, int index, Cut prev, U possible, U matched, Expand &expand) {
        if (index + 1 >= max_depth)
            throw std::runtime_error("depth cap, undecided");
        int n = index + 1;
        for (Cut v : rows[index]) {
            if (++steps > 3000000000ULL)
                throw std::runtime_error("work limit, undecided");
            Row &r = digits[index];
            r.even = r.same = 0;
            r.read(s, prev, v, !index);
            U keep = possible & r.even;
            if (!keep)
                continue;
            U same = matched & r.same;
            depth = std::max(depth, n);
            if (same)
                equal = std::max(equal, n);
            if (n >= unfiltered)
                record(s, v, n, keep, same);
            // The 28th pair is checked for an open successor in Python.
            if (n == unfiltered + 1)
                continue;
            auto &next = rows[n];
            next.clear();
            expand(v, next, n + 1 >= unfiltered);
            visit(s, n, v, keep, same, expand);
        }
    }

    template <class Expand> void run(const string &s, vector<Cut> &first, Expand expand) {
        ++cases;
        if (first.empty())
            throw std::logic_error("empty initial set");
        roots += first.size();
        rows[0].swap(first);
        visit(s, 0, 0, ~U(0), ~U(0), expand);
        rows[0].swap(first);
    }

    void report(int p, int g) {
        std::sort(records.begin(), records.end());
        for (auto &line : records)
            std::cout << "P " << line << '\n';
        std::cout << "A " << p << " " << g << " " << cases << " " << roots << " " << steps << " "
                  << depth << " " << equal << " " << records.size() << std::endl;
    }
};
} // namespace

int main() try {
#ifdef REVERSE_SEGMENTS
    prepare(10);
#else
    Rules r(10);
#endif
    int p, g;
    while (std::cin >> p) {
        if (!(std::cin >> g) || p < 2 || p > 47 || g < 1 || 2 * g > p || p > 4 * g ||
            2 * p + 3 * g > int(8 * sizeof(Cut)))
            throw std::invalid_argument("period or growth");
        Survey survey;
#ifdef REVERSE_SEGMENTS
        period = p;
        growth = g;
        Roots root;
        root.find();
        for (auto &[mask, row] : root.groups) {
            Schedule s(mask);
            s.turn = 0;
            Cursor c;
            survey.run(word(mask, p), row, [&](Cut v, vector<Cut> &out, bool raw) {
                if (raw)
                    raw_step(s, v, out);
                else {
                    c.next.swap(out);
                    c.expand(v, s);
                    c.next.swap(out);
                }
            });
        }
#else
        Endpoints endpoints(10, p, g);
        for (auto mask : endpoints.masks) {
            string bits = word(mask, p);
            Pattern pat(r, bits);
            pat.rotation = 0;
            Worker first(pat), step(pat);
            first.expand(0, true);
            survey.run(bits, first.out, [&](Cut v, vector<Cut> &out, bool raw) {
                if (raw)
                    raw_step(pat, v, out);
                else {
                    step.out.swap(out);
                    step.expand(v);
                    step.out.swap(out);
                }
            });
        }
#endif
        survey.report(p, g);
    }
    if (!std::cin.eof())
        throw std::invalid_argument("input");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << std::endl;
    return 1;
}
