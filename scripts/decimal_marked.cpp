// Recover the actual digits at a possible palindrome time. Put that
// phase at zero, but allow the cut to have any phase at the input.
// No time symmetry reduction is made in this check.
#include "exterior_middle.hpp"

namespace {
using namespace middle;
struct Trace : Automaton {
    int p, depth;
    string bits, half;
    set<string> wanted;
    Total work = 0, hits = 0;
    vector<Total> widths;
    Trace(string s, int d) : p(s.size()), depth(d), bits(move(s)), widths(d + 1) {}

    // With no specified terminal words, retain every rotation that
    // admits two more rows. Neither row has to close. On the first
    // row the suffix sets only test that some final sum is possible.
    Total opened = 0, tested = 0;
    bool twice(const string &w) {
        States suffix;
        Mask start = left(w, sums, suffix);
        if (!start)
            return false;
        ++opened;
        auto next = [&](auto &&self, int i, int q, Mask live) -> bool {
            require(++tested <= 3000000000ull, "open cap, no decision");
            for (auto [r, u] : arc[int(w[i])][q]) {
                if (!(suffix[i + 1] >> r & 1))
                    continue;
                Mask possible = step(dest[int(u)], live);
                if (possible && (i + 1 == p || self(self, i + 1, r, possible)))
                    return true;
            }
            return false;
        };
        for (; start; start &= start - 1)
            if (next(next, 0, countr_zero(start), sums))
                return true;
        return false;
    }
    void emit(const string &row, bool equal) {
        Total positions = 0;
        if (wanted.empty()) {
            string rotated = row;
            for (int i = 0; i < p; ++i) {
                if (twice(rotated))
                    positions |= Total(1) << i;
                rotate(rotated.begin(), rotated.begin() + 1, rotated.end());
            }
            if (!positions)
                return;
        } else if (!wanted.contains(row))
            return;
        require(++hits <= 500000, "too many matches");
        string label = row;
        for (int i = 0; i < p; i++)
            label[i] = char('a' + row[i] - 4 * (bits[i] - '0'));
        cout << "F " << label << " " << half << " " << int(equal);
        if (wanted.empty())
            cout << " " << positions;
        cout << "\n";
    }

    void visit(const string &w, int layer, bool equal) {
        ++widths[layer];
        if (layer == depth) {
            emit(w, equal);
            return;
        }
        States suffix;
        string child(p, 0);
        // An even sum is necessary at the marked phase. On a positive
        // visit the two digits entering it must also agree. At time zero
        // the original split is free, so track this flag separately.
        for (int start = (layer ? 0 : 2); start <= 18; start += 2) {
            if (!(left(w, 1u << start, suffix) >> start & 1))
                continue;
            half.push_back(char('0' + start / 2));
            auto walk = [&](auto &&self, int i, int q, Mask live) -> void {
                require(++work <= 3000000000ull, "work cap, no decision");
                for (auto [r, u] : arc[int(w[i])][q]) {
                    if (!(suffix[i + 1] >> r & 1))
                        continue;
                    int low = (q + (w[i] & 1)) % 10;
                    if (!layer && r == low)
                        continue;
                    // The next required closed row must also admit an
                    // open walk. No lookahead on the last closed row.
                    Mask next = layer + 1 == depth ? sums : step(dest[int(u)], live);
                    if (!next)
                        continue;
                    child[i] = u;
                    if (i + 1 < p)
                        self(self, i + 1, r, next);
                    else
                        visit(child, layer + 1, equal && 2 * low == r);
                }
            };
            walk(walk, 0, start, sums);
            half.pop_back();
        }
    }

    void run() {
        string row;
        for (char c : bits)
            row += char(c == '1' ? 6 : 0);
        visit(row, 0, true);
        if (wanted.empty())
            cout << "O " << opened << " " << tested << "\n";
        cout << "L";
        for (auto x : widths)
            cout << " " << x;
        cout << "\nD " << hits << " " << work << "\n";
    }
};
} // namespace

int main() try {
    string s, w;
    int d, n;
    require(cin >> s >> d >> n && s.size() >= 2 && s.size() <= maxTime &&
                s.find_first_not_of("01") == string::npos && 1 <= d && d <= 64 && 0 <= n &&
                n <= 500000,
            "header");
    Trace t(s, d);
    while (n--) {
        require(cin >> w && w.size() == s.size(), "word size");
        for (int i = 0; i < t.p; i++) {
            int u = w[i] - 'a';
            bool growth = s[i] == '1';
            require(u >= 0 && u < (growth ? 22 : 4), "symbol");
            w[i] = char(u + (growth ? 4 : 0));
        }
        require(t.wanted.insert(w).second, "duplicate");
    }
    require(!(cin >> w) && cin.eof(), "trailing data");
    t.run();
} catch (const exception &e) {
    cerr << e.what() << "\n";
    return 1;
}
