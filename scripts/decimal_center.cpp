// Complete an open decimal cut with an exact-width middle.
// The caller prescribes some outer pair sums. A letter 'a' means sum zero.
// Keep all hits. One representative suffices for each list of sums.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using Count = uint64_t;
struct Center {
    int p, mark, n;
    int width[65]{}, hi[64]{}, low[64]{};
    Count tries = 0;
    string word;
    vector<string> hits;
    Center(const string &s, const string &w, int t, int z, const string &prefix)
        : p(int(s.size())), mark(t), n(z), word(prefix) {
        if (p < 1 || p > 64 || int(w.size()) != p || t < 0 || t > p || n < 0 || n > 40 ||
            2 * int(word.size()) > n)
            throw invalid_argument("cut");
        width[0] = n;
        for (int i = 0; i < p; i++) {
            int u = w[i] - 'a', g = s[i] - '0';
            if (g < 0 || g > 1 || u < 0 || u >= (g ? 22 : 4))
                throw invalid_argument("symbol");
            width[i + 1] = width[i] + g;
            hi[i] = g ? u / 2 - 1 : -(u / 2);
            low[i] = u % 2;
        }
        for (char c : word)
            if (c < 'a' || c > 's' || (!mark && ((c - 'a') % 2)))
                throw invalid_argument("pair");
    }
    bool accept() const {
        // Work in individual decimal columns, low digit first. At the first
        // step read sums directly. At later steps the two ends are known.
        unsigned char a[104], b[104];
        for (int i = 0; i < n; i++)
            a[i] = word[min(i, n - 1 - i)] - 'a';
        for (int t = 0; t < p; t++) {
            int carry = low[t], z = width[t];
            for (int j = 0; j < z; j++) {
                int u = a[j] + carry;
                carry = u >= 10;
                b[j] = u - 10 * carry;
            }
            int top = carry + hi[t];
            if (top < 0 || (z == width[t + 1] ? top != 0 : top >= 10))
                return false;
            if (width[t + 1] > z)
                b[z++] = top;
            for (int j = 0; j < (z + 1) / 2; j++) {
                int x = b[j], y = b[z - 1 - j];
                if (t + 1 == mark && x != y)
                    return false;
                a[j] = a[z - 1 - j] = x + y;
            }
        }
        return true;
    }
    void run() {
        int i = word.size(), j = n - 1 - i;
        if (j < i) {
            if (++tries > 2000000000ull)
                throw runtime_error("trial limit, no conclusion");
            if (accept()) {
                if (hits.size() >= 100000)
                    throw runtime_error("many solutions");
                hits.push_back(word.empty() ? "-" : word);
            }
            return;
        }
        for (int q = 0; q <= 18; q += (!mark || i == j) ? 2 : 1) {
            word.push_back(char('a' + q));
            run();
            word.pop_back();
        }
    }
};
} // namespace
int main() try {
    string s, w;
    int t, z, k, groups;
    while (cin >> s) {
        if (!(cin >> w >> t >> z >> k >> groups) || k < 0 || k > 20 || k * 2 > z || groups < 1 ||
            groups > 2000000 || (!k && groups != 1))
            throw runtime_error("batch");
        Count size = 0;
        vector<string> hits;
        string prefix;
        for (int i = 0; i < groups; i++) {
            if (k && (!(cin >> prefix) || int(prefix.size()) != k))
                throw runtime_error("prefix");
            Center c(s, w, t, z, prefix);
            c.run();
            size += c.tries;
            if (size > 2000000000ull || hits.size() + c.hits.size() > 100000)
                throw runtime_error("batch limit, no decision");
            hits.insert(hits.end(), c.hits.begin(), c.hits.end());
        }
        cout << z << " " << size << " " << hits.size();
        for (auto &h : hits)
            cout << " " << h;
        cout << endl;
    }
    if (!cin.eof())
        throw runtime_error("invalid input");
} catch (const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
