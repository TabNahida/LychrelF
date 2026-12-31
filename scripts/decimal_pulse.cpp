// Rebuild the finite forward certificates in PulseA*, PulseB1, PulseC1,
// and the short-period obstructions in ShortTable*.
// A word is a prefix of opposite digit sums, with the outermost one first.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>

namespace {
using namespace std;
using Key = uint64_t;
struct Search {
    string target;
    bool unrestricted = false; // Short periods use every pair sum, not just 0 and 11.
    unordered_map<Key, bool> possible;
    unordered_map<Key, int> labels;

    // Keep a length sentinel between time and the base-19 digits. The
    // target is at most 45 bits long and the search needs at most 9 pairs.
    Key key(const string &q, int t, int allowed) const {
        Key k = 1;
        for (int r : q)
            k = 19*k+r;
        return 4*(64*k+t)+allowed;
    }

    string follow(const string &q, int carry, int t, int &mask) const {
        int incoming = carry;
        string v = q;
        for (int i = int(q.size()); i-- > 0;) {
            int u = q[i]+carry;
            v[i] = char(u%10);
            carry = u/10;
        }
        if ('0'+carry != target[t])
            return {};
        int hidden = v.back();
        if (carry)
            v.insert(v.begin(), 1);
        v.resize(q.size());
        int low = 0;
        for (size_t i = 0; i < q.size(); ++i) {
            int u = q[i]+low;
            v[i] += char(u%10);
            low = u/10;
        }
        mask = 3;
        // On growth, a final 9 with different boundary carries can
        // force one of the two choices at the next step (ShortCarry).
        if (unrestricted && carry) {
            if (incoming && !low && hidden == 0)
                mask = 1;
            if (!incoming && low && hidden == 9)
                mask = 2;
        }
        return v;
    }

    bool matches(const string &q, int t, int allowed = 3) {
        if (t == int(target.size()))
            return true;
        auto [it, fresh] = possible.try_emplace(key(q, t, allowed), false);
        bool &yes = it->second;
        if (fresh)
            for (int c : {0, 1}) {
                if (!(allowed & (1 << c)))
                    continue;
                int mask;
                string v = follow(q, c, t, mask);
                if (!v.empty() && matches(v, t+1, mask))
                    return yes = true;
            }
        return yes;
    }

    int emit(string q, int t, int allowed = 3) {
        for (size_t i = 1; i <= q.size(); ++i)
            if (!matches(q.substr(0,i), t)) {
                q.resize(i);
                allowed = 3;
                break;
            }
        if (matches(q, t, allowed))
            throw logic_error("uncertified branch");
        Key k = key(q,t,allowed);
        if (auto it = labels.find(k); it != labels.end())
            return it->second;
        int child[2];
        for (int c : {0,1}) {
            if (!(allowed & (1 << c))) {
                child[c] = -2;
                continue;
            }
            int mask;
            string v = follow(q, c, t, mask);
            child[c] = v.empty() ? -1 : emit(v,t+1,mask);
        }
        int id = int(labels.size());
        labels.emplace(k,id);
        cout << id << ' ' << child[0] << ' ' << child[1] << ' ' << t;
        if (unrestricted)
            cout << ' ' << allowed;
        for (int v : q)
            cout << ' ' << v;
        cout << '\n';
        return id;
    }

    void prove(const string &q) {
        if (!matches(q,0)) {
            int i = emit(q,0);
            if (unrestricted)
                cout << "r " << i << '\n';
            else
                cout << "leaf " << i << ' ' << q.size() << '\n';
            return;
        }
        if (unrestricted) {
            if (q.size() == 5)
                throw length_error("five columns do not suffice");
            for (int r = 0; r <= 18; ++r)
                prove(q+char(r));
            return;
        }
        if (q.size() == 9)
            throw length_error("nine columns do not suffice");
        prove(q+char(0));
        prove(q+char(11));
    }
};
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc > 2 || (argc == 2 && string(argv[1]) != "--short"))
            throw invalid_argument("usage: decimal_pulse [--short]");
        string word;
        while (cin >> word) {
            if (word.size() > 45 || word.find_first_not_of("01") != string::npos)
                throw invalid_argument("expected at most 45 bits");
            Search p;
            p.target = word;
            int first = 11;
            if (argc == 2) {
                p.unrestricted = true;
                if (!(cin >> first) || first < 1 || first > 18)
                    throw invalid_argument("each word needs a first sum in 1..18");
                cout << "word " << word << '\n';
            }
            p.prove(string(1,char(first)));
        }
        if (!cin.eof() || !cout)
            return 1;
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
