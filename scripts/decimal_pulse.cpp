// Rebuild the finite forward certificates in PulseA*, PulseB1 and PulseC1.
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
    unordered_map<Key, bool> possible;
    unordered_map<Key, int> labels;

    // Keep a length sentinel between time and the base-19 digits. The
    // target is at most 45 bits long and the search needs at most 9 pairs.
    Key key(const string &q, int t) const {
        Key k = 1;
        for (int r : q)
            k = 19*k+r;
        return 64*k+t;
    }

    string follow(const string &q, int carry, int t) const {
        string v = q;
        for (int i = int(q.size()); i-- > 0;) {
            int u = q[i]+carry;
            v[i] = char(u%10);
            carry = u/10;
        }
        if ('0'+carry != target[t])
            return {};
        if (carry)
            v.insert(v.begin(), 1);
        v.resize(q.size());
        int low = 0;
        for (size_t i = 0; i < q.size(); ++i) {
            int u = q[i]+low;
            v[i] += char(u%10);
            low = u/10;
        }
        return v;
    }

    bool matches(const string &q, int t) {
        if (t == int(target.size()))
            return true;
        auto [it, fresh] = possible.try_emplace(key(q, t), false);
        bool &yes = it->second;
        if (fresh)
            for (int c : {0, 1}) {
                string v = follow(q, c, t);
                if (!v.empty() && matches(v, t+1))
                    return yes = true;
            }
        return yes;
    }

    int emit(string q, int t) {
        for (size_t i = 1; i < q.size(); ++i)
            if (!matches(q.substr(0,i), t)) {
                q.resize(i);
                break;
            }
        if (matches(q, t))
            throw logic_error("uncertified branch");
        Key k = key(q,t);
        if (auto it = labels.find(k); it != labels.end())
            return it->second;
        int child[2];
        for (int c : {0,1}) {
            string v = follow(q, c, t);
            child[c] = v.empty() ? -1 : emit(v,t+1);
        }
        int id = int(labels.size());
        labels.emplace(k,id);
        cout << id << ' ' << child[0] << ' ' << child[1] << ' ' << t;
        for (int v : q)
            cout << ' ' << v;
        cout << '\n';
        return id;
    }

    void prove(const string &q) {
        if (!matches(q,0)) {
            int i = emit(q,0);
            cout << "leaf " << i << ' ' << q.size() << '\n';
            return;
        }
        if (q.size() == 9)
            throw length_error("nine columns do not suffice");
        prove(q+char(0));
        prove(q+char(11));
    }
};
} // namespace

int main() {
    try {
        string word;
        while (cin >> word) {
            if (word.size() > 45 || word.find_first_not_of("01") != string::npos)
                throw invalid_argument("expected at most 45 bits");
            Search p;
            p.target = word;
            p.prove(string(1,11));
        }
        if (!cin.eof() || !cout)
            return 1;
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
