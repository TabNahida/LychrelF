// Distinguish phases of a decimal growth cycle by the low carry alone.
#include "decimal_layers.hpp"
#include "decimal_table.hpp"

#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>

using namespace decimal_table;
namespace dl = decimal_layers;

namespace {
constexpr int period = 53;
constexpr size_t budget = 3000;
using Tape = tuple<int, int, string>;

// A state contains exactly the possible vectors for one history.
// Orient it so the current low carry is one. The label at the next
// step tells us whether or not to complement all sums.
struct Machine {
    Table table;
    struct State {
        Sub values;
        array<Pair, 2> edges{{{-1,-1}, {-1,-1}}};
    };
    deque<State> states;
    unordered_multimap<Big,int> seen;
    size_t mass = 0;
    explicit Machine(int depth): table(depth) { reset(); }

    int intern(Sub a) {
        if (a.empty())
            return 0;
        sort(a.begin(), a.end());
        a.erase(unique(a.begin(), a.end()), a.end());
        Big h = digest(a);
        auto [i, end] = seen.equal_range(h);
        for (; i != end; ++i)
            if (states[i->second].values == a)
                return i->second;
        int k = int(states.size());
        mass += a.size();
        states.push_back(State{move(a)});
        seen.emplace(h, k);
        return k;
    }

    void reset() {
        states.clear();
        seen.clear();
        mass = 0;
        states.emplace_back();
        Sub root;
        for (Code q=0; q<table.n; ++q)
            if (q%19 < 9)
                root.push_back(q);
        require(intern(move(root)) == 1, "initial set");
    }

    Pair go(int id, int phase) {
        int g = word[phase%period]-'0';
        auto &node = states.at(id);
        auto &to = node.edges[g];
        if (to[0] < 0) {
            array<Sub, 2> dest;
            for (Code x : node.values)
                for (Code v : table.moves[x][g])
                    if (v != missing)
                        dest[v>=table.n].push_back(v%table.n);
            for (int i=0; i<2; ++i)
                to[i] = intern(move(dest[i]));
        }
        return to;
    }
};

struct Paired {
    Machine f;
    int columns;
    map<int, set<Tape>> words;
    explicit Paired(int k): f(k), columns(k) {}

    int search(int a, int b, int x, int y, string &s) {
        int n = int(s.size());
        if (columns == 3 && n == 107) {
            words[n].emplace(a,b,s);
            return n;
        }
        if (columns == 4 && (n == 68 || n == 69 || n == 73 || n == 74))
            words[n].emplace(a,b,s);
        require(n <= 106, "found an unexpected common record");
        Pair v = f.go(x,a+n-1);
        Pair w = f.go(y,b+n-1);
        int best = n;
        for (int i = (columns==2 ? 1 : 0); i<2; ++i)
            if (v[i] && w[i]) {
                s.push_back(char('0'+((s.back()-'0')^i)));
                best=max(best,search(a,b,v[i],w[i],s));
                s.pop_back();
            }
        return best;
    }

    int length(int a,int b) {
        // All state indices from the preceding search have gone out of scope.
        if (f.mass > 30000000)
            f.reset();
        string s="1";
        return search(a,b,1,1,s);
    }
};

struct Profile {
    const string &w;
    static constexpr int depth = 0;
    Code allowed(int t, int j) const {
        if (j)
            return dl::all_sums;
        return w.at(t)=='1' ? 511u : (511u<<10);
    }
};

// Return a certificate as soon as one of the two strips becomes
// impossible. A shorter retained interval is used only after a full
// pair of passes through the entire previous interval.
string exclusion(const Tape &tape, int limit) {
    auto &[i,j,w]=tape;
    int n=int(w.size())-1;
    dl::Graph a(n), b(n);
    for (int t=0;t<n;++t) {
        for (auto [s,u] : {pair{&a,i}, pair{&b,j}}) {
            int d=word[(t+u)%period]=='1'?10:1;
            int c=w[t]-'0';
            s->rows[t].edges.push_back({0,0,Code(dl::encode(d,d*c-1,c))});
        }
    }
    Profile f{w};
    string keep[2];
    bool active[2] = {true, true};
    for (int k=1;k<=limit;++k)
        for (int h=0;h<2;++h) {
            if (!active[h])
                continue;
            auto &g=h?b:a;
            try {
                if (!dl::Lift(g,f,k-1).apply(budget))
                    return to_string(h)+" "+to_string(k)+keep[h];
            } catch (const length_error &) {
                // No interval fits. Only an actual contradiction on
                // the other side can now certify this exclusion.
                active[h]=false;
                continue;
            }
            keep[h]+=" "+to_string(g.begin)+" "+to_string(g.begin+g.length());
        }
    throw runtime_error("the retained windows cannot prove the exclusion");
}

} // namespace

int main() try {
    static_assert(sizeof(word) == period+1);
    Paired alt(2), three(3), four(4);
    cout<<"alternating "<<alt.length(0,0)<<'\n';
    for (int r=1;r<=period/2;++r) {
        cout<<"three "<<r<<" "<<three.length(0,r)<<'\n';
        cout<<"four "<<r;
        for (int i=0;i<period;++i)
            cout<<" "<<four.length(i,(i+r)%period);
        cout<<'\n';
    }
    for (const auto &[a,b,s] : three.words[107])
        cout<<"loop "<<a<<" "<<b<<" "<<s<<'\n';
    for (auto [n,k]:{pair{68,17}, {69,8}, {73,6}, {74,5}}) {
        require(!four.words[n].empty(),"missing histories");
        for (const auto &tape : four.words[n]) {
            const auto &[i,j,w] = tape;
            cout<<"stop "<<i<<" "<<j<<" "<<w<<" "<<exclusion(tape,k)<<'\n';
        }
    }
    require(bool(cout),"write failed");
} catch(const exception &e) {
    cerr << e.what() << '\n';
    return 1;
}
