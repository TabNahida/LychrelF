// Candidate invariants for L O H O. Solve for the four input sums in
// reverse temporal order. No iteration over all digits of a large base.
// The unbounded claims are checked separately in verify_alternating_groups.py.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <vector>

namespace {
using Label = std::array<int,8>;
using Arc = std::pair<Label,Label>;
using Graph = std::set<Arc>;
using Labels = std::set<Label>;

struct Search {
    int b;
    std::map<std::pair<Label,int>,Labels> memo;

    int demand(const Label& u) const {
        return u[1]==1 || u[1]==1-b ? b-1 : -b*u[0]-u[1];
    }

    bool digit(int z) const { return z>=0 && z<b; }

    bool terminal(const Label& u, int t) const {
        int z=-b*u[0]-u[1], x=u[4]+u[5], y=2*x+b*u[6]+u[7];
        return z>=0 && !(z&1) && z==demand(u) && u[2]+u[3]==0 &&
               digit(x) && digit(y) && 2*y==t;
    }

    const Labels& solve(const Label& u, int t) {
        auto [it,fresh]=memo.try_emplace({u,t});
        Labels& result=it->second;
        if (!fresh) return result;
        int start=demand(u), c0=(start+u[1])/b;
        for (int bits=0;bits<128;++bits) {
            auto bit=[&](int i){ return (bits>>i)&1; };
            int h0=bit(0), h1=bit(1), c1=bit(2), h2=bit(3), c2=bit(4), h3=bit(5), c3=bit(6);
            int twice=t+b*(c3-u[6])-h3-u[7];
            if (twice&1) continue;
            int q3=twice/2, y3=q3+b*u[6]+h3;
            if (!digit(y3) || !digit(t-y3)) continue;
            int y2=u[4]+h2, q2=q3-y2-u[5]+b*c2;
            int a2=q2-b*h2;
            if (!digit(y2) || !digit(q3-y2) || a2 < -1 || a2>=b) continue;
            twice=q2+b*(c1-u[2])-h1-u[3];
            if (twice&1) continue;
            int q1=twice/2, y1=q1+b*u[2]+h1;
            if (!digit(y1) || !digit(q2-y1)) continue;
            int y0=start+b*u[0]+h0, x0=q1-y0;
            if (digit(x0) && digit(y0))
                result.insert({-h0,c0-x0,-h1,c1,a2,c2,-h3,c3});
        }
        return result;
    }

    static Graph cyclic(const Graph& g) {
        // Tarjan components. The independent checker uses two iterative passes.
        std::map<Label,int> ids;
        for (const auto& [x,y]:g) {
            ids.emplace(x,ids.size());
            ids.emplace(y,ids.size());
        }
        int n=ids.size(), serial=0, count=0;
        std::vector<std::vector<int>> next(n);
        for (const auto& [x,y]:g) next[ids.at(x)].push_back(ids.at(y));
        std::vector<int> when(n), low(n), comp(n,-1), stack;
        auto visit=[&](auto&& rec,int u)->void {
            low[u]=when[u]=++serial;
            stack.push_back(u);
            for (int v:next[u]) {
                if (!when[v]) {
                    rec(rec,v);
                    low[u]=std::min(low[u],low[v]);
                } else if (comp[v]<0) low[u]=std::min(low[u],when[v]);
            }
            if (low[u]==when[u]) {
                int v;
                do {
                    v=stack.back();
                    stack.pop_back();
                    comp[v]=count;
                } while (v!=u);
                ++count;
            }
        };
        for (int i=0;i<n;++i) if (!when[i]) visit(visit,i);
        Graph out;
        for (const auto& arc:g)
            if (comp[ids.at(arc.first)]==comp[ids.at(arc.second)]) out.insert(arc);
        return out;
    }

    Graph find(int& depth) {
        Label root{0,1,-1,0,b-1,1,-1,0};
        Graph g{{root,root}};
        for (depth=0;depth<=18;++depth) {
            if (g.size()>5000 || memo.size()>250000) break;
            std::map<Label,Labels> out;
            Graph cap, raw;
            for (const auto& [i,j]:g) {
                int t=demand(j);
                if (terminal(i,t)) cap.insert({i,j});
                const auto& set=solve(i,t);
                out[i].insert(set.begin(),set.end());
            }
            if (!cyclic(cap).empty()) break;
            for (const auto& [i,j]:g)
                for (const auto& v:solve(i,demand(j)))
                    for (const auto& w:out[j]) {
                        int t=demand(w);
                        if (terminal(v,t) || !solve(v,t).empty()) raw.insert({v,w});
                    }
            Graph next=cyclic(raw);
            if (std::includes(g.begin(),g.end(),next.begin(),next.end())) return g;
            g.swap(next);
        }
        return {};
    }
};
}

int main() {
    int base;
    while (std::cin>>base) {
        if (base<3 || base>10000000) return 1;
        int d;
        Search search{base,{}};
        Graph g=search.find(d);
        std::cout<<"G "<<base<<' '<<d<<' '<<g.size()<<'\n';
        for (const auto& [u,v]:g) {
            for (int x:u) std::cout<<x<<' ';
            for (int x:v) std::cout<<x<<' ';
            std::cout<<'\n';
        }
    }
    return !std::cin.eof() || !std::cout;
}
