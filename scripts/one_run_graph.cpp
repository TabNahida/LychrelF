// Exact one-run graphs in BFS order, followed by a replay of useful edges.
// For the two independent raw-carry audits see verify_base13_one_run.py
// and base197_raw_graph.cpp. The Python reference uses (d,-a) at O and
// (d,a) at H in terms of the coefficient cut (a,d) below.
#include "paired_graph.hpp"
#include <memory>

namespace paired {
struct Single: Layout {
    int low[max_period], high[max_period];
    explicit Single(const Rules& rules, const string& bits): Layout(rules,bits,-1,true) {
        require(p<=10 && bits.back()=='1',"unsupported period or rotation");
    }

    Word target(int digit) const {
        int d=digit;
        Word w=0;
        for (int i=0; i<p; ++i) {
            require(d>0 && d<b-1 && 2*d!=b-1,"invalid middle digit");
            int carry=2*d/b, rem=2*d%b;
            w|=Word(col(i).code(mode[i]==O ? -carry : rem,carry))<<offset[i];
            d=rem+carry;
        }
        require(d==digit,"nonperiodic middle digit");
        return w;
    }

    template<class F> void expand(Word state, F emit) {
        bool first=state==outside;
        const vector<vector<Move>>* choices[max_period];
        for (int i=0; i<p; ++i)
            choices[i]=&col(i).edges[first ? col(i).code(0,0) : part(state,i)];
        int initial;
        auto walk = [&](auto&& rec, int i, int q, Word w)->void {
            if (i==p) {
                if (q==initial) emit(w);
                return;
            }
            int dest=i+1==p ? 0 : i+1;
            for (const auto& e : (*choices[i])[q]) {
                if (first && !e.high) continue;
                low[dest]=e.low;
                high[dest]=e.high;
                rec(rec,i+1,e.sum,w | (Word(e.next)<<offset[i]));
            }
        };
        for (initial=int(first); initial<=(first ? b : 2*b-2); ++initial)
            walk(walk,0,initial,0);
    }

    void run(const vector<int>& digits) {
        Graph g(outside,5000000);
        for (Id i=0; i<g.states.size(); ++i) {
            expand(g.states[i],[&](Word v){g.link(g.add(v,i));});
            g.offsets.push_back(g.links.size());
        }
        std::cout<<"G "<<b<<' '<<bits<<' '<<g.states.size()<<' '<<g.links.size()<<'\n';
        vector<Id> ends;
        for (int digit : digits) {
            auto it=g.ids.find(target(digit));
            if (it!=g.ids.end()) {
                ends.push_back(it->second);
                std::cout<<"T "<<it->second<<' '<<digit<<'\n';
            }
        }
        auto marked=g.live(ends);
        Count vertices=0, edges=0;
        for (Id i=0; i<g.states.size(); ++i) if (marked[i]) {
            ++vertices;
            expand(g.states[i],[&](Word v){
                Id j=g.ids.at(v);
                if (!marked[j]) return;
                ++edges;
                std::cout<<"A "<<i<<' '<<j;
                for (int t=0; t<p; ++t) std::cout<<' '<<low[t];
                for (int t=0; t<p; ++t) std::cout<<' '<<high[t];
                std::cout<<'\n';
            });
        }
        std::cout<<"Z "<<vertices<<' '<<edges<<'\n';
    }
};
}  // namespace paired

int main() {
    using namespace paired;
    try {
        std::unique_ptr<Rules> rules;
        int b, count;
        string bits;
        while (std::cin>>b) {
            require(b>=3 && b<=197 && bool(std::cin>>bits>>count) && count>0 && count<b,
                    "invalid job");
            if (!rules || rules->b!=b) rules=std::make_unique<Rules>(b);
            vector<int> digits(count);
            for (int& d : digits) require(bool(std::cin>>d),"missing digit");
            Single(*rules,bits).run(digits);
        }
        require(std::cin.eof(),"malformed input");
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
