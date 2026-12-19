// Enumerate the exterior and center graphs by integer coefficient matching.
// For the independent raw-carry search see audit_paired_periods.cpp.
#include "paired_graph.hpp"

namespace paired {
std::set<string> schedules(int b, int p, int g) {
    // Start immediately after an overflow. On overflow the leading
    // digit is one, so the initial reflected sum is at most b.
    std::set<string> result;
    string word;
    auto walk = [&](auto&& rec, int initial, int q, int left)->void {
        int remaining=p-word.size();
        if (!remaining) {
            if (left || q!=initial || word.back()!='1') return;
            string best=word;
            for (int i=1; i<p; ++i)
                if (word[i-1]=='1') best=std::min(best,word.substr(i)+word.substr(0,i));
            result.insert(best);
            return;
        }
        if (left<=0 || left>remaining) return;
        for (int carry : {0,1}) {
            bool grow=q+carry>=b;
            int y=grow ? 1 : q+carry;
            word.push_back(grow ? '1' : '0');
            rec(rec,initial,y+q%b,left-int(grow));
            word.pop_back();
            if (grow) break;
        }
    };
    for (int q=1; q<=b; ++q) walk(walk,q,q,g);
    return result;
}

struct Exterior: Layout {
    int stride;
    vector<Word> targets;
    using Row=vector<vector<Move>>;
    const Row* rows[max_period];
    int initial;

    Exterior(const Rules& r, const string& bits): Layout(r,bits) {
        int period=1;
        while (bits.substr(period)+bits.substr(0,period)!=bits) ++period;
        stride=offset[period];
    }

    void step(int i, int q, Word next) {
        if (i==p) {
            if (q==initial) targets.push_back(next);
            return;
        }
        for (const auto& e : (*rows[i])[q])
            step(i+1,e.sum,next | (Word(e.next)<<offset[i]));
    }

    void expand(Word u) {
        targets.clear();
        for (int i=0; i<p; ++i) {
            const Column& c=col(i);
            int key=u==outside ? c.code(0,0) : part(u,i);
            rows[i]=&c.edges[key];
        }
        if (u==outside) {
            // Require a nonzero high digit at every phase.
            auto start = [&](auto&& rec,int i,int q,Word next)->void {
                if (i==p) {
                    if (q==initial) targets.push_back(next);
                    return;
                }
                for (auto e : (*rows[i])[q]) if (e.high)
                    rec(rec,i+1,e.sum,next | (Word(e.next)<<offset[i]));
            };
            for (initial=1; initial<=b; ++initial) start(start,0,initial,0);
        } else {
            for (initial=0; initial<=2*b-2; ++initial) step(0,initial,0);
        }
    }

    Word turn(Word u) const {
        return (u>>stride) | ((u & ((Word(1)<<stride)-1))<<(width-stride));
    }

    Word canonical(Word u) const {
        Word best=u;
        if (stride<width) for (Word t=turn(u); t!=u; t=turn(t)) best=std::min(t,best);
        return best;
    }

    int multiplicity(Word u) const {
        int n=1;
        if (u!=outside && stride<width)
            for (Word t=turn(u); t!=u; t=turn(t)) ++n;
        return n;
    }

    string carries_at(Word u) const {
        string c;
        for (int i=0; i<p; ++i) {
            auto [a,d]=col(i).cut(part(u,i));
            require(a==col(i).up*d-1,"nonneutral exterior loop");
            c.push_back('0'+d);
        }
        return c;
    }

    // Do not infer closure from a return modulo time rotation.
    void exact(Word u, Word goal, int n, bool moved) {
        if (!n) {
            require(u!=goal || !moved,"moving periodic interface");
            return;
        }
        expand(u);
        auto next=targets;
        for (Word v : next) exact(v,goal,n-1,moved || v!=goal);
    }

    std::map<string,Id> neutral_depth;
    std::pair<Count, Count> run() {
        Graph g(outside,5000000);
        vector<Id> incoming{0}, depth{0};
        Count vertices=0, edges=0;
        for (Id i=0; i<g.states.size(); ++i) {
            Word u=g.states[i];
            expand(u);
            int size=multiplicity(u);
            vertices+=size;
            edges+=size*targets.size();
            for (Word v : targets) {
                Id j=g.add(canonical(v),i);
                if (j==incoming.size()) {
                    depth.push_back(depth[i]+1);
                    incoming.push_back(0);
                }
                ++incoming[j];
                g.link(j);
            }
            g.offsets.push_back(g.links.size());
        }
        vector<Id> queue{0};
        for (size_t i=0; i<queue.size(); ++i)
            for (Id j=g.offsets[queue[i]]; j<g.offsets[queue[i]+1]; ++j)
                if (!--incoming[g.links[j]]) queue.push_back(g.links[j]);

        auto closes = [&](auto&& test,Id i, Id start, int n)->bool {
            if (!n) return i==start;
            for (Id j=g.offsets[i]; j<g.offsets[i+1]; ++j)
                if (test(test,g.links[j],start,n-1)) return true;
            return false;
        };
        for (Id i=1; i<g.states.size(); ++i) if (incoming[i]) {
            if (!closes(closes,i,i,growth/2)) continue;
            Word u=g.states[i];
            exact(u,u,growth/2,false);
            expand(u);
            auto n=std::count(targets.begin(),targets.end(),u);
            require(n<=1,"multiple labels at a fixed cut");
            if (!n) continue;
            Word v=u;
            do {
                neutral_depth[carries_at(v)]=depth[i];
                v=turn(v);
            } while (v!=u);
        }
        return {vertices, edges};
    }

    vector<Word> shortest(const string& c) {
        Word goal=neutral(c);
        Graph g(outside,5000000);
        for (Id i=0; i<g.states.size(); ++i) {
            if (g.states[i]==goal) return g.path(i);
            expand(g.states[i]);
            for (Word v : targets) g.add(v,i);
        }
        throw std::runtime_error("unreachable boundary");
    }
};

void scan(const Rules& rules, int last) {
    int b=rules.b;
    for (int p=3; p<=last; ++p) {
        for (int g=2; g<=(b<5 ? 2*p/3 : p/2); g+=2) {
            if (g*int(std::bit_width(unsigned(b)))<p) continue;
            auto words=schedules(b,p,g);
            Count vertices=0, edges=0;
            for (const string& bits : words) {
                Exterior graph(rules,bits);
                auto [n,e]=graph.run();
                vertices+=n;
                edges+=e;
                for (auto [c,depth] : graph.neutral_depth)
                    std::cout<<"N "<<b<<' '<<bits<<' '<<c<<' '<<depth<<'\n';
            }
            std::cout<<"E "<<b<<' '<<p<<' '<<g<<' '<<words.size()<<' '
                     <<vertices<<' '<<edges<<std::endl;
        }
    }
}

void center(const Rules& rules, const string& bits, const string& c, int odd, bool exhaust) {
    Center search(rules,bits,c,odd);
    Graph graph(search.root,5000000);
    search.run(graph,exhaust);
    Count vertices=0, edges=0;
    if (exhaust) {
        auto marked=graph.live(search.caps);
        for (Id v=0; v<marked.size(); ++v) if (marked[v]) {
            ++vertices;
            for (Id k=graph.offsets[v]; k<graph.offsets[v+1]; ++k)
                edges+=marked[graph.links[k]];
        }
    }
    std::cout<<"C "<<rules.b<<' '<<bits<<' '<<c<<' '<<odd<<' '<<exhaust
             <<' '<<graph.links.size()<<' '<<vertices<<' '<<edges;
    for (size_t j=0; j<search.levels.size(); ++j)
        std::cout<<' '<<search.levels[j]<<' '<<search.cap_counts[j];
    std::cout<<'\n';
    if (!search.caps.empty()) {
        Exterior ex(rules,bits);
        auto outer=ex.shortest(c);
        std::cout<<"O";
        for (size_t j=1; j<outer.size(); ++j) ex.print(outer[j],std::cout);
        std::cout<<"\nP";
        for (Word word : graph.path(search.caps.front())) search.print(word,std::cout);
        std::cout<<'\n';
    }
    std::cout.flush();
}
}  // namespace paired

int main() {
    using namespace paired;
    try {
        char job;
        int b;
        while (std::cin>>job>>b) {
            require(b>=3 && b<=16,"unsupported base");
            Rules rules(b);
            if (job=='E') {
                int last;
                require(bool(std::cin>>last) && last>=3 && last<=max_period,"period");
                scan(rules,last);
            } else if (job=='C') {
                string bits,c;
                int odd,full;
                require(bool(std::cin>>bits>>c>>odd>>full) && (full==0 || full==1),"center query");
                center(rules,bits,c,odd,full);
            } else throw std::runtime_error("unsupported query");
        }
        require(std::cin.eof(),"malformed input");
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
