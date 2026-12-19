// Closed radial walks on the neutral cut. Its temporal period need
// not be the period of the finite core. See docs/paired-orbits.md.
#include "paired_graph.hpp"
#include <gmpxx.h>

namespace paired {
using Integer = mpz_class;
using Vector = vector<Integer>;

struct Loops {
    vector<Word> states;
    vector<vector<Id>> adj;
    size_t vertices, edges;

    explicit Loops(Center& center, int radius) {
        require(radius>=0,"invalid radius");
        if (radius) {
            join(center,radius);
            check();
            return;
        }
        Graph graph(center.root,6000000);
        center.run(graph,true);
        vertices=graph.states.size();
        edges=graph.links.size();
        auto live=graph.live({Id(0)});
        vector<Id> index(vertices,missing);
        for (Id i=0; i<vertices; ++i) if (live[i]) {
            index[i]=states.size();
            states.push_back(graph.states[i]);
        }
        adj.resize(states.size());
        for (Id i=0; i<vertices; ++i) if (live[i]) {
            auto& row=adj[index[i]];
            for (Id k=graph.offsets[i]; k<graph.offsets[i+1]; ++k) {
                Id j=graph.links[k];
                if (live[j]) row.push_back(index[j]);
            }
        }
        check();
    }

    void check() {
        for (auto& row : adj) {
            std::sort(row.begin(),row.end());
            require(!row.empty() && std::adjacent_find(row.begin(),row.end())==row.end(),
                    "unexpected dead end or parallel edge");
        }
        require(adj[0][0]==0,"missing padding");
    }

    // Reverse a radial edge, swap high/low and interchange H with L.
    // Both layouts keep the chronological order up to their own shifts.
    static Word reflect(const Center& a, const Center& b, Word u) {
        Word w=0;
        for (int i=0; i<a.p; ++i) {
            int j=(a.index(i)+a.p-b.shift)%a.p;
            auto [h,d]=a.col(i).cut(a.part(u,i));
            w|=Word(b.col(j).code(-d,-h))<<b.offset[j];
        }
        return w;
    }

    static Graph ball(Center& c, int radius) {
        Graph g(c.root,6500000);
        Id start=0;
        for (int r=0; r<radius && start<g.states.size(); ++r) {
            Id stop=g.states.size();
            for (; start<stop; ++start) {
                c.visit(g.states[start],true,[&](Word v){g.link(g.add(v,start));});
                g.offsets.push_back(g.links.size());
            }
        }
        g.offsets.resize(g.states.size()+1,g.links.size());
        return g;
    }

    void join(Center& c, int radius) {
        Center other(c.rules,c.bits,string(c.p,'0'),1);
        other.root=reflect(c,other,c.root);
        auto f=ball(c,radius), r=ball(other,radius);
        vertices=f.states.size()+r.states.size();
        edges=f.links.size()+r.links.size();
        vector<Id> left,right;
        for (Id i=0; i<f.states.size(); ++i) {
            auto it=r.ids.find(reflect(c,other,f.states[i]));
            if (it!=r.ids.end()) {
                left.push_back(i);
                right.push_back(it->second);
            }
        }
        std::unordered_map<Word,Id,Hash> ids;
        auto add=[&](Word w) {
            if (ids.try_emplace(w,states.size()).second) states.push_back(w);
        };
        auto first=f.live(left), second=r.live(right);
        for (Id i=0; i<first.size(); ++i) if (first[i]) add(f.states[i]);
        for (Id i=0; i<second.size(); ++i) if (second[i]) add(reflect(other,c,r.states[i]));
        // Extra arcs between retained vertices are equally good certificates.
        require(!states.empty() && states[0]==c.root,"bad join");
        adj.resize(states.size());
        for (Id i=0; i<states.size(); ++i) c.visit(states[i],true,[&](Word v){
            auto it=ids.find(v);
            if (it!=ids.end()) adj[i].push_back(it->second);
        });
    }

    void multiply(const Vector& x, Vector& y) const {
        for (Id i=0; i<adj.size(); ++i) {
            y[i]=x[adj[i][0]];
            for (size_t j=1; j<adj[i].size(); ++j) y[i]+=x[adj[i][j]];
        }
    }

    // The integer vector is part of the certificate. Rounding between
    // iterations affects only how soon a bracket is found.
    void certify(const Center& c) const {
        const unsigned long scale=1000000000;
        Vector x(states.size(),1), y(states.size());
        for (unsigned i=1; i<=10000; ++i) {
            multiply(x,y);
            if (i%20==0) {
                unsigned long lo=~0ul, hi=0;
                unsigned bits=0;
                for (Id u=0; u<adj.size(); ++u) {
                    require(x[u]>0,"insufficient precision");
                    Integer a=y[u]*scale, q=a/x[u];
                    require(q.fits_ulong_p(),"wide ratio");
                    lo=std::min(lo,q.get_ui());
                    hi=std::max(hi,q.get_ui()+(a!=q*x[u]));
                    bits=std::max(bits,unsigned(mpz_sizeinbase(y[u].get_mpz_t(),2)));
                }
                if (hi-lo<=1) {
                    std::cout<<"G "<<c.b<<' '<<c.bits<<' '<<vertices<<' '<<edges<<' '
                             <<states.size()<<' '<<i<<' '<<lo<<' '<<hi<<' '<<scale<<'\n';
                    for (Id u=0; u<adj.size(); ++u) {
                        std::cout<<u;
                        c.print(states[u],std::cout);
                        std::cout<<" / "<<x[u];
                        for (Id v : adj[u]) std::cout<<' '<<v;
                        std::cout<<'\n';
                    }
                    return;
                }
                if (bits>512) for (Integer& a : y) a>>=bits-512;
            }
            x.swap(y);
        }
        throw std::runtime_error("no spectral bracket obtained");
    }

    void select(const Center& c, int length, int omit, Integer rank) const {
        // Sorted neighbors put paths beginning with 'omit' loops first.
        // Omit nothing if omit=0. Rank -1 asks for the count only.
        require(length>=0 && omit>=0 && rank>=-1,"invalid path request");
        bool output=rank>=0;
        require(!output || Count(length+1u)*adj.size()<=12000000,
                "unranking table too large");
        Vector x(adj.size()), y(adj.size());
        vector<Vector> counts;
        x[0]=1;
        Integer skip=0;
        for (int k=0;; ++k) {
            if (omit && k==length-omit) skip=x[0];
            if (k==length) break;
            if (output) counts.push_back(x);
            multiply(x,y);
            x.swap(y);
        }
        Integer total=x[0]-skip;
        require(rank<total,"index out of range");
        std::cout<<"N "<<total<<'\n';
        if (!output) return;
        rank+=skip;
        Id u=0;
        std::cout<<u;
        c.print(states[u],std::cout);
        std::cout<<'\n';
        for (int k=length-1; k>=0; --k) {
            Id dest=missing;
            for (Id v : adj[u]) {
                if (rank<counts[k][v]) {
                    dest=v;
                    break;
                }
                rank-=counts[k][v];
            }
            require(dest!=missing,"failed to select");
            u=dest;
            std::cout<<u;
            c.print(states[u],std::cout);
            std::cout<<'\n';
        }
        require(u==0 && rank==0,"not a closed path");
    }
};
}  // namespace paired

int main() {
    using namespace paired;
    try {
        char mode;
        int b,radius;
        string bits,carries;
        while (std::cin>>mode) {
            require(bool(std::cin>>b>>bits>>carries>>radius) && b>=2 && b<=32,"invalid orbit job");
            Rules rules(b);
            Center c(rules,bits,carries,0);
            Loops graph(c,radius);
            if (mode=='G') graph.certify(c);
            else if (mode=='U') {
                int length,omit;
                Integer rank;
                require(bool(std::cin>>length>>omit>>rank),"invalid rank query");
                graph.select(c,length,omit,rank);
            } else throw std::runtime_error("unknown operation");
            std::cout.flush();
        }
        require(std::cin.eof(),"malformed input");
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
