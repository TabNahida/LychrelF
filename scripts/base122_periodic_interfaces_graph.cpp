// Complete rotation-quotient graphs for temporal periods 1 through 9.
// Each output contains all roots, canonical carry tuples, ranks and labelled edges.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>
using U = unsigned __int128;
using I = uint32_t;
constexpr int B=122, S=243, C=1952;
constexpr I LIVE=UINT32_MAX;
struct Hash { size_t operator()(U x) const {
    return uint64_t(x)^uint64_t(x>>64)*0x9e3779b97f4a7c15ULL;
}};
struct Next { I q,s; };
struct Edge { I a,b; U word; I rotation; };
void put(std::ostream& out, U value, int bytes) {
    for(int i=0;i<bytes;i++) { out.put(char(value&255)); value>>=8; }
}
std::vector<std::vector<Next>> columns(){std::vector<std::vector<Next>>t(C*S);for(int q=0;q<C;q++){int a=q&1,d=(q>>1)&1,e=(q>>2)&1,f=(q>>3)&1,p=q>>4;for(int x=0;x<S;x++){int A=(x+a)/B,u=(x+a)%B;for(int D=0;D<2;D++){int v=x+D-B*d;if(v<0||v>=B)continue;int E=(u+v+e)/B,lo=(u+v+e)%B;for(int F=0;F<2;F++){int hi=u+v+F-B*f;if(hi>=0&&hi<B)t[q*S+x].push_back({I(A+2*D+4*E+8*F+16*hi),I(242-lo-p)});}}}}return t;}
int main(int argc, char** argv) {
    if(argc!=3) return 2;
    int period=std::stoi(argv[1]);
    if(period<1||period>9) return 2;
    auto tab=columns();
    std::vector<U> states;
    std::unordered_map<U,I,Hash> ix;
    std::vector<Edge> edges;
    std::vector<I> roots(1<<period);
    auto canonical=[&](U q) {
        U best=q, mask=(U(1)<<(11*period))-1; I rotation=0;
        for(int r=1;r<period;r++) {
            U candidate=((q>>(11*r))|(q<<(11*(period-r))))&mask;
            if(candidate<best) { best=candidate; rotation=r; }
        }
        return std::make_pair(best,rotation);
    };
    for(int order=0;order<(1<<period);order++) {
        int mask=order;
        U q=0;
        for(int t=0;t<period;t++) q|=U((mask>>t)&1?171:147)<<(11*t);
        q=canonical(q).first;
        auto added=ix.emplace(q,states.size());
        if(added.second) states.push_back(q);
        roots[mask]=added.first->second;
    }
    for(I source=0;source<states.size();source++) {
        if(states.size()>1000000||edges.size()>5000000) return 3;
        U carry=states[source];
        auto extend=[&](auto&& self,int t,int symbol,int first,U target,U word)->void {
            if(t==period) {
                if(symbol!=first) return;
                auto normalized=canonical(target);
                auto added=ix.emplace(normalized.first,states.size());
                if(added.second) states.push_back(normalized.first);
                edges.push_back({source,added.first->second,word,normalized.second});
                return;
            }
            I row=I((carry>>(11*t))&2047);
            const auto& choices=tab[row*S+symbol];
            for(size_t j=0;j<choices.size();j++) {
                auto next=choices[j];
                self(self,t+1,next.s,first,target|(U(next.q)<<(11*t)),
                     word|(U(symbol)<<(8*t)));
            }
        };
        for(int order=0;order<S;order++) {
            int first=order;
            extend(extend,0,first,first,0,0);
        }
    }
    I n=states.size(), m=edges.size();
    std::vector<I> rank(n);
    // Sink elimination computes longest finite paths and leaves all live vertices.
    std::vector<I> degree(n), back(n+1), queue;
    for(auto e:edges) { degree[e.a]++; back[e.b+1]++; }
    for(I i=1;i<=n;i++) back[i]+=back[i-1];
    auto cursor=back;
    std::vector<I> incoming(m);
    for(auto e:edges) incoming[cursor[e.b]++]=e.a;
    for(I i=0;i<n;i++) if(!degree[i]) queue.push_back(i);
    for(I at=0;at<queue.size();at++) {
        I v=queue[at];
        for(I j=back[v];j<back[v+1];j++) {
            I u=incoming[j]; rank[u]=std::max(rank[u],rank[v]+1);
            if(!--degree[u]) queue.push_back(u);
        }
    }
    for(I i=0;i<n;i++) if(degree[i]) rank[i]=LIVE;
    // Canonical serialization removes all dependence on discovery order.
    std::vector<I> order(n), remap(n);
    std::iota(order.begin(),order.end(),0);
    std::sort(order.begin(),order.end(),[&](I a,I b){return states[a]<states[b];});
    for(I i=0;i<n;i++) remap[order[i]]=i;
    for(auto& e:edges) { e.a=remap[e.a]; e.b=remap[e.b]; }
    std::sort(edges.begin(),edges.end(),[](const Edge& a,const Edge& b) {
        return std::tie(a.a,a.b,a.word,a.rotation)<std::tie(b.a,b.b,b.word,b.rotation);
    });
    std::ofstream out(argv[2],std::ios::binary);
    out.write("B122PI1\0",8);
    for(I value:{I(period),n,m,I(roots.size())}) put(out,value,4);
    for(I root:roots) put(out,remap[root],4);
    for(I v:order) { put(out,states[v],16); put(out,rank[v],4); }
    for(auto e:edges) {
        put(out,e.a,4); put(out,e.b,4); put(out,e.word,16); put(out,e.rotation,4);
    }
    if(!out) return 4;
    std::cout<<"complete period="<<period<<" vertices="<<n<<" edges="<<m<<"\n";
}
