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
std::vector<std::vector<Next>> columns(){
 std::vector<std::vector<Next>> table(C*S);
 for(int pending=0;pending<122;pending++)for(int bits=0;bits<16;bits++){
  int q=16*pending+bits,a=bits&1,d=(bits>>1)&1,e=(bits>>2)&1,f=(bits>>3)&1;
  for(int symbol=0;symbol<243;symbol++)for(int mask=0;mask<16;mask++){
   int A=mask&1,D=(mask>>1)&1,E=(mask>>2)&1,F=(mask>>3)&1;
   int low_first=symbol+a-122*A,high_first=symbol+D-122*d;
   int low_second=low_first+high_first+e-122*E;
   int high_second=low_first+high_first+F-122*f;
   if(low_first<0||low_first>=122||high_first<0||high_first>=122||low_second<0||low_second>=122||high_second<0||high_second>=122)continue;
   table[q*243+symbol].push_back({I(A+2*D+4*E+8*F+16*high_second),I(242-low_second-pending)});
  }
 }
 return table;
}
int main(int argc, char** argv) {
    if(argc!=3) return 2;
    int period=std::stoi(argv[1]);
    if(period<1||period>9) return 2;
    auto tab=columns();
    std::vector<U> states;
    std::unordered_map<U,I,Hash> ix;
    std::vector<Edge> edges;
    std::vector<I> roots(1<<period);
    // Rebuild rotations from separately decoded rows, without bit-rotation algebra.
    auto canonical=[&](U q) {
        std::vector<I> rows(period);
        for(int t=0;t<period;t++) { rows[t]=I(q&2047); q>>=11; }
        U best=~U(0); I rotation=0;
        for(int r=0;r<period;r++) {
            U candidate=0;
            for(int t=period-1;t>=0;t--) candidate=(candidate<<11)|rows[(t+r)%period];
            if(candidate<best) { best=candidate; rotation=r; }
        }
        return std::make_pair(best,rotation);
    };
    for(int order=0;order<(1<<period);order++) {
        int mask=(1<<period)-1-order;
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
                auto next=choices[choices.size()-1-j];
                self(self,t+1,next.s,first,target|(U(next.q)<<(11*t)),
                     word|(U(symbol)<<(8*t)));
            }
        };
        for(int order=0;order<S;order++) {
            int first=S-1-order;
            extend(extend,0,first,first,0,0);
        }
    }
    I n=states.size(), m=edges.size();
    std::vector<I> rank(n);
    // DFS detects a reachable cycle by a gray successor; black vertices cache
    // either a reachable cycle or the maximum finite remaining path length.
    std::vector<std::vector<I>> outgoing(n);
    for(auto edge:edges) outgoing[edge.a].push_back(edge.b);
    std::vector<int> color(n);
    std::function<I(I)> visit=[&](I v)->I {
        if(color[v]==1) return LIVE;
        if(color[v]==2) return rank[v];
        color[v]=1; I result=0;
        for(I w:outgoing[v]) {
            I child=visit(w);
            if(child==LIVE) result=LIVE;
            else if(result!=LIVE) result=std::max(result,child+1);
        }
        color[v]=2;
        return rank[v]=result;
    };
    for(I v=0;v<n;v++) visit(v);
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
