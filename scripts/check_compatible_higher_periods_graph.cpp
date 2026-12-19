// Independent literal-column reconstruction of the complete period-four graph.
// No producer source or arithmetic is imported. Graph traversal and serialization
// intentionally use the same canonical conventions for a byte-for-byte check.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using U = std::uint64_t;
using I = std::uint32_t;
constexpr int BASE=122, PERIOD=4, SYMBOLS=243, CARRIES=1952;
struct Next { I target, symbol; };
struct Edge { I source, target; U word; };
static_assert(sizeof(Edge)==16, "compact edge layout required");

std::vector<std::vector<Next>> columns() {
    std::vector<std::vector<Next>> table(CARRIES*SYMBOLS);
    for(int q=0;q<CARRIES;++q) {
        int a=q&1,d=(q>>1)&1,e=(q>>2)&1,f=(q>>3)&1,pending=q>>4;
        for(int x=0;x<SYMBOLS;++x) {
            for(int bits=0;bits<16;++bits) {
                int A=bits&1,D=(bits>>1)&1,E=(bits>>2)&1,F=(bits>>3)&1;
                int u=x+a-BASE*A,v=x+D-BASE*d;
                int low=u+v+e-BASE*E,high=u+v+F-BASE*f;
                if(u<0||u>=BASE||v<0||v>=BASE||low<0||low>=BASE||high<0||high>=BASE) continue;
                table[q*SYMBOLS+x].push_back({I(bits+16*high),I(low+pending)});
            }
            auto& choices=table[q*SYMBOLS+x];
            std::sort(choices.begin(),choices.end(),[](Next l,Next r){
                return l.symbol!=r.symbol ? l.symbol<r.symbol : l.target<r.target;
            });
        }
    }
    return table;
}

int main(int argc,char** argv) {
    try {
        if(argc!=3) throw std::invalid_argument("binary_path summary_path");
        I endian=1;
        if(*reinterpret_cast<unsigned char*>(&endian)!=1) throw std::runtime_error("little-endian host required");
        auto table=columns();
        std::vector<U> states;
        std::unordered_map<U,I> index;
        std::vector<Edge> edges;
        for(int mask=0;mask<16;++mask) {
            U q=0;
            for(int phase=0;phase<PERIOD;++phase)
                q|=U((mask>>phase)&1 ? 28 : 4)<<(11*phase);
            index.emplace(q,states.size());states.push_back(q);
        }
        for(I source=0;source<states.size();++source) {
            U carry=states[source];
            auto extend=[&](auto&& self,int phase,int symbol,int first,U target,U word)->void {
                if(phase==PERIOD) {
                    if(symbol!=first) return;
                    auto found=index.emplace(target,I(states.size()));
                    if(found.second) states.push_back(target);
                    edges.push_back({source,found.first->second,word});
                    return;
                }
                int q=(carry>>(11*phase))&2047;
                for(auto next:table[q*SYMBOLS+symbol])
                    self(self,phase+1,next.symbol,first,target|(U(next.target)<<(11*phase)),
                         word|(U(symbol)<<(8*phase)));
            };
            for(int symbol=0;symbol<SYMBOLS;++symbol) extend(extend,0,symbol,symbol,0,0);
        }
        const I n=states.size(),m=edges.size();
        std::vector<I> degree(n,0),out(n+1,0),back(n+1,0),rank(n,0),queue;
        for(auto edge:edges) {++degree[edge.source];++out[edge.source+1];++back[edge.target+1];}
        for(I i=1;i<=n;++i) {out[i]+=out[i-1];back[i]+=back[i-1];}
        std::vector<I> incoming(m),cursor=back;
        for(auto edge:edges) incoming[cursor[edge.target]++]=edge.source;
        for(I i=0;i<n;++i) if(!degree[i]) queue.push_back(i);
        for(I at=0;at<queue.size();++at) {
            I target=queue[at];
            for(I k=back[target];k<back[target+1];++k) {
                I source=incoming[k];rank[source]=std::max(rank[source],rank[target]+1);
                if(!--degree[source]) queue.push_back(source);
            }
        }
        for(I source=0;source<n;++source) {
            I maximum=0;bool continuing=false;
            for(I k=out[source];k<out[source+1];++k) {
                I target=edges[k].target;
                continuing|=degree[target]>0;
                if(!degree[source]) {
                    if(degree[target]) throw std::runtime_error("dead vertex reaches live vertex");
                    maximum=std::max(maximum,rank[target]+1);
                }
            }
            if(bool(degree[source])!=continuing||(!degree[source]&&rank[source]!=maximum))
                throw std::runtime_error("incorrect exact rank partition");
        }
        std::vector<std::set<I>> layers(1);
        for(I root=0;root<16;++root) layers.back().insert(root);
        for(int depth=0;depth<17;++depth) {
            std::set<I> following;
            for(I source:layers.back())
                for(I k=out[source];k<out[source+1];++k) following.insert(edges[k].target);
            layers.push_back(std::move(following));
        }
        I maximum_dead_rank=0;
        for(I i=0;i<n;++i) if(!degree[i]) maximum_dead_rank=std::max(maximum_dead_rank,rank[i]);
        U nn=n,mm=m;
        std::ofstream binary(argv[1],std::ios::binary);
        binary.write(reinterpret_cast<char*>(&nn),8);binary.write(reinterpret_cast<char*>(&mm),8);
        binary.write(reinterpret_cast<char*>(states.data()),8*U(n));
        binary.write(reinterpret_cast<char*>(edges.data()),16*U(m));
        for(I i=0;i<n;++i) if(degree[i]) rank[i]=UINT32_MAX;
        binary.write(reinterpret_cast<char*>(rank.data()),4*U(n));
        if(!binary) throw std::runtime_error("binary output failed");
        std::ofstream output(argv[2]);
        output<<"{\"states_count\":"<<n<<",\"edges_count\":"<<m<<",\"maximum_dead_rank\":"<<maximum_dead_rank<<",\"live_states\":[";
        bool comma=false;
        for(I i=0;i<n;++i) if(degree[i]) {
            if(comma) output<<',';comma=true;output<<'['<<i<<','<<states[i]<<']';
        }
        output<<"],\"live_edges\":[";comma=false;
        for(auto edge:edges) if(degree[edge.source]&&degree[edge.target]) {
            if(comma) output<<',';comma=true;
            output<<'['<<edge.source<<','<<edge.target<<','<<edge.word<<']';
        }
        output<<"],\"prefix_layers\":[";
        for(unsigned i=0;i<layers.size();++i) {
            if(i) output<<',';output<<'[';comma=false;
            for(I source:layers[i]) {if(comma) output<<',';comma=true;output<<source;}
            output<<']';
        }
        output<<"],\"last_layer_dead_ranks\":[";comma=false;
        for(I source:layers.back()) if(!degree[source]) {
            if(comma) output<<',';comma=true;output<<'['<<source<<','<<rank[source]<<']';
        }
        output<<"],\"complete\":true,\"state_cap_used\":false}\n";
        if(!output) throw std::runtime_error("summary output failed");
        std::cout<<"complete "<<n<<' '<<m<<'\n';
    } catch(const std::exception& error) {std::cerr<<error.what()<<'\n';return 2;}
}
