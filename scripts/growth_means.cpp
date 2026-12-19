// Cycle means of the unrestricted projected ordinary addition graph.
// Binary output contains topological component ranks, two integer potentials
// and extremal closed walks. No numerical eigenvalue computation is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace growth {
using std::vector;
using Int = std::int64_t;
using Id = std::int32_t;
void require(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}
template<class T> void emit(const T& value) {
    std::cout.write(reinterpret_cast<const char*>(&value),sizeof(T));
}
template<class T> void block(const vector<T>& data) {
    emit(Id(data.size()));
    std::cout.write(reinterpret_cast<const char*>(data.data()),sizeof(T)*data.size());
}

struct Edge {
    Id to=-1;
    int alpha=0;
    bool beta=false, overflow=false;
};
using Graph = vector<std::array<Edge,2>>;

// Vertices retain only mirrored sums. Incoming high carry selects a row
// entry. The old entry determines the new low carry and deferred digit.
Graph extend(int b, const Graph& graph) {
    int w=2*b-1;
    bool first=graph.empty();
    size_t n=first ? w-1 : w*graph.size();
    require(n<=16000000,"width limit, no decision");
    Graph result(n);
    for (int i=0; i<int(n); ++i) {
        int q=first ? i+1 : i%w;
        for (int h=0; h<=1; ++h) {
            int H=(q+h)/b;
            Edge e=first ? Edge{0,0,false,bool(H)} : graph[i/w][H];
            if (e.to<0) continue;
            int x=(q+e.beta)%b;
            int y=e.overflow ? e.alpha+H : q+b*e.alpha+h;
            require(y>=int(first) && y<b,"invalid high digit");
            int target=first ? x+y-1 : e.to*w+x+y;
            require(target>=0 && target<int(n),"target out of range");
            result[i][h]={target,e.overflow ? q-b*H : -h,q+e.beta>=b,e.overflow};
        }
    }
    return result;
}

// Component identifiers are emitted in sink-first order. The verifier
// discards an edge only after checking a strict decrease of this number.
void reduce(Graph& graph) {
    Id n=graph.size(), time=0, next=0;
    vector<Id> stack, path, start(n), low(n), ranks(n,-1);
    vector<unsigned char> index(n);
    auto enter=[&](int i) {
        stack.push_back(i);
        path.push_back(i);
        low[i]=start[i]=++time;
    };
    for (int i=0; i<n; ++i) if (!start[i]) {
        enter(i);
        while (!path.empty()) {
            int u=path.back();
            if (index[u]<2) {
                int v=graph[u][index[u]++].to;
                if (v<0) continue;
                if (!start[v]) enter(v);
                else if (ranks[v]<0) low[u]=std::min(low[u],start[v]);
                continue;
            }
            if (low[u]==start[u]) {
                int v;
                do {
                    v=stack.back();
                    stack.pop_back();
                    ranks[v]=next;
                } while (v!=u);
                ++next;
            }
            path.pop_back();
            if (!path.empty()) {
                int p=path.back();
                low[p]=std::min(low[p],low[u]);
            }
        }
    }
    block(ranks);
    Id kept=0;
    for (int u=0; u<n; ++u) {
        auto& row=graph[u];
        for (Edge& e : row) if (e.to>=0 && ranks[u]!=ranks[e.to]) {
            require(ranks[u]>ranks[e.to],"rank ordering");
            e.to=-1;
        }
        start[u]=-1;
        if (row[0].to<0 && row[1].to<0) continue;
        start[u]=kept;
        graph[kept++]=row;
    }
    require(kept>0,"empty projected graph");
    graph.resize(kept);
    for (auto& row : graph) for (Edge& e : row) if (e.to>=0) {
        e.to=start[e.to];
        require(e.to>=0,"dropped endpoint");
    }
}

struct Parent { Id from; int bit; };
struct Mean {
    // For sign +1 maximize the density, for sign -1 minimize it.
    Id p,q=1;
    int sign;
    vector<Int> potential;
    vector<Id> cycle;

    Mean(const Graph& g, int orientation): p(orientation>0 ? 0 : 1),
        sign(orientation), potential(g.size()) {
        int n=g.size();
        vector<Parent> prev(n);
        vector<int> mark(n);
        for (int step=0; step<1000; ++step) {
            std::fill(prev.begin(),prev.end(),Parent{-1,0});
            std::fill(potential.begin(),potential.end(),0);
            for (int pass=1; ; ++pass) {
                require(pass<=n+32,"relaxation limit, no decision");
                bool changed=false;
                for (int i=0; i<n; ++i) for (int h=0; h<2; ++h) {
                    auto& e=g[i][h];
                    if (e.to<0) continue;
                    Int value=potential[i]+sign*(q*e.overflow-p);
                    if (potential[e.to]>=value) continue;
                    potential[e.to]=value;
                    prev[e.to]={i,h};
                    changed=true;
                }
                if (!changed) {
                    require(!cycle.empty(),"missing extremal cycle");
                    return;
                }
                if (pass%16) continue;
                // Every strictly better predecessor cycle raises the lower
                // estimate for the oriented optimum. Its edges give a witness.
                std::fill(mark.begin(),mark.end(),-1);
                bool found=false;
                for (int i=0; i<n; ++i) if (mark[i]<0) {
                    int v=i;
                    while (v>=0 && mark[v]<0) {
                        mark[v]=i;
                        v=prev[v].from;
                    }
                    if (v<0 || mark[v]!=i) continue;
                    int a=0,d=0,u=v;
                    do {
                        auto [s,h]=prev[u];
                        a+=g[s][h].overflow;
                        ++d;
                        u=s;
                    } while (u!=v);
                    if (sign*(Int(a)*q-Int(p)*d)<=0) continue;
                    int div=std::gcd(a,d);
                    p=a/div;
                    q=d/div;
                    cycle.clear();
                    do {
                        auto [s,h]=prev[u];
                        cycle.push_back(2*s+h);
                        u=s;
                    } while (u!=v);
                    std::reverse(cycle.begin(),cycle.end());
                    found=true;
                }
                if (found) break;
            }
        }
        throw std::runtime_error("iteration limit, no decision");
    }
    void print() const {
        emit(p);
        emit(q);
        block(potential);
        block(cycle);
    }
};

void run(Id b, Id depth) {
    require(b>=2 && b<=2000 && depth>=1 && depth<=48,"parameters out of range");
    emit(Id(0x4c594746));
    emit(b);
    emit(depth);
    Graph graph;
    for (int t=0; t<depth; ++t) {
        graph=extend(b,graph);
        reduce(graph);
    }
    for (int s : {-1,1}) Mean(graph,s).print();
    require(bool(std::cout),"binary output");
}
} // namespace growth

int main(int argc, char** argv) try {
    growth::require(argc==3,"expected base and depth");
    growth::run(std::stoi(argv[1]),std::stoi(argv[2]));
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
