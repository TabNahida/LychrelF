// Construct an inductive graph for all windings of a prescribed neutral cut.
// Only the final graph and a homomorphism on its expansion are trusted as
// candidate data. verify_temporal_center.py checks both from digit carries.
#include "paired_graph.hpp"
#include <numeric>
#include <tuple>

namespace temporal {
using namespace paired;
using std::pair;
struct Vertex {
    int phase;
    Id key;
    const Summary* moves;
    vector<int> out;
};
struct Graph {
    vector<Vertex> v;
    size_t edges = 0;

    void add(Center& center, int phase, Id key) {
        v.push_back({phase,key,&center.get(phase,key),{}});
    }
    explicit Graph() = default;
    explicit Graph(Center& c) {
        for (int i=0; i<c.groups; ++i) {
            add(c,i,c.chunk(i,c.root));
            v.back().out.push_back((i+1)%c.groups);
        }
        edges=v.size();
    }
    static Graph strip(Center& c, std::istream& input) {
        // In a two-phase exterior the aligned center uses identical
        // L O H O groups. Their initial labels travel around a ring.
        require(c.groups==1 && c.bits=="0101" && c.shift==3,"strip layout");
        int n=0;
        input>>n;
        require(n>0 && n<=10000,"strip length");
        Graph g;
        for (int j=0; j<n; ++j) {
            Id key=0;
            for (int t=0; t<4; ++t) {
                const auto& col=c.col(t);
                int a,d;
                require(bool(input>>a>>d) && -1<=a && a<col.up && col.bottom<=d && d<=1,
                        "strip coefficients");
                key |= Id(col.code(a,d)) << c.offset[t];
            }
            g.add(c,0,key);
            g.v.back().out.push_back((j+1)%n);
        }
        g.edges=n;
        return g;
    }

    bool has_cap() const {
        vector<int> pending(v.size()), work;
        for (const auto& u : v) for (int j : u.out)
            if (u.moves->cap==v[j].moves->demand) ++pending[j];
        for (int i=0; i<int(v.size()); ++i) if (!pending[i]) work.push_back(i);
        for (size_t k=0; k<work.size(); ++k) {
            const auto& u=v[work[k]];
            for (int j : u.out)
                if (u.moves->cap==v[j].moves->demand && !--pending[j]) work.push_back(j);
        }
        return work.size()!=v.size();
    }

    // Iterative Tarjan. A single temporal period may wind arbitrarily often.
    vector<int> components() const {
        int n=v.size(), time=0, count=0;
        vector<int> active, calls, start(n,-1), low(n), comp(n,-1);
        vector<size_t> cursor(n);
        auto enter = [&](int i) {
            start[i]=low[i]=time++;
            active.push_back(i);
            calls.push_back(i);
        };
        for (int root=0; root<n; ++root) {
            if (start[root]>=0) continue;
            enter(root);
            while (!calls.empty()) {
                int i=calls.back();
                if (cursor[i]<v[i].out.size()) {
                    int j=v[i].out[cursor[i]++];
                    if (start[j]<0) enter(j);
                    else if (comp[j]<0) low[i]=std::min(low[i],start[j]);
                    continue;
                }
                if (low[i]==start[i]) {
                    int j;
                    do {
                        j=active.back();
                        active.pop_back();
                        comp[j]=count;
                    } while (i!=j);
                    ++count;
                }
                calls.pop_back();
                if (!calls.empty()) {
                    int parent=calls.back();
                    low[parent]=std::min(low[parent],low[i]);
                }
            }
        }
        return comp;
    }

    void remap(vector<Vertex>& next, const vector<int>& ids, vector<int>& image) {
        for (int& i : image) if (i>=0) i=ids[i];
        for (size_t i=0; i<v.size(); ++i) if (ids[i]>=0) {
            auto& row=next[ids[i]].out;
            for (int j : v[i].out) row.push_back(ids[j]);
        }
        edges=0;
        for (auto& u : next) {
            std::sort(u.out.begin(),u.out.end());
            u.out.erase(std::unique(u.out.begin(),u.out.end()),u.out.end());
            edges+=u.out.size();
        }
        v.swap(next);
    }
    void trim(vector<int>& image) {
        auto comp=components();
        vector<int> ids(v.size(),-1);
        vector<Vertex> next;
        for (size_t i=0; i<v.size(); ++i) {
            auto& u=v[i];
            std::erase_if(u.out,[&](int j) { return comp[j]!=comp[i]; });
            if (!u.out.empty()) {
                ids[i]=next.size();
                next.push_back({u.phase,u.key,u.moves,{}});
            }
        }
        remap(next,ids,image);
    }
    bool merge(vector<int>& image, bool reverse) {
        vector<vector<int>> rows(v.size());
        for (int i=0; i<int(v.size()); ++i)
            for (int j : v[i].out) rows[reverse ? j : i].push_back(reverse ? i : j);
        vector<int> ids(v.size());
        std::map<std::tuple<int,Id,vector<int>>,int> table;
        vector<Vertex> next;
        for (size_t i=0; i<v.size(); ++i) {
            const auto& u=v[i];
            auto [it,fresh]=table.try_emplace({u.phase,u.key,std::move(rows[i])},next.size());
            ids[i]=it->second;
            if (fresh) next.push_back({u.phase,u.key,u.moves,{}});
        }
        if (v.size()==next.size()) return false;
        remap(next,ids,image);
        return true;
    }

    // Raw child (i,key) retains the source i. The image vector follows it
    // through trimming, quotienting and finally a map into the old graph.
    Graph expand(Center& c, vector<int>& parents, vector<int>& image) const {
        Graph next;
        vector<std::map<Id,int>> options(v.size());
        vector<vector<int>> followers;
        parents.clear();
        for (int i=0; i<int(v.size()); ++i) {
            const auto& u=v[i];
            for (int j : u.out) for (Id key : u.moves->steps[v[j].moves->demand]) {
                if (!c.get(u.phase,key).viable) continue;
                auto [it,fresh]=options[i].try_emplace(key,next.v.size());
                if (fresh) {
                    require(next.v.size()<1000000,"vertex limit, no decision");
                    parents.push_back(i);
                    followers.emplace_back();
                    next.add(c,u.phase,key);
                }
                followers[it->second].push_back(j);
            }
        }
        for (size_t i=0; i<next.v.size(); ++i) {
            auto& u=next.v[i];
            for (int j : followers[i]) for (auto [key,h] : options[j]) {
                if ((u.moves->viable >> next.v[h].moves->demand) & 1) {
                    require(++next.edges<=10000000,"edge limit, no decision");
                    u.out.push_back(h);
                }
            }
        }
        image.resize(next.v.size());
        std::iota(image.begin(),image.end(),0);
        next.trim(image);
        while (next.merge(image,false) || next.merge(image,true)) {}
        return next;
    }

    // Joint color refinement is only a way of finding a candidate map.
    // Equal sizes, equal degrees or unresolved colors cannot certify a return.
    vector<int> match(const Graph& other) const {
        if (other.v.size()!=v.size() || other.edges!=edges || v.empty()) return {};
        int n=v.size();
        vector<int> color(2*n);
        vector<vector<int>> out(2*n), in(2*n);
        std::map<pair<int,Id>,int> init;
        for (int i=0; i<2*n; ++i) {
            const auto& u=i<n ? v[i] : other.v[i-n];
            color[i]=init.try_emplace({u.phase,u.key},init.size()).first->second;
            for (int j : u.out) {
                int h=j+(i>=n ? n : 0);
                out[i].push_back(h);
                in[h].push_back(i);
            }
        }
        int classes=init.size();
        for (int round=0; round<64; ++round) {
            vector<int> refined(2*n);
            std::map<vector<int>,int> table;
            for (int i=0; i<2*n; ++i) {
                vector<int> row{color[i]};
                for (int j : in[i]) row.push_back(color[j]);
                std::sort(row.begin()+1,row.end());
                row.push_back(-1);
                auto k=row.size();
                for (int j : out[i]) row.push_back(color[j]);
                std::sort(row.begin()+k,row.end());
                refined[i]=table.try_emplace(std::move(row),table.size()).first->second;
            }
            color.swap(refined);
            if (table.size()==size_t(n)) {
                vector<int> inv(n,-1), result(n);
                for (int i=0; i<n; ++i) inv[color[i]]=i;
                for (int i=0; i<n; ++i) {
                    result[i]=inv[color[i+n]];
                    if (result[i]<0) return {};
                }
                for (int i=0; i<n; ++i) {
                    const auto& u=v[result[i]];
                    for (int j : other.v[i].out)
                        if (!std::binary_search(u.out.begin(),u.out.end(),result[j])) return {};
                }
                return result;
            }
            if (int(table.size())<=classes || int(table.size())>n) break;
            classes=table.size();
        }
        return {};
    }
    void print(const Center& c, int depth, const vector<int>& parents,
               const vector<int>& image, const vector<int>& map) const {
        std::cout<<"G "<<depth<<' '<<v.size()<<' '<<edges<<'\n';
        for (const auto& u : v) {
            std::cout<<u.phase;
            int begin=c.start[u.phase], end=c.start[u.phase+1];
            for (int i=begin; i<end; ++i) {
                auto [a,d]=c.col(i).cut((u.key>>(c.offset[i]-c.offset[begin])) & c.mask[i]);
                std::cout<<' '<<a<<' '<<d;
            }
            std::cout<<" /";
            for (int j : u.out) std::cout<<' '<<j;
            std::cout<<'\n';
        }
        for (size_t i=0; i<parents.size(); ++i) if (image[i]>=0)
            std::cout<<parents[i]<<' '<<map[image[i]]<<'\n';
        std::cout<<"END\n";
    }
};
} // namespace temporal

int main() try {
    int b,odd;
    std::string bits,carries;
    while (std::cin>>b>>bits>>carries>>odd) {
        paired::require(b>=2 && b<=32,"base out of range");
        paired::Rules rules(b);
        bool strip=carries=="strip";
        paired::Center center(rules,bits,strip ? "0000" : carries,odd);
        auto current=strip ? temporal::Graph::strip(center,std::cin) : temporal::Graph(center);
        std::vector<int> parents, image;
        for (int depth=0; ; ++depth) {
            paired::require(depth<50,"depth limit, no decision");
            paired::require(!current.has_cap(),"possible cap, no exclusion");
            auto next=current.expand(center,parents,image);
            auto match=current.match(next);
            if (!match.empty()) {
                current.print(center,depth,parents,image,match);
                break;
            }
            current=std::move(next);
        }
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
