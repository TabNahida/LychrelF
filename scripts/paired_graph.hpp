// Exact coefficient equations for paired periodic strips.
// The independent carry-based implementation is audit_paired_periods.cpp.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace paired {
using Word = __uint128_t;
using Id = std::uint32_t;
using Count = std::uint64_t;
using std::string;
using std::vector;
constexpr Word outside = ~Word(0);
constexpr Id missing = ~Id(0);
constexpr int max_period = 48;

inline void require(bool ok, const char* failure) {
    if (!ok) throw std::runtime_error(failure);
}
struct Hash {
    size_t operator()(Word word) const {
        Count key = Count(word)*0x9e3779b97f4a7c15ULL + Count(word>>64)*0xbf58476d1ce4e5b9ULL;
        return key ^ (key>>31);
    }
};

enum Mode { O, H, L };
struct Cut { int a, d; };
struct Move { int sum, next, high, low; };

// One radial step in the coefficient identity
// S(M) + a*b^|M| + d = down * [N].
struct Column {
    int b, up, down, bottom, count, width;
    vector<vector<vector<Move>>> edges;

    int code(int a, int d) const { return (a+1)*(2-bottom)+d-bottom; }
    Cut cut(int key) const { return {key/(2-bottom)-1, key%(2-bottom)+bottom}; }
    int neutral(int c) const { return code(up*c-1, 1-down*(1-c)); }

    Column(int base, Mode mode): b(base), up(mode==H ? b : 1), down(mode==L ? b : 1),
        bottom(1-down), count((up+1)*(down+1)), width(std::bit_width(unsigned(count-1))),
        edges(count,vector<vector<Move>>(2*b-1)) {
        for (int k=0; k<count; ++k) {
            auto [a,d]=cut(k);
            for (int q=0; q<=2*b-2; ++q) for (int y=0; y<b; ++y) {
                int A=q+b*a-up*y;
                if (A < -1 || A>=up) continue;
                for (int x=0; x<b; ++x) {
                    int t=q+d-down*x;
                    if (t%b || t/b<bottom || t/b>1) continue;
                    edges[k][q].push_back({x+y, code(A,t/b), y, x});
                }
            }
        }
    }
};

struct Rules {
    int b;
    std::array<Column,3> columns;
    explicit Rules(int base): b(base), columns{Column(b,O),Column(b,H),Column(b,L)} {}
};

struct Layout {
    const Rules& rules;
    int b, p, shift=0, growth=0, width=0;
    string bits;
    std::array<Mode,max_period> mode{};
    std::array<int,max_period+1> offset{};
    std::array<unsigned,max_period> mask{};
    const Column& col(int i) const { return rules.columns[mode[i]]; }
    int index(int i) const { return (i+shift)%p; }
    int part(Word u,int i) const { return int(u>>offset[i]) & mask[i]; }

    Layout(const Rules& r, const string& schedule, int odd=-1, bool single_run=false):
        rules(r), b(r.b), p(schedule.size()), bits(schedule) {
        require(p>0 && p<=max_period && bits.find_first_not_of("01")==string::npos,
                "bad schedule");
        growth=std::count(bits.begin(),bits.end(),'1');
        require(growth>0 && (growth%2==0 || (single_run && odd==-1)), "invalid growth");
        require(odd>=-1 && odd<=1, "bad parity");
        for (int i=0; i<p; ++i) if (bits[i]=='1') {
            mode[i]=odd==1 ? L : H;
            if (odd>=0) odd^=1;
        }
        // The first low shift begins the first independent temporal group.
        if (odd>=0) {
            while (mode[shift]!=L) ++shift;
            std::rotate(mode.begin(),mode.begin()+shift,mode.begin()+p);
        }
        for (int i=0; i<p; ++i) {
            int n=col(i).width;
            offset[i]=width;
            width+=n;
            mask[i]=(1u<<n)-1;
        }
        offset[p]=width;
        require(width<128,"packed schedule limit");
    }

    Word neutral(const string& carries) const {
        require(int(carries.size())==p && carries.find_first_not_of("01")==string::npos,
                "bad carry vector");
        Word w=0;
        for (int i=0; i<p; ++i)
            w |= Word(col(i).neutral(carries[index(i)]-'0')) << offset[i];
        return w;
    }

    void print(Word w, std::ostream& output) const {
        for (int phase=0; phase<p; ++phase) {
            int i=(phase+p-shift)%p;
            auto [a,d]=col(i).cut(part(w,i));
            output << ' ' << a << ' ' << d;
        }
    }
};

struct Graph {
    vector<Word> states;
    vector<Id> prior;
    vector<Id> offsets{0}, links;
    std::unordered_map<Word,Id,Hash> ids;
    Id limit;

    Graph(Word root, Id bound): limit(bound) { add(root,missing); }
    Id add(Word v, Id parent) {
        auto [it,fresh]=ids.try_emplace(v,states.size());
        if (fresh) {
            require(states.size()<limit,"state limit, no decision");
            states.push_back(v);
            prior.push_back(parent);
        }
        return it->second;
    }

    void link(Id j) {
        require(links.size()<250000000,"edge limit, no decision");
        links.push_back(j);
    }
    vector<Word> path(Id v) const {
        vector<Word> result;
        for (;v!=missing;v=prior[v]) result.push_back(states[v]);
        std::reverse(result.begin(),result.end());
        return result;
    }

    // Mark vertices from which one of the designated states can be reached.
    vector<unsigned char> live(vector<Id> work) const {
        Id n=states.size();
        require(offsets.size()==n+1,"incomplete graph");
        vector<Id> head(n+1), rev(links.size());
        for (Id t : links) ++head[t+1];
        for (Id i=0; i<n; ++i) head[i+1]+=head[i];
        vector<Id> cursor=head;
        for (Id i=0; i<n; ++i)
            for (Id j=offsets[i]; j<offsets[i+1]; ++j) rev[cursor[links[j]]++]=i;
        vector<unsigned char> mark(n);
        for (Id v : work) mark[v]=1;
        for (size_t j=0; j<work.size(); ++j) {
            Id v=work[j];
            for (Id h=head[v]; h<head[v+1]; ++h) {
                Id u=rev[h];
                if (!mark[u]) {
                    mark[u]=1;
                    work.push_back(u);
                }
            }
        }
        return mark;
    }
};

// A group starts with L and ends immediately before the following L.
// Group summaries are shared across all radial depths of one search.
struct Summary {
    int demand, cap=-1;
    Count viable=0;
    vector<vector<Id>> steps;
    explicit Summary(int b): demand(0), steps(2*b-1) {}
};

struct Center: Layout {
    int groups=0;
    Word root;
    std::array<int,max_period+1> start{};
    std::array<std::unordered_map<Id,Summary>,max_period> cache;
    struct Option { Word cut; int demand; Count ready; };
    std::array<vector<Option>,max_period> options;

    Center(const Rules& r, const string& o, const string& c, int odd): Layout(r,o,odd) {
        require(odd>=0 && b<=32,"unsupported center");
        root=neutral(c);
        for (int i=0; i<p; ++i) if (mode[i]==L) start[groups++]=i;
        start[groups]=p;
        for (int j=0; j<groups; ++j)
            require(offset[start[j+1]]-offset[start[j]]<32,"wide group");
    }

    Id chunk(int j, Word u) const {
        int low=offset[start[j]], high=offset[start[j+1]];
        return Id(u>>low) & ((1u<<(high-low))-1);
    }

    const Summary& get(int j, Id value) {
        auto [it,fresh]=cache[j].try_emplace(value,b);
        Summary& info=it->second;
        if (!fresh) return info;
        int begin=start[j], end=start[j+1], pos=offset[begin];
        auto key = [&](int i){return int((value>>(offset[i]-pos)) & mask[i]);};
        auto [a,d]=col(begin).cut(key(begin));
        // q+d is a multiple of b, and the high digit must be legal.
        info.demand=(d==1 || d==1-b) ? b-1 : -b*a-d;
        int required=-b*a-d;
        if (required==info.demand && required%2==0) {
            int z=0, size=1;
            bool ok=true;
            for (int i=begin+1; i<end; ++i) {
                Cut s=col(i).cut(key(i));
                z=2*z+size*s.a+s.d;
                if (mode[i]==H) size=b;
                if (z<0 || z>=size) {ok=false;break;}
            }
            if (ok) info.cap=2*z;
        }
        if (info.cap>=0) info.viable=Count(1)<<info.cap;
        auto rec = [&](auto&& extend,int i,int q,Id word)->void {
            if (i==end) {
                info.viable|=Count(1)<<q;
                info.steps[q].push_back(word);
                return;
            }
            for (auto v : col(i).edges[key(i)][q])
                extend(extend,i+1,v.sum,word | (Id(v.next)<<(offset[i]-pos)));
        };
        rec(rec,begin,info.demand,0);
        return info;
    }

    template<class F> bool visit(Word u, bool expand, F emit) {
        const Summary* rows[max_period];
        for (int j=0; j<groups; ++j) rows[j]=&get(j,chunk(j,u));
        bool cap=true;
        for (int j=0; j<groups; ++j) {
            int target=rows[(j+1)%groups]->demand;
            cap &= rows[j]->cap==target;
            expand &= !rows[j]->steps[target].empty();
        }
        if (!expand) return cap;

        for (int j=0; j<groups; ++j) {
            auto& out=options[j];
            out.clear();
            int target=rows[(j+1)%groups]->demand;
            for (Id next : rows[j]->steps[target]) {
                const Summary& s=get(j,next);
                if (s.viable) out.push_back({Word(next)<<offset[start[j]],s.demand,s.viable});
            }
            if (out.empty()) return cap;
        }
        // Prune a candidate only when at least one group cannot
        // possibly be followed by another pair or a terminal gap.
        auto join = [&](auto&& rec, int j, Word v, int q0, Count allowed)->void {
            if (j==groups) {
                if (allowed>>q0 & 1) emit(v);
                return;
            }
            for (auto e : options[j]) if (allowed>>e.demand & 1)
                rec(rec,j+1,v|e.cut,j ? q0 : e.demand,e.ready);
        };
        join(join,0,0,0,~Count(0));
        return cap;
    }

    vector<Count> levels, cap_counts;
    vector<Id> caps;

    // In shortest mode finish the first successful layer. Exhaustive
    // mode also keeps all edges for trimming and orbit enumeration.
    void run(Graph& graph, bool exhaust) {
        require(graph.states.size()==1 && graph.states[0]==root,"invalid center root");
        for (Id i=0; i<graph.states.size();) {
            Id stop=graph.states.size();
            levels.push_back(stop-i);
            Count hits=0;
            for (; i<stop; ++i) {
                bool ok=visit(graph.states[i],exhaust || !hits,[&](Word v) {
                    graph.link(graph.add(v,i));
                });
                graph.offsets.push_back(graph.links.size());
                if (ok) {
                    ++hits;
                    caps.push_back(i);
                }
            }
            cap_counts.push_back(hits);
            if (!exhaust && hits) return;
        }
    }
};
}  // namespace paired
