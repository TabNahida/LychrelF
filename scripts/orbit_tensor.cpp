// Determine the independent interfaces for literal phase-zero words.
// Edges carry one digit pair, with no hidden phases supplied as input.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using List = std::vector<int>;
using Supports = std::vector<List>;
using Graph = std::vector<std::vector<std::pair<int,int>>>;
using Matrix = std::map<int,List>;

void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

void normalize(List& v) {
    std::sort(v.begin(),v.end());
    require(std::adjacent_find(v.begin(),v.end())==v.end(),"ambiguous word");
}

List step(const Graph& g, const List& v, int label) {
    List out;
    for (int i : v) for (auto [j,a] : g[i]) if (a==label) out.push_back(j);
    normalize(out);
    return out;
}

Matrix next(const Graph& g, const Matrix& m, int label) {
    Matrix out;
    for (const auto& [u,v] : m) {
        List w=step(g,v,label);
        if (!w.empty()) out.emplace(u,std::move(w));
    }
    return out;
}

Supports orbit(const Graph& g, const List& start) {
    Supports queue{start};
    std::set<List> seen{start};
    for (size_t i=0; i<queue.size(); ++i) {
        std::map<int,List> rows;
        for (int v : queue[i]) for (auto [w,label] : g[v]) rows[label].push_back(w);
        for (auto& [a,t] : rows) {
            normalize(t);
            if (seen.insert(t).second) {
                require(queue.size()<1000000,"subset limit");
                queue.push_back(std::move(t));
            }
        }
    }
    return queue;
}

// Shortest path returning to 0 with a nonloop first edge. Use the
// labels as a bridge when neutral padding alone has rank > 1.
List excursion(const Graph& g, const Graph& reverse) {
    List seen(g.size(),-1), work{0};
    seen[0]=0;
    for (size_t k=0; k<work.size(); ++k) {
        int i=work[k];
        for (auto [j,a] : reverse[i]) if (seen[j]<0) {
            work.push_back(j);
            seen[j]=seen[i]+1;
        }
    }
    require(work.size()==g.size(),"not strongly connected");
    List path{0};
    int i=0;
    do {
        int v=-1;
        for (auto [j,a] : g[i])
            if ((j || i) && (v<0 || seen[j]<seen[v])) v=j;
        require(v>=0,"no return");
        i=v;
        path.push_back(i);
    } while (i);
    return path;
}

void print(const List& row) {
    for (int v : row) std::cout<<' '<<v;
    std::cout<<'\n';
}

// Eliminate a unit of a short row, preferring a column of low degree.
// Success certifies rank over every field. Failure is inconclusive.
void eliminate(int n, const Supports& left, const Supports& right) {
    int height=left.size(), width=right.size();
    Supports incidence(n);
    for (int j=0; j<width; ++j) for (int v : right[j]) incidence[v].push_back(j);
    std::vector<std::map<int,int>> rows(height);
    std::vector<std::set<int>> columns(width);
    std::set<std::pair<int,int>> pending;
    for (int i=0; i<height; ++i) {
        for (int v : left[i]) for (int j : incidence[v]) {
            require(rows[i].emplace(j,1).second,"intersection not unique");
            columns[j].insert(i);
        }
        if (!rows[i].empty()) pending.emplace(rows[i].size(),i);
    }
    while (!pending.empty()) {
        int i=pending.begin()->second;
        pending.erase(pending.begin());
        int j=-1;
        for (auto [h,v] : rows[i])
            if ((v==1 || v==-1) && (j<0 || columns[h].size()<columns[j].size())) j=h;
        if (j<0) continue;
        std::cout<<"P "<<i<<' '<<j<<'\n';
        for (auto [h,v] : rows[i]) columns[h].erase(i);
        auto affected=columns[j];
        for (int x : affected) {
            int scale=rows[x].at(j)*rows[i].at(j);
            pending.erase({int(rows[x].size()),x});
            for (auto [h,v] : rows[i]) {
                std::int64_t w=rows[x][h]-std::int64_t(scale)*v;
                require(-1000000<=w && w<=1000000,"pivot growth");
                if (w) {
                    rows[x][h]=int(w);
                    columns[h].insert(x);
                } else {
                    rows[x].erase(h);
                    columns[h].erase(x);
                }
            }
            if (!rows[x].empty()) pending.emplace(rows[x].size(),x);
        }
        rows[i].clear();
    }
    for (const auto& row : rows) require(row.empty(),"unit pivot stalled");
}

void certify(int n, int count) {
    require(n>1 && n<=1000000 && count>=n && count<=10000000,"invalid graph size");
    Graph g(n), reverse(n);
    int z=-1;
    for (int s=0; s<count; ++s) {
        int i,j,a;
        require(bool(std::cin>>i>>j>>a) && i>=0 && i<n && j>=0 && j<n && a>=0,"bad arc");
        g[i].emplace_back(j,a);
        reverse[j].emplace_back(i,a);
        if (!i && !j) z=a;
    }
    require(z>=0,"no root loop");
    auto path=excursion(g,reverse);
    Matrix m;
    for (int i=0; i<n; ++i) m[i]={i};
    int t=1;
    m=next(g,m,z);
    while (true) {
        auto q=next(g,m,z);
        if (m==q) break;
        m.swap(q);
        require(++t<100,"unstable neutral power");
    }
    List left=m.at(0),right;
    for (const auto& [u,v] : m)
        if (std::binary_search(v.begin(),v.end(),0)) right.push_back(u);
    Matrix rank_one;
    for (int u : right) rank_one[u]=left;
    bool bridge=m!=rank_one;
    if (bridge) {
        for (size_t i=1; i<path.size(); ++i) {
            int label=-1;
            for (auto [j,a] : g[path[i-1]]) if (j==path[i]) label=a;
            m=next(g,m,label);
        }
        for (int i=0; i<t; ++i) m=next(g,m,z);
        require(m==rank_one,"unsuccessful bridge");
    }
    std::cout<<"H "<<t<<' '<<bridge;
    print(path);
    auto l=orbit(g,left), r=orbit(reverse,right);
    for (const auto& v : l) {std::cout<<"L"; print(v);}
    for (const auto& v : r) {std::cout<<"R"; print(v);}
    eliminate(n,l,r);
}
}  // namespace

int main() {
    try {
        int n,e;
        require(bool(std::cin>>n>>e),"missing graph");
        certify(n,e);
        std::string extra;
        require(!(std::cin>>extra),"extra data");
    } catch (const std::exception& error) {
        std::cerr<<error.what()<<'\n';
        return 1;
    }
}
