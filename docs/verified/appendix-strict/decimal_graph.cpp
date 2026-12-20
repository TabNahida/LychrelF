// Four-phase decimal blocks. Generate a time-labelled graph and
// a certificate that all bi-infinite predecessors lift to this graph.
// Build with C++20. The verifier is separate.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string_view>
#include <tuple>
#include <vector>
using N = std::uint64_t;
constexpr int base=10, sums=19, codes=1408, live=1024;
struct Local { int a,b,c; };
std::array<std::vector<Local>,codes> pred;

void require(bool b, const char *why){
    if(!b)throw std::logic_error(why);
}

// Read the three ordinary steps before matching the delayed high digit.
void segment(int outer,int q0,int q,int j,int label){
    const int u=outer>>(2*j);
    const int lo=q+(u&1), c=lo/base, x=lo%base;
    for(int bit=0;bit<=1;++bit){
        if(j<3){
            int y=q+bit-base*((u>>1)&1);
            if(0<=y&&y<base)
                segment(outer,q0,x+y,j+1,label+((c+2*bit)<<(2*j)));
        }else{
            int y=(u>>1)-1+bit, z=q-base*bit;
            if(0<=y&&y<base&&-1<=z&&z<base){
                int code=label+64*(c+2*(z+1));
                pred[code].push_back({q0,x+y,outer});
            }
        }
    }
}

struct Arc{
    N a,b;
    int c;
    auto operator<=>(const Arc&) const = default;
};
using Board=std::vector<Arc>;
Board outward(const Board &g){
    Board v;
    for(auto e:g)for(auto f:pred[e.c])
        v.push_back({sums*e.a+f.a,sums*e.b+f.b,f.c});
    return v;
}
// A missing successor means that any continuation would have to visit
// an earlier discarded vertex. Missing predecessors work symmetrically.
Board trim(Board g,std::map<N,int> *removed=nullptr){
    std::set<N> all;
    if(removed)for(auto e:g){all.insert(e.a);all.insert(e.b);}
    for(int round=1;;++round){
        std::map<N,int> flags;
        for(auto x:all)flags[x]=0;
        for(auto e:g){flags[e.a]|=1;flags[e.b]|=2;}
        if(removed)for(auto [v,f]:flags)if(f!=3)
            removed->emplace(v,live+2*round+(f==1));
        size_t before=g.size();
        std::erase_if(g,[&](auto e){return flags.at(e.a)!=3||flags.at(e.b)!=3;});
        if(g.size()==before)break;
    }
    return g;
}

int stable(int d){
    int out=0;
    for(int i=0;i<4;i++){
        int c=2*d/10,z=2*d%10;
        out|=(c+2*(i<3?c:z+1))<<(2*i);
        d=z+c;
    }
    return out;
}
std::set<N> vertices(const Board& a){
    std::set<N> v;
    for(auto e:a){v.insert(e.a);v.insert(e.b);}
    return v;
}

void direct(std::vector<int> digits,int depth){
    Board g;
    for(N j=0;j<digits.size();++j)
        g.push_back({j,(j+1)%digits.size(),stable(digits[j])});
    for(int d=1;d<=depth;d++){
        auto a=outward(g);
        std::map<N,int> removed;
        g=trim(a,&removed);
        auto v=vertices(g);
        std::cout<<digits[0]<<' '<<d<<' '<<a.size()<<' '<<g.size()<<' '<<v.size()<<' '
                 <<std::count_if(g.begin(),g.end(),[](Arc e){return e.c==128;})<<' '
                 <<removed.size()<<"\n";
    }
}

void certificate(){
    constexpr int depth=12;
    Board g={{0,1,stable(1)},{1,2,stable(7)},{2,0,stable(4)}};
    N power=1;
    for(int d=1;d<=depth;d++){
        g=trim(outward(g));
        power*=sums;
    }
    auto v=vertices(g);
    require(v.size()<live,"vertex limit");
    std::map<N,int> index;
    for(auto x:v){int k=int(index.size());index.emplace(x,k);}
    std::map<N,int> status;
    auto h=trim(outward(g),&status);
    for(auto x:vertices(h)){
        N dest=(x/(power*sums))*power+x%power;
        require(index.contains(dest),"missing projected vertex");
        require(!status.contains(x),"conflicting tag");
        status[x]=index.at(dest);
    }
    std::set<Arc> check(g.begin(),g.end());
    for(auto e:h){
        auto drop=[&](N x){return (x/(power*sums))*power+x%power;};
        require(check.contains({drop(e.a),drop(e.b),e.c}),"missing projected edge");
    }
    bool fst=true;
    for(auto [j,d]:std::array<std::pair<int,int>,3>{{{0,1},{1,7},{2,4}}}){
        N x=j;
        for(int k=0;k<depth;k++)x=x*sums+2*d;
        if(!fst)std::cout<<' ';
        std::cout<<index.at(x);fst=false;
    }
    std::cout<<"\n";
    std::sort(g.begin(),g.end());
    for(auto x:v){
        std::cout<<index.at(x);
        for(int q=0;q<sums;++q){
            auto it=status.find(x*sums+q);
            int tag=it==status.end()?live:it->second;
            require(tag<4096,"tag size");
            std::cout<<' '<<tag;
        }
        for(auto e:g)if(e.a==x)std::cout<<' '<<e.c<<' '<<index.at(e.b);
        std::cout<<"\n";
    }
}
int main(int argc,char **argv){
    for(int c=0;c<codes;++c)for(int q=0;q<sums;++q)segment(c,q,q,0,0);
    std::string_view mode=argc==1?"":argv[1];
    if(mode=="--table"){
        for(int i=0;i<codes;++i)for(auto p:pred[i])
            std::cout<<i<<' '<<p.a<<' '<<p.b<<' '<<p.c<<"\n";
    }else if(mode=="--counts"){
        direct({3},4);direct({6},4);direct({1,7,4},13);direct({2,5,8},13);
    }else if(mode.empty()){
        certificate();
    }else return 1;
}
