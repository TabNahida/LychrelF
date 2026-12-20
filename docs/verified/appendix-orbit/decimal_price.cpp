// Integral potential for the outer three digit pairs of decimal reverse-and-add.
// Maximize deviations from an eight-cycle or three matching outer pairs
// per unit of slack (number of steps minus twice the number of overflows).
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <vector>
using Triple=std::array<int,3>;
constexpr int N=18*19*19;
constexpr int encode(Triple v){return (v[0]-1)*361 + 19*v[1]+v[2];}
constexpr Triple decode(int v){return {v/361+1,v/19%19,v%19};}
constexpr std::array<Triple,8> clockface={{
    {8,12,9},{17,5,0},{8,13,5},{17,6,11},
    {8,14,8},{17,8,17},{8,16,16},{17,13,14}}};
bool hits=false;
struct Arrow {int v,slack,bad;};
Arrow turn(Triple u,int deep){
    Triple low,high,v;
    int bit=deep,carry=0,hit=1;
    for(int j=2;j>=0;--j){
        int a=u[j]+bit;
        high[j]=a%10;bit=a/10;
    }
    for(int j=0;j<3;++j){
        int a=u[j]+carry;
        low[j]=a%10;carry=a/10;
        v[j]=low[j]+(bit&&j==0?1:high[j-bit]);
        if(v[j]!=2*low[j])hit=0;
    }
    int bad=1;
    for(int k=0;k<8;++k)
        if(u==clockface[k]&&v==clockface[(k+1)%8])bad=0;
    return {encode(v),1-2*bit,hits?hit:bad};
}
std::array<std::array<Arrow,2>,N> edges;
std::array<int,N> height,choice;

struct Rate{int num=0,den=1;};
bool improve(Rate &r,std::vector<int> &witness){
    std::array<int,N> seen{};
    bool changed=false;
    for(int i=0;i<N;++i){
        int u=i;
        while(!seen[u]&&choice[u]>=0){
            seen[u]=i+1;
            u=edges[u][choice[u]].v;
        }
        if(seen[u]!=i+1)continue;
        int a=0,b=0,v=u;
        std::vector<int> ring;
        do{
            ring.push_back(2*v+choice[v]);
            Arrow e=edges[v][choice[v]];
            a+=e.bad;b+=e.slack;v=e.v;
        }while(v!=u);
        if(b<0||(b==0&&a))throw std::logic_error("untaxed cycle");
        if(a*r.den>b*r.num){
            int d=std::gcd(a,b);
            r={a/d,b/d};witness=ring;
            changed=true;
        }
    }
    return changed;
}
int main(int argc,char **argv){
    hits=argc>1&&std::string_view(argv[argc-1])=="--hits";
    for(int u=0;u<N;++u)for(int h=0;h<2;++h)
        edges[u][h]=turn(decode(u),h);
    if(argc>1&&std::string_view(argv[1])=="--edges"){
        for(auto row:edges)for(auto e:row)std::cout<<e.v<<' '<<e.slack<<' '<<e.bad<<'\n';
        return 0;
    }
    Rate r;
    std::vector<int> ring;
    for(;;){
        height.fill(0);choice.fill(-1);
        bool next=false;
        for(int i=0;i<=N;++i){
            bool changed=false;
            for(int u=0;u<N;++u)for(int h=0;h<=1;++h){
                auto e=edges[u][h];
                int val=height[e.v]+r.den*e.bad-r.num*e.slack;
                if(val>height[u]){
                    height[u]=val;choice[u]=h;changed=true;
                }
            }
            if(!changed)break;
            if(improve(r,ring)){next=true;break;}
            if(i==N)throw std::logic_error("relaxation limit");
        }
        if(!next)break;
    }
    std::cout<<r.num<<' '<<r.den<<' '<<*std::max_element(height.begin(),height.end())<<'\n';
    std::cout<<ring.size();
    for(auto edge:ring)std::cout<<' '<<edge;
    std::cout<<'\n';
    for(int i=0;i<N;++i)std::cout<<height[i]<<(i%19==18?'\n':' ');
}
