// Use the exact frozen engines in two separate builds. The omitted necklace
// is reported explicitly. Neither a timeout nor a cap counts as exhaustion.
#define main frozen_main
#ifdef BACKWARDS
#include "audit_one_run_frontiers.cpp"
#else
#include "one_run_frontiers.cpp"
#endif
#undef main
#include <fstream>
#include <string>
#include <algorithm>

using Bits=std::uint64_t;
constexpr int period_here=48;
constexpr int growth_here=20;
const std::string pending="000101001010101001010011000101001010101001010011";

Bits rotate_max(Bits a){
    Bits w=a;
    for(int k=1;k<period_here;++k){
        a=(a>>1)|((a&1)<<(period_here-1));
        w=std::max(a,w);
    }
    return w;
}
std::string spelling(Bits m){
    std::string w;
    for(int t=0;t<period_here;t++)w+=char('0'+((m>>t)&1));
    return w;
}

int main(int argc,char **argv){
    if(argc!=2)return 2;
    std::vector<std::pair<Bits,Bits>> names;
#ifdef BACKWARDS
    period=period_here; growth=growth_here;
    prepare(6);
    auto roots=std::make_unique<Roots>();
    roots->find();
    for(auto &[m,rows]:roots->groups)names.emplace_back(rotate_max(m),m);
#else
    static Endpoints input(6,period_here,growth_here);
    static Rules rules(6);
    for(auto m:input.masks)names.emplace_back(rotate_max(m),m);
#endif
    std::sort(names.begin(),names.end());
    std::ofstream stream(argv[1],std::ios::binary);
    Bits visits=0,excluded=0,omitted=0,last=0;
    for(auto [key,m]:names){
        if(key<=last||std::popcount(key)!=growth_here||!(key>>47))return 3;
        last=key;
        for(int k=0;k<6;++k)stream.put(char((key>>(8*k))&255));
        if(spelling(key)==pending){
            ++omitted; continue;
        }
        if((excluded&524287)==0)std::cerr<<excluded<<" of "<<names.size()<<std::endl;
#ifdef BACKWARDS
        visits+=check(m,roots->groups.at(m));
#else
        auto row=exhaust(rules,spelling(m));
        if(row.active!=1||row.patterns!=1)return 4;
        visits+=row.expanded;
#endif
        ++excluded;
    }
    stream.close();
    if(!stream||omitted!=1||excluded+omitted!=names.size())return 5;
    std::cout<<"Complete "<<excluded<<" omitted "<<omitted<<" entries "<<visits<<std::endl;
    std::cout<<"Omitted "<<pending<<"\n";
    return 0;
}
