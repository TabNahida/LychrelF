// Finite generalized-center scout in base 26, alternating two exact carry domains.
// Cap survival and absence of bounded growth edges imply no infinite-orbit claim.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Word=std::array<unsigned short,512>;
struct Edge {std::uint64_t source,target;};
bool step(Word& word,int& width,int base,int elapsed) {
    const int states[2][5]={{0,0,0,1,13},{1,0,0,1,1}};
    const int* q=states[(elapsed-1)%2];
    Word first{};int carry=q[0];
    for(int i=0;i<width;++i){int sum=word[i]+word[width-1-i]+carry;first[i]=sum%base;carry=sum/base;}
    if(carry!=q[1])return false;
    carry=q[2];
    for(int i=0;i<width;++i){int sum=first[i]+first[width-1-i]+carry;word[i]=sum%base;carry=sum/base;}
    if(carry!=q[3])return false;word[width++]=q[4];return true;
}
int main(int argc,char** argv) {
    try {
        if(argc!=6)throw std::invalid_argument("base maximum_width maximum_blocks minimum_width comma_separated_padding");
        int base=std::stoi(argv[1]),maximum=std::stoi(argv[2]),blocks=std::stoi(argv[3]),minimum=std::stoi(argv[4]);
        std::vector<int> padding;std::stringstream input(argv[5]);std::string token;
        while(std::getline(input,token,','))padding.push_back(std::stoi(token));
        if(base!=26||minimum<0||maximum<minimum||maximum>12||blocks<1||padding.empty()||maximum+2*blocks*padding.size()>=512)
            throw std::invalid_argument("invalid base, width, block count, or capacity");
        for(int symbol:padding)if(symbol<0||symbol>2*base-2)throw std::invalid_argument("invalid radial sum");
        const int duration=2*padding.size();
        for(int original_width=minimum;original_width<=maximum;++original_width){
            std::uint64_t count=1;
            for(int i=0;i<original_width/2;++i)count*=2*base-1;
            if(original_width%2)count*=base;
            if(count>30000000)throw std::invalid_argument("radial census exceeds declared 30000000 input limit");
            std::vector<std::uint64_t> survivors(blocks,0),failures(duration*blocks,0);
            std::vector<std::vector<Edge>> edges(blocks);
            for(std::uint64_t code=0;code<count;++code){
                Word word{};std::uint64_t remainder=code;
                for(int i=0;i<original_width/2;++i){int s=remainder%(2*base-1);remainder/=2*base-1;word[i]=std::min(s,base-1);word[original_width-1-i]=std::max(s-base+1,0);}
                if(original_width%2)word[original_width/2]=remainder;
                int width=original_width;
                for(int elapsed=1;elapsed<=duration*blocks;++elapsed){
                    if(!step(word,width,base,elapsed)){++failures[elapsed-1];break;}
                    if(elapsed%duration)continue;
                    const int q=elapsed/duration; ++survivors[q-1];bool matches=true;
                    for(int i=0;i<q*int(padding.size());++i)if(word[i]+word[width-1-i]!=padding[i%padding.size()]){matches=false;break;}
                    if(!matches)continue;
                    int cut=q*padding.size();std::uint64_t target=0,place=1;
                    for(int i=0;i<original_width/2;++i){target+=place*(word[cut+i]+word[width-1-cut-i]);place*=2*base-1;}
                    if(original_width%2)target+=place*word[cut+original_width/2];
                    edges[q-1].push_back({code,target});
                }
            }
            std::cout<<"{\"base\":"<<base<<",\"width\":"<<original_width<<",\"centers\":"<<count<<",\"period_pairs\":"<<padding.size()<<",\"maximum_blocks\":"<<blocks<<",\"failures\":[";
            for(std::size_t i=0;i<failures.size();++i){if(i)std::cout<<',';std::cout<<failures[i];}
            std::cout<<"],\"returns\":[";
            for(int q=0;q<blocks;++q){if(q)std::cout<<',';std::cout<<"{\"blocks\":"<<q+1<<",\"survivors\":"<<survivors[q]<<",\"edges\":[";
                for(std::size_t i=0;i<edges[q].size();++i){if(i)std::cout<<',';std::cout<<'['<<edges[q][i].source<<','<<edges[q][i].target<<']';}
                std::cout<<"]}";
            }
            std::cout<<"]}"<<std::endl;
        }
    }catch(const std::exception& error){std::cerr<<error.what()<<'\n';return 2;}
}
