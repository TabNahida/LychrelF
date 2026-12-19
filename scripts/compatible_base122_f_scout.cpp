// Producer-only bounded census for the narrow or broad base-122 center map.
// A growth-return candidate must pass the repeated S0 prefix test. No
// candidate was found; an exact return would additionally require center equality.
// Complete finite failure counts are not an all-width termination theorem.
#include <stdexcept>
#include <string>
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;using Word=std::array<int,512>;
bool step(Word& word,int& n,bool broad){Word h{};int carry=1;for(int i=0;i<n;++i){int v=word[i]+word[n-1-i]+carry;h[i]=v%122;carry=v/122;}if(carry!=1)return false;carry=0;for(int i=0;i<n;++i){int v=h[i]+h[n-1-i]+carry;word[i]=121-v%122;carry=v/122;}if(!broad && carry!=1)return false;word[n++]=112-carry;return true;}
int main(int argc,char**argv){try{if(argc!=4)throw std::invalid_argument("maximum_width iteration_cap narrow|broad");std::string mode=argv[3];if(mode!="narrow" && mode!="broad")throw std::invalid_argument("unknown mode");bool broad=mode=="broad";int maximum=std::stoi(argv[1]),cap=std::stoi(argv[2]);if(maximum<0||maximum>8||cap<1||cap>480)throw std::invalid_argument("invalid width or capacity");const int S[8]={199,109,129,116,43,133,113,126};for(int n0=0;n0<=maximum;++n0){U count=1;for(int i=0;i<n0/2;++i)count*=243;if(n0%2)count*=122;if(count>30000000)throw std::invalid_argument("radial census exceeds 30000000 sources");U survivors=0,returns=0;int best=0;std::vector<U> fail(cap+1,0);
 for(U code=0;code<count;++code){U v=code;Word word{};for(int i=0;i<n0/2;++i){int s=v%243;v/=243;word[i]=std::min(s,121);word[n0-1-i]=std::max(s-121,0);}if(n0%2)word[n0/2]=v;int n=n0,t=0;for(;t<cap;++t){if(!step(word,n,broad))break;if((t+1)%16==0){int blocks=(t+1)/16;bool same=true;for(int i=0;i<8*blocks;++i)if(word[i]+word[n-1-i]!=S[i%8]){same=false;break;}if(same){returns++;std::cerr<<"return "<<n0<<' '<<code<<' '<<t+1<<'\n';}}}best=std::max(best,t);fail[t]++;survivors+=t==cap;}
 std::cout<<"{\"width\":"<<n0<<",\"radial_sources\":"<<count<<",\"cap\":"<<cap<<",\"survivors\":"<<survivors<<",\"growth_returns\":"<<returns<<",\"maximum_successes\":"<<best<<",\"failure_times\":[";for(int i=0;i<=cap;++i){if(i)std::cout<<',';std::cout<<fail[i];}std::cout<<"]}\n"<<std::flush;
}}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 2;}}
