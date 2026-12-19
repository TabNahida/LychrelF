// Complete radial-center census through a stated finite Q survival cap.
// A cap survivor is never labelled an infinite orbit.
#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
using W=std::array<unsigned short,2050>;
bool q(W& x,int& n,int b){W y{};int c=0;for(int i=0;i<n;i++){int s=x[i]+x[n-1-i]+c;y[i]=s%b;c=s/b;}if(c)return false;c=1;for(int i=0;i<n;i++){int s=y[i]+y[n-1-i]+c;x[i]=s%b;c=s/b;}x[n++]=c;return true;}
int main(int ac,char**av){if(ac!=4)return 2;int b=std::stoi(av[1]),mw=std::stoi(av[2]),cap=std::stoi(av[3]);if(b<2||b>256||mw<0||mw>4||cap<1||cap>2048||mw+cap>2050)return 2;for(int w=0;w<=mw;w++){uint64_t count=1;for(int i=0;i<w/2;i++)count*=2*b-1;if(w%2)count*=b;int longest=-1;std::vector<uint64_t>best;uint64_t capped=0;for(uint64_t code=0;code<count;code++){W x{};uint64_t r=code;for(int i=0;i<w/2;i++){int s=r%(2*b-1);r/=2*b-1;x[i]=std::min(s,b-1);x[w-1-i]=std::max(s-b+1,0);}if(w%2)x[w/2]=r;int n=w,t=0;while(t<cap&&q(x,n,b))t++;if(t==cap)capped++;if(t>longest){longest=t;best.clear();}if(t==longest&&best.size()<20)best.push_back(code);}std::cout<<"{\"base\":"<<b<<",\"width\":"<<w<<",\"count\":"<<count<<",\"cap\":"<<cap<<",\"capped\":"<<capped<<",\"longest\":"<<longest<<",\"examples\":[";for(int i=0;i<best.size();i++){if(i)std::cout<<',';std::cout<<best[i];}std::cout<<"]}"<<std::endl;}}
