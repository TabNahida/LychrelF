#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
struct Row {uint8_t out,to;};
vector<Row> tab[64][7]; int cls[64][5]; int dfa[41][7],accept[41];
struct St {U rows; uint32_t queue,dfa; bool operator==(const St&x)const{return rows==x.rows&&queue==x.queue&&dfa==x.dfa;}};
struct Hash {size_t operator()(const St&s)const {U x=s.rows^(U(s.queue*41+s.dfa)*0x9e3779b97f4a7c15ULL);x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}};
int P=4; long long closures=0;
void propagate(U rows,int n,int symbol,U next,int level,const function<void(int,U)>& emit){if(!n){emit(symbol,next);return;}for(auto e:tab[rows&63][symbol])propagate(rows>>6,n-1,e.out,next|(U(e.to)<<(6*level)),level+1,emit);}
bool close_stack(U rows,int n,int center,int queue,int qsize,int last){if(!n)return !qsize&&center==last;int out=cls[rows&63][center];if(out<0)return false;if(center==0)return close_stack(rows>>6,n-1,out+1,queue,qsize,last);if(!qsize)return false;bool found=false;propagate(rows>>6,n-1,out,0,0,[&](int x,U r){if(!found&&x==queue%7&&close_stack(r,n-1,0,queue/7,qsize-1,last))found=true;});return found;}
int main(int argc,char**argv){if(argc>1)P=stoi(argv[1]);int cap=argc>2?stoi(argv[2]):5000000;ifstream in("/tmp/qperiod_dfa.txt");int num;in>>num;for(int i=0;i<num;i++){for(int j=0;j<7;j++)in>>dfa[i][j];in>>accept[i];}
for(int st=0;st<64;st++){int c=st&1,d=(st>>1)&1,e=(st>>2)&1,f=(st>>3)&1,k=st>>4;for(int s=0;s<7;s++)for(int dd=0;dd<2;dd++)for(int ff=0;ff<2;ff++){int cc=(s+c)/4,u=(s+c)%4,v=s+dd-4*d;if(v<0||v>3)continue;int ee=(u+v+e)/4,a=(u+v+e)%4,z=u+v+ff-4*f;if(z<0||z>3)continue;tab[st][s].push_back({uint8_t(a+k),uint8_t(cc+2*dd+4*ee+8*ff+16*z)});}cls[st][0]=(c==d&&e==f)?k:-1;for(int x=0;x<4;x++){int z=(2*x+c)%4,a=(2*z+e)%4;cls[st][x+1]=((2*x+c)/4==d&&(2*z+e)/4==f)?a+k:-1;}}
vector<St> states;unordered_map<St,int,Hash> ix;ix.reserve(2000000);int queue=0,mul=1;for(int i=0;i<P;i++){queue+=2*mul;mul*=7;}for(int b=0;b<(1<<(2*P));b++){U r=0;for(int j=0;j<2*P;j++)r|=U((b&(1<<j))?28:4)<<(6*j);St s{r,(uint32_t)queue,0};ix[s]=states.size();states.push_back(s);}long long edges=0,labels=0,comp=0;auto t0=chrono::steady_clock::now();for(size_t i=0;i<states.size();i++){St s=states[i];for(int c=0;c<5;c++)if(close_stack(s.rows,2*P,c,s.queue,P,c)){labels++;if(!(accept[s.dfa]&(1<<c)))comp++;}for(int a=0;a<7;a++){vector<St> targets;propagate(s.rows,2*P,a,0,0,[&](int o,U r){if(o==s.queue%7)targets.push_back({r,uint32_t(s.queue/7+a*(mul/7)),uint32_t(dfa[s.dfa][a])});});sort(targets.begin(),targets.end(),[](St a,St b){return a.rows<b.rows;});targets.erase(unique(targets.begin(),targets.end()),targets.end());for(auto next:targets){if(!ix.count(next)){ix[next]=states.size();states.push_back(next);}edges++;}}if(i%100000==0)cerr<<i<<"/"<<states.size()<<" edges="<<edges<<" labels="<<labels<<" bad="<<comp<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;if(states.size()>size_t(cap)){cerr<<"CAPPED\n";return 2;}}
cout<<states.size()<<" "<<edges<<" "<<labels<<" "<<comp<<"\n";}
