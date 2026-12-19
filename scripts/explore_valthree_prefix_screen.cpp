// Two-stage exploratory search: short burn-in over all kernels, then extend only
// the strongest exterior-prefix alignments. It is not a complete return graph.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
struct Event { int time,match,actual,expected; };
struct Path { int w,t,time=0,maxmatch=0; vector<int>a;vector<Event>events;uint64_t cols=0; };
static bool q(Path& p,int b) {
 const int n=p.a.size(); vector<int>z(n),v(n+1);int c=0;
 for(int j=0;j<n;++j){int s=p.a[j]+p.a[n-j-1]+c;c=s>=b;z[j]=s-c*b;}p.cols+=n;
 if(c)return false;
 c=1;for(int j=0;j<n;++j){int s=z[j]+z[n-j-1]+c;c=s>=b;v[j]=s-c*b;}
 v[n]=c;p.cols+=n;p.a.swap(v);++p.time;return true;
}
static Event observation(Path& p,const vector<int>& S){
 int j=0,n=p.a.size();while(j<(int)S.size()&&j<n/2&&p.a[j]+p.a[n-j-1]==S[j])++j;
 p.maxmatch=max(p.maxmatch,j);
 return {p.time,j,j<n/2?p.a[j]+p.a[n-j-1]:-1,j<(int)S.size()?S[j]:-1};
}
static void remember(Path& p,Event e){if(p.events.empty()||p.events.back().match!=e.match)p.events.push_back(e);}
static uint64_t hashword(const vector<int>&a){uint64_t h=14695981039346656037ULL;for(int x:a)for(int j=0;j<4;++j){h^=(unsigned char)((unsigned)x>>(8*j));h*=1099511628211ULL;}return h;}
int main(){int b,L,burn,keep,nforced;while(cin>>b>>L>>burn>>keep>>nforced){
 vector<int>S(L);for(int&x:S)cin>>x;vector<pair<int,int>>forced(nforced);for(auto&[w,t]:forced)cin>>w>>t;
 int m=b/2;vector<Path> selected;uint64_t burncols=0;
 for(int w:{3,4}){vector<Path>best;map<int,int>hist;int failures=0,total=0;
 for(int t=1;t<=(w==3?b-2:b-4);t+=2){++total;int d=t>m;int64_t v=w==3?2LL*t*(b+1)+1:2LL*t*(b+1)*(b+1)+(2-d)*1LL*b*b+3+d;
 Path p;p.w=w;p.t=t;p.a.resize(w);for(int&x:p.a){x=v%b;v/=b;}remember(p,observation(p,S));bool ok=true;
 for(int j=0;j<burn;++j){if(!q(p,b)){ok=false;break;}remember(p,observation(p,S));}burncols+=p.cols;
 if(!ok){++failures;continue;}++hist[p.events.back().match];
 if(find(forced.begin(),forced.end(),make_pair(w,t))!=forced.end())selected.push_back(p);
 best.push_back(move(p));sort(best.begin(),best.end(),[](const Path&a,const Path&b){return make_tuple(-a.events.back().match,-a.maxmatch,a.t)<make_tuple(-b.events.back().match,-b.maxmatch,b.t);});if((int)best.size()>keep)best.pop_back();
 }
 cout<<"BURN "<<b<<' '<<w<<' '<<total<<' '<<failures;for(auto[k,v]:hist)cout<<' '<<k<<':'<<v;cout<<'\n';
 for(auto&p:best)if(none_of(selected.begin(),selected.end(),[&](const Path&a){return a.w==p.w&&a.t==p.t;}))selected.push_back(move(p));
 }
 uint64_t extendcols=0;
 for(auto&p:selected){uint64_t oldcols=p.cols;int failure=0,firstS=0;const int earlier=2*L+3-p.w,later=earlier+1;array<int,2>horizon={-1,-1};
 for(int j=p.time+1;j<=later;++j){if(!q(p,b)){failure=j;break;}auto e=observation(p,S);remember(p,e);if(e.match==L&&!firstS)firstS=j;if(j==earlier)horizon[0]=e.match;if(j==later)horizon[1]=e.match;}
 extendcols+=p.cols-oldcols;
 cout<<"RESULT "<<b<<' '<<p.w<<' '<<p.t<<' '<<failure<<' '<<firstS<<' '<<horizon[0]<<' '<<horizon[1]<<' '<<p.maxmatch<<' '<<p.time<<' '<<hashword(p.a)<<' '<<p.cols<<'\n';
 for(auto&e:p.events)cout<<"EVENT "<<b<<' '<<p.w<<' '<<p.t<<' '<<e.time<<' '<<e.match<<' '<<e.actual<<' '<<e.expected<<'\n';
 }
 cout<<"TOTAL "<<b<<' '<<burncols<<' '<<extendcols<<'\n';cout.flush();
 }}
