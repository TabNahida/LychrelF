// Exact digit-array enumeration of the auxiliary Q six-map growth relation.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
bool qstep(vector<int>& x){
 int n=x.size(),carry=0;vector<int>h(n),y(n+1);
 for(int i=0;i<n;i++){int s=x[i]+x[n-1-i]+carry;h[i]=s%19;carry=s/19;}
 if(carry)return false;
 carry=1;
 for(int i=0;i<n;i++){int s=h[i]+h[n-1-i]+carry;y[i]=s%19;carry=s/19;}
 y[n]=carry;x.swap(y);return true;
}
int main(){
 const int S[3]={16,23,9};
 for(int width=0;width<=8;width++){
  int count=1;for(int i=0;i<width/2;i++)count*=37;if(width%2)count*=19;
  vector<int>targets(count,-1);vector<pair<int,int>> pairs;int survive=0,edges=0,cycles=0,max_chain=0;
  for(int code=0;code<count;code++){
   int r=code;vector<int>x(width);
   for(int i=0;i<width/2;i++){int s=r%37;r/=37;x[i]=min(s,18);x[width-1-i]=max(s-18,0);}
   if(width%2)x[width/2]=r;
   bool okay=true;for(int t=0;t<6;t++)if(!qstep(x)){okay=false;break;}
   if(!okay)continue;survive++;
   for(int i=0;i<3;i++)if(x[i]+x[x.size()-1-i]!=S[i])okay=false;
   if(!okay)continue;
   int target=0,place=1;
   for(int i=0;i<width/2;i++){target+=place*(x[3+i]+x[x.size()-4-i]);place*=37;}
   if(width%2)target+=place*x[3+width/2];
   targets[code]=target;pairs.emplace_back(code,target);edges++;
  }
  vector<int>color(count,0),length(count,0);vector<int>cycle_nodes;
  for(int code=0;code<count;code++){
   if(color[code])continue;
   int x=code;vector<int>path;
   while(x>=0 && !color[x]){color[x]=code+1;path.push_back(x);x=targets[x];}
   if(x>=0 && color[x]==code+1){cycles++;cycle_nodes.push_back(x);}
   int len=x<0 ? -1:length[x];
   for(auto i=path.rbegin();i!=path.rend();++i){length[*i]=++len;color[*i]=-1;max_chain=max(max_chain,len);}
  }
  cout<<"{\"width\":"<<width<<",\"count\":"<<count<<",\"survive6\":"<<survive<<",\"edges\":"<<edges<<",\"cycles\":"<<cycles<<",\"max_chain\":"<<max_chain<<",\"cycle_nodes\":[";
  for(size_t i=0;i<cycle_nodes.size();i++){if(i)cout<<',';cout<<cycle_nodes[i];}
  cout<<"],\"edge_pairs\":[";
  for(size_t i=0;i<pairs.size();i++){if(i)cout<<',';cout<<'['<<pairs[i].first<<','<<pairs[i].second<<']';}
  cout<<"]}"<<endl;
 }
}
