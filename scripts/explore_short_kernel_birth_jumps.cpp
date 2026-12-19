// Bounded short-kernel continuation. Records exact and modular prefix lengths,
// every exact-prefix change, and complete words for the first exceptional
// events. This does not rebuild any prior graph census.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;

struct Obs {int exact, modular, actual, target;};
static Obs observe(const vector<int>&a,const vector<int>&s,int b){
 int e=0,m=0,n=a.size()/2,L=s.size();
 while(e<n && a[e]+a[a.size()-1-e]==s[e%L])++e;
 while(m<n && (a[m]+a[a.size()-1-m]-s[m%L])%(b/2)==0)++m;
 return {e,m,e<n?a[e]+a[a.size()-1-e]:-1,s[e%L]};
}
static bool q(const vector<int>&a,vector<int>&out,int b,uint64_t&columns){
 int n=a.size(),c=0;vector<int>v(n);out.resize(n+1);
 for(int i=0;i<n;++i){int z=a[i]+a[n-1-i]+c;c=z>=b;v[i]=z-c*b;}columns+=n;
 if(c)return false;
 c=1;for(int i=0;i<n;++i){int z=v[i]+v[n-1-i]+c;c=z>=b;out[i]=z-c*b;}
 out[n]=c;columns+=n;return true;
}
static uint64_t digest(const vector<int>&a){uint64_t h=14695981039346656037ULL;for(int x:a)for(int j=0;j<4;++j){h^=(unsigned char)((unsigned)x>>(8*j));h*=1099511628211ULL;}return h;}
static bool critical(const vector<int>&s,int j,int b){
 int L=s.size(),a=s[(j+L-1)%L]>=b,d=s[j]>=b,D=s[(j+1)%L]>=b;
 return 2*s[j]+a+D-2*b*d==b-1;
}
static void word(const char*tag,int b,int w,int t,int time,const vector<int>&a){
 cout<<tag<<' '<<b<<' '<<w<<' '<<t<<' '<<time<<' '<<a.size();for(int x:a)cout<<' '<<x;cout<<'\n';
}
int main(){
 int b,L,H,count;int jump_witnesses=0,gap_witnesses=0;
 while(cin>>b>>L>>H>>count){
  vector<int>S(L);for(int&x:S)cin>>x;
  while(count--){
   int w,t;cin>>w>>t;int delta=t>b/2;
   int64_t value=w==3?2LL*t*(b+1)+1:2LL*t*(b+1)*(b+1)+(2-delta)*1LL*b*b+3+delta;
   vector<int>a(w),out;for(int&x:a){x=value%b;value/=b;}
   int time=0,failure=0,maxexact=0,maxgap=0,births=0,jumps=0,firstS=-1;
   uint64_t columns=0,gate_checks=0,gate_columns=0;map<int,uint64_t>gaps;Obs before=observe(a,S,b);int last=-1;
   bool gap_saved=false,jump_saved=false;
   while(true){
    maxexact=max(maxexact,before.exact);maxgap=max(maxgap,before.modular-before.exact);
    ++gaps[before.modular-before.exact];if(before.exact>=L&&firstS<0)firstS=time;
    if(before.exact!=last){cout<<"EVENT "<<b<<' '<<w<<' '<<t<<' '<<time<<' '<<before.exact<<' '<<before.modular<<' '<<before.actual<<' '<<before.target<<'\n';last=before.exact;}
    if(!gap_saved && before.modular-before.exact>1 && gap_witnesses<8){
     ++gap_witnesses;gap_saved=true;word("GAPSOURCE",b,w,t,time,a);
    }
    if(time==H)break;
    bool has_defect=before.exact<(int)a.size()/2,gate=false;
    int k=before.exact,d=S[k%L]>=b,D=S[(k+1)%L]>=b,epsilon=d;
    if(has_defect){
     int left=k+1,right=a.size()-k-1;
     for(int i=left;i<right;++i){epsilon=(a[i]+a[left+right-1-i]+epsilon)>=b;++gate_columns;}
     gate=(k==0||!critical(S,(k+L-1)%L,b))&&before.actual==S[k%L]+(2*d-1)*(b/2)&&epsilon==D;
     ++gate_checks;
    }
    if(!q(a,out,b,columns)){if(gate)throw runtime_error("repair gate predicted undefined Q");failure=time+1;break;}
    Obs after=observe(out,S,b);
    if(has_defect&&gate!=(after.exact>before.exact))throw runtime_error("exact repair gate failed");
    if(after.exact>before.exact){
     ++births;cout<<"GROW "<<b<<' '<<w<<' '<<t<<' '<<time<<' '<<before.exact<<' '<<before.modular<<' '<<after.exact<<' '<<before.actual<<' '<<D<<' '<<epsilon<<' '<<has_defect<<'\n';
    }
    if(after.exact>before.exact+1){
     ++jumps;
     cout<<"JUMP "<<b<<' '<<w<<' '<<t<<' '<<time<<' '<<before.exact<<' '<<before.modular<<' '<<after.exact<<' '<<after.modular<<'\n';
     if(!jump_saved&&jump_witnesses<8){++jump_witnesses;jump_saved=true;word("JUMPSOURCE",b,w,t,time,a);word("JUMPOUTPUT",b,w,t,time+1,out);}
    }
    a.swap(out);before=after;++time;
   }
   cout<<"RESULT "<<b<<' '<<w<<' '<<t<<' '<<H<<' '<<failure<<' '<<time<<' '<<maxexact<<' '<<maxgap<<' '<<births<<' '<<jumps<<' '<<firstS<<' '<<before.exact<<' '<<digest(a)<<' '<<columns<<' '<<gate_checks<<' '<<gate_columns<<'\n';
   cout<<"GAPHIST "<<b<<' '<<w<<' '<<t;for(auto[k,v]:gaps)cout<<' '<<k<<':'<<v;cout<<'\n';
  }
  cout.flush();
 }
}
