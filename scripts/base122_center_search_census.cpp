// Exhaust residue-filtered radial sources and retain every failure time.
// The optional second engine uses a separate simultaneous-column replay.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint64_t;
using Word=std::array<int,2048>;
int mod(int x,int m){int r=x%m;return r<0?r+m:r;}
bool step(Word& w,int& n,bool alternate){
    Word h,next;
    if(!alternate){
        int carry=1;
        for(int i=0;i<n;i++){int total=w[i]+w[n-1-i]+carry;h[i]=total%122;carry=total/122;}
        if(carry!=1)return false;
        carry=0;
        for(int i=0;i<n;i++){int total=h[i]+h[n-1-i]+carry;next[i]=121-total%122;carry=total/122;}
        next[n]=112-carry;
    }else{
        // Reconstruct the whole sum by accumulating each reversed digit.
        h[n]=0;
        for(int i=0;i<n;i++)h[i]=w[i]+w[n-1-i];
        h[0]+=1;
        for(int i=0;i<n;i++)if(h[i]>=122){h[i]-=122;h[i+1]+=1;}
        if(h[n]!=1)return false;
        h[n]=0;
        next[n]=0;
        for(int i=0;i<n;i++)next[i]=h[i]+h[n-1-i];
        for(int i=0;i<n;i++)if(next[i]>=122){next[i]-=122;next[i+1]+=1;}
        int final=next[n];
        for(int i=0;i<n;i++)next[i]=121-next[i];
        next[n]=112-final;
    }
    std::copy_n(next.begin(),n+1,w.begin());++n;return true;
}
int main(int argc,char** argv){try{
    if(argc!=5)throw std::invalid_argument("width modulus cap engine");
    int width=std::stoi(argv[1]),filter=std::stoi(argv[2]),cap=std::stoi(argv[3]),engine=std::stoi(argv[4]);
    if(width<0||width>9||(filter!=1&&filter!=11&&filter!=121)||cap<1||width+cap>=2048||(engine!=0&&engine!=1))throw std::invalid_argument("unsupported census");
    std::vector<U> failures(cap+1,0);U sources=0,survivors=0;int best=0;std::vector<int> best_pairs;int best_middle=-1;
    auto replay=[&](const std::vector<int>& pairs,int middle){
        Word word;int n=width;
        for(int i=0;i<width/2;i++){word[i]=std::min(121,pairs[i]);word[n-1-i]=std::max(0,pairs[i]-121);}
        if(n%2)word[n/2]=middle;
        int t=0;for(;t<cap;t++)if(!step(word,n,engine==1))break;
        ++sources;++failures[t];survivors+=t==cap;
        if(t>best){best=t;best_pairs=pairs;best_middle=middle;}
    };
    int m=width/2;
    if(m==0){
        for(int middle=0;middle<(width?122:1);middle++)if(mod(middle-95,filter)==0&&(!width||middle%123==112))replay({},width?middle:-1);
    }else{
        U count=1;for(int i=0;i<m-1;i++)count*=243;
        for(U code=0;code<count;code++){
            U q=code;std::vector<int> pairs(m);int sum=0,alternating=0;
            for(int i=0;i<m-1;i++){pairs[i]=q%243;q/=243;sum+=pairs[i];alternating+=(i%2?-1:1)*pairs[i];}
            if(width%2){
                int sign=(m-1)%2?-1:1;
                // T=s+middle and D=s-middle. Their two congruences are independent.
                int r=mod(95-sum,filter),d=mod(sign*(112-alternating),123);
                for(int T=r;T<=363;T+=filter)for(int D=d-123;D<=242;D+=123){
                    if(D< -121||(T+D)%2)continue;
                    int s=(T+D)/2,middle=(T-D)/2;
                    if(s<0||s>242||middle<0||middle>121)continue;
                    pairs[m-1]=s;replay(pairs,middle);
                }
            }else{
                for(int s=mod(95-sum,filter);s<=242;s+=filter){pairs[m-1]=s;replay(pairs,-1);}
            }
        }
    }
    std::cout<<"{\"width\":"<<width<<",\"modulus\":"<<filter<<",\"cap\":"<<cap<<",\"engine\":"<<engine<<",\"sources\":"<<sources<<",\"survivors\":"<<survivors<<",\"maximum_successes\":"<<best<<",\"witness_pairs\":[";
    for(std::size_t i=0;i<best_pairs.size();i++){if(i)std::cout<<',';std::cout<<best_pairs[i];}
    std::cout<<"],\"witness_middle\":"<<best_middle<<",\"failure_times\":[";
    for(int i=0;i<=cap;i++){if(i)std::cout<<',';std::cout<<failures[i];}std::cout<<"]}\n";
}catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 2;}}
