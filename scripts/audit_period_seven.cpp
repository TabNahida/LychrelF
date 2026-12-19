// Separate seven-step audit. Forward layers use one equation for the
// ordinary carries or start at a neutral sum. Backward layers solve the
// whole preceding ordinary block by division, then replay every digit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Code=__uint128_t;
using N=std::int64_t;
constexpr Code mask33=(Code(1)<<33)-1;
struct Work {
    // Chaining by queue index. Key comparisons always use all 128 bits.
    std::vector<Code> values;
    std::vector<int> bins, link;
    size_t done=0;
    size_t bucket(Code code) const {
        std::uint64_t t=std::uint64_t(code) + std::uint64_t(code>>64)*0x94d049bb133111ebULL;
        t=(t^(t>>28))*0xbf58476d1ce4e5b9ULL;
        return (t^(t>>33))&(bins.size()-1);
    }
    bool member(Code code) const {
        if (bins.empty()) return false;
        for (int i=bins[bucket(code)]; i>=0; i=link[i])
            if (values[i]==code) return true;
        return false;
    }
    void insert(Code code) {
        if (member(code)) return;
        if (bins.size()<=values.size()) {
            bins.assign(std::max<size_t>(16,2*bins.size()),-1);
            for (size_t i=0;i<values.size();i++) {
                auto &slot=bins[bucket(values[i])];
                link[i]=slot;
                slot=int(i);
            }
        }
        auto &slot=bins[bucket(code)];
        link.push_back(slot);
        slot=int(values.size());
        values.push_back(code);
    }
    void reset() {
        values.clear();
        link.clear();
        bins.clear();
        done=0;
    }
    bool pending() const { return done<values.size(); }
};

struct Block {
    N sum, low;
    Code bits;
    int f;
    bool leading;
};

struct Audit {
    N b,n;
    int g=0, D, last[3], rank[7]{}, ord[7]{};
    Code stable[126];
    Work front, back;
    int low[7];
    N hi[7];
    std::vector<Block> choices[3];

    explicit Audit(const std::string &word) {
        int h=0;
        for (int i=0;i<7;++i) {
            if (word[i]=='1') {
                if (g>=3) throw std::logic_error("pattern");
                last[g]=i;
                rank[i]=14+33*g++;
            }
            h+=word[i]=='0';
        }
        // Prefix order determines the binary weights of ordinary rows.
        int left=h;
        for (int j=0;j<7;++j) if (!rank[j]) ord[j]=1<<(--left);
        D=(1<<h)-1;
    }
    void prepare(int k) {
        b=1+16129LL*k;
        n=b-1;
        for (int d=1;d<127;d++) {
            Code v=0;
            N x=127LL*k*d;
            for (int j=0;j<7;j++) {
                int c=2*x>=b;
                x=2*x-n*c;
                v|=(Code(c)<<j)|(Code(c)<<(7+j));
                if (rank[j]) v|=Code(x-c+1)<<rank[j];
            }
            stable[d-1]=v;
        }
    }
    // A mismatch between the low output and the high output forces
    // q=n at that position. Anchor there and close precisely seven rows.
    void neutral(int i,int count,N q,Code v,bool exterior) {
        if (!count) {
            if (q==n) front.insert(v);
            return;
        }
        int C=q+low[i]>=b;
        N x=q+low[i]-b*C;
        v|=Code(C)<<i;
        for (int h=0;h<=1;++h) {
            Code w=v;
            N y;
            if (rank[i]) {
                if (h==C && count==7) continue;
                if (exterior && !h) continue;
                N z=q-b*h;
                if (z< -1 || z>n) continue;
                w|=Code(z+1)<<rank[i];
                y=hi[i]+h;
            } else {
                if (hi[i]==C && count==7) continue;
                y=q+h-b*hi[i];
                w|=Code(h)<<(7+i);
            }
            if (y>=int(exterior) && y<=n)
                neutral((i+1)%7,count-1,x+y,w,exterior);
        }
    }
    void inward(Code key,bool exterior) {
        int fixed=0;
        for (int j=0;j<7;++j) {
            low[j]=(key>>j)&1;
            hi[j]=rank[j] ? N((key>>rank[j])&mask33)-1 : N((key>>(j+7))&1);
            if (exterior) low[j]=hi[j]=0;
            if (!rank[j]) fixed|=int(hi[j])<<j;
        }
        for (int i=0;i<7;++i) if (rank[i] || hi[i]!=low[i])
            neutral(i,7,n,0,exterior);
        // Otherwise the two outward-going bits agree on every row.
        // The ordinary incoming high bits form a single integer H in
        // [0,D]. All other terms of D*q0+H are now known.
        for (int bits=0;bits<(1<<g);bits++) {
            if (exterior && bits+1!=(1<<g)) continue;
            int m=fixed;
            for (int l=0;l<g;++l) m|=((bits>>l)&1)<<last[l];
            N v=0;
            for (int j=0;j<7;j++) {
                int c=(m>>j)&1;
                v=(rank[j] ? v+hi[j]+c-b*c : 2*v-2*b*c)+low[j];
            }
            if (v>0) continue;
            for (N start=-v/D;start>=0 && start*D>=-v-D;--start) {
                if (start>2*n) continue;
                N H=-v-D*start, q=start;
                Code t=m;
                bool ok=true;
                for (int j=0;j<7;++j) {
                    int C=(m>>j)&1;
                    N u=q-b*C, x=u+low[j], y;
                    if (rank[j]) {
                        if (u< -1 || u>n) {ok=false;break;}
                        t|=Code(u+1)<<rank[j];
                        y=hi[j]+C;
                    } else {
                        int f=bool(H&ord[j]);
                        t|=Code(f)<<(7+j);
                        y=u+f;
                    }
                    if (x<0 || x>n || y<int(exterior) || y>n) {ok=false;break;}
                    q=x+y;
                }
                if (ok && q==start) front.insert(t);
            }
        }
    }

    void start_reverse() {
        back.reset();
        // The two bit fields at overflow positions now mark the two
        // possible low carries. The wide field stores U+1.
        for (Code s:stable) {
            for (int i=0;i<g;i++) {
                int j=last[i];
                if ((s>>j)&1) {
                    s^=Code(1)<<j;
                    s+=Code(1)<<rank[j];
                } else s|=Code(1)<<j;
            }
            back.insert(s);
        }
    }
    void block(int l,Code key) {
        int end=last[l], begin=l ? last[l-1]+1 : 0;
        int L=1<<(end-begin), t=0, h=0;
        for (int i=begin;i<end;i++) {
            t=2*t+int((key>>i)&1);
            h=2*h+int((key>>(7+i))&1);
        }
        auto &list=choices[l];
        list.clear();
        N U=N((key>>rank[end])&mask33)-1;
        for (int c=0;c<=1;c++) {
            if (!((key>>(end+7*c))&1)) continue;
            for (int f=0;f<=1;f++) {
                N s=U-c+b*f, x=s-b*c;
                if (s<0 || s>2*n || x< -1 || x>n) continue;
                // After a neutral mismatch the sum either stays n or
                // leaves for an extreme, whose distance grows by at
                // most twice the distance plus two per remaining row.
                bool all=(s==n || s<=L || 2*n-s<=L);
                for (int r=all ? 0 : t;r<=(all ? L-1 : t);r++) {
                    N total=s+b*(t+r)-h;
                    if (total<0) continue;
                    N init=total/L, q=init;
                    int a=total%L;
                    if (init>2*n) continue;
                    bool good=true, pos=f && !r && !a;
                    Code label=0;
                    for (int i=begin;i<end;i++) {
                        int bit=1<<(end-1-i);
                        N u=q+bool(bit&a)-b*bool(bit&t);
                        N v=q+bool(bit&h)-b*bool(bit&r);
                        if (u<0 || v<0 || u>n || v>n) {good=false;break;}
                        if (!v) pos=false;
                        label|=(Code(bool(bit&a))<<i)|(Code(bool(bit&r))<<(i+7));
                        q=u+v;
                    }
                    if (good && q==s) list.push_back({init,x,label,f,pos});
                }
            }
        }
    }
    void combine(const Block **path) {
        Code t=0;
        bool outer=true;
        for (int i=0;i<g;i++) {
            int j=last[i];
            auto &v=*path[i];
            N sum=path[(i+1)%g]->sum;
            bool any=false;
            for (int c=0;c<2;++c) {
                N x=v.low+c, y=sum-x;
                if (x<0 || x>n || y<0 || y>n) continue;
                any=true;
                t|=Code(1)<<(j+7*c);
            }
            if (!any) return;
            outer=outer && v.leading && sum-v.low==1 && ((t>>j)&1);
            t|=v.bits|(Code(sum-v.low-v.f+1)<<rank[j]);
        }
        if (outer) throw std::runtime_error("exterior");
        back.insert(t);
    }
    void outward(Code key) {
        for (int i=0;i<g;i++) {
            block(i,key);
            if (choices[i].empty()) return;
        }
        for (auto &u:choices[0]) for (auto &v:choices[1]) {
            const Block *path[3]={&u,&v,nullptr};
            if (g==2) combine(path);
            else for (auto &w:choices[2]) {path[2]=&w; combine(path);}
        }
    }

    void run(const std::string &word,int lo,int hi) {
        N a=0,bw=0,rev=0;
        for (int k=lo;k<=hi;k++) {
            prepare(k);
            front.reset();
            inward(0,true);
            bool both=false;
            while (front.pending()) {
                for (int i=0;i<512 && front.pending();++i)
                    inward(front.values[front.done++],false);
                if (!front.pending()) break;
                if (!both) {start_reverse(); both=true;}
                for (int i=0;i<1024 && back.pending();++i)
                    outward(back.values[back.done++]);
                if (!back.pending()) {++rev; break;}
                if (front.done>16000000) {
                    std::cerr<<word<<" "<<k<<" incomplete\n";
                    throw std::runtime_error("resource guard");
                }
            }
            if (!front.pending()) for (Code s:stable)
                if (front.member(s)) throw std::runtime_error("stable cut");
            a+=1+front.done;
            if (both) bw+=back.done;
        }
        std::cout<<word<<" "<<lo<<" "<<hi<<" "<<a<<" "<<bw<<" "<<rev<<std::endl;
    }
};
}

int main() try {
    std::string word;
    int lo,hi;
    while (std::cin>>word>>lo>>hi) {
        if ((word!="0001001" && word!="0000101" && word!="0010101") ||
            lo<1 || hi>331599 || hi<lo) return 2;
        Audit a(word);
        a.run(word,lo,hi);
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
