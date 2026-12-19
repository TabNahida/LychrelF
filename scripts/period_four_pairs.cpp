// Reverse BFS for 0101 in bases up to 100001. Combine independent
// choices of overflow input bits into exact products at fixed U.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Word=std::uint64_t;
constexpr int mask=(1<<22)-1;
struct Solution {
    int q, x, C, f, bits;
    bool first;
};
struct Search {
    int b;
    std::vector<Word> keys;
    std::vector<int> parent, slots;
    std::vector<Solution> solutions[2];

    // Each 22-bit half contains two ordinary bits, a nonempty subset
    // of the two overflow bits, and U+1.
    int state(int low,int high,int choices,int U) const {
        return low+2*high+4*choices+16*(U+1);
    }
    Word start(int d) const {
        Word t=0;
        for (int j=0;j<2;++j) {
            int a=2*d>=b;
            d=2*d%(b-1);
            int c=2*d>=b;
            d=2*d%(b-1);
            t|=Word(state(a,a,1<<c,d))<<(22*j);
        }
        return t;
    }
    size_t position(Word t) const {
        Word h=t*0x9e3779b97f4a7c15ULL;
        size_t i=(h^(h>>31))&(slots.size()-1);
        while (slots[i]>=0 && keys[slots[i]]!=t) i=(i+1)&(slots.size()-1);
        return i;
    }
    void push(Word t,int link) {
        if (3*keys.size()>=2*slots.size()) {
            slots.assign(std::max<size_t>(16,2*slots.size()),-1);
            for (size_t i=0;i<keys.size();i++) slots[position(keys[i])]=int(i);
        }
        auto &p=slots[position(t)];
        if (p>=0) return;
        p=int(keys.size());
        keys.push_back(t);
        parent.push_back(link);
    }

    void invert(int j,int record) {
        auto &list=solutions[j];
        list.clear();
        int t=record&1, h=(record>>1)&1, U=(record>>4)-1;
        for (int C=0;C<=1;C++) if ((record>>(2+C))&1) {
            int Z=U-C;
            if (Z< -1 || Z>=b) throw std::logic_error("offset range");
            for (int f=0;f<=1;f++) {
                int s=Z+b*f, x=s-b*C;
                if (s<0 || s>2*b-2 || x< -1 || x>=b) continue;
                for (int r=0;r<=1;r++) {
                    // Undo the ordinary sum. Its input bit is forced by parity.
                    int val=s+b*(t+r)-h;
                    if (val<0) continue;
                    int q=val/2, low=val%2;
                    int lo=q+low-b*t, high=q+h-b*r;
                    if (q>2*b-2 || lo<0 || lo>=b || high<0 || high>=b) continue;
                    list.push_back({q,x,C,f,low+2*r,!low && !r && f && high>0});
                }
            }
        }
    }
    int outer(const Solution &v,int following,bool &first) const {
        int a=following-v.x;
        int bits=0;
        if (v.x>=0 && a>=0 && a<b) bits+=1;
        if (v.x<b-1 && a>=1 && a<=b) bits+=2;
        if (!bits) return -1;
        first=first && v.first && (bits&1) && a==1;
        return v.bits+state(0,0,bits,a-v.f);
    }
    std::vector<int> recover(int edge) const {
        // Only the second group's overflow produces phase-zero digits.
        std::vector<int> lo, hi;
        int c=0, u=0;
        while (edge>=0) {
            int index=edge>>2, C=edge&1, f=(edge>>1)&1;
            int U=int(keys[index]>>(22+4))-1;
            hi.push_back(u-c+f);
            lo.push_back(U-C+c+b*(f-C));
            u=U;
            c=C;
            edge=parent[index];
        }
        hi.insert(hi.end(),lo.rbegin(),lo.rend());
        return hi;
    }
    std::vector<int> run(int base,int d) {
        b=base;
        keys.clear();
        parent.clear();
        slots.clear();
        push(start(d),-1);
        for (size_t i=0;i<keys.size();++i) {
            if (keys.size()>30000000) throw std::runtime_error("incomplete");
            invert(0,int(keys[i]&mask));
            invert(1,int(keys[i]>>22));
            for (auto &a:solutions[0]) for (auto &z:solutions[1]) {
                bool root=true;
                int x=outer(a,z.q,root);
                if (x<0) continue;
                int y=outer(z,a.q,root);
                if (y<0) continue;
                int edge=(int(i)<<2)+z.C+2*z.f;
                if (root) return recover(edge);
                push(x|(Word(y)<<22),edge);
            }
        }
        return {};
    }
};
}

int main() try {
    int b,d;
    Search s;
    while (std::cin>>b>>d) {
        if (b<26 || b>100001 || d<1 || d>=b-1 || 15*d%(b-1)) return 2;
        auto digits=s.run(b,d);
        std::cout<<b<<" "<<d<<" "<<digits.size()/2<<" "<<s.keys.size();
        for (int x:digits) std::cout<<" "<<x;
        std::cout<<'\n';
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
