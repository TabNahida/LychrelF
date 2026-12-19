// Four steps, two overflows. Invert actual output digits and enumerate
// both exterior overflow bits, with one key per individual deferred cut.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using Key = std::uint64_t;
struct Seen {
    std::vector<Key> table;
    size_t count=0;

    void clear() { table.clear(); count=0; }
    bool take(Key v) {
        if (3*count>=2*table.size()) {
            std::vector<Key> old;
            old.swap(table);
            table.assign(std::max<size_t>(32,old.size()*2),0);
            count=0;
            for (Key x:old) if (x) take(x-1);
        }
        Key h=(v^(v>>19))*0xd6e8feb86659fd93ULL;
        size_t j=(h^(h>>28))&(table.size()-1);
        while (table[j]) {
            if (table[j]==v+1) return false;
            j=(j+1)&(table.size()-1);
        }
        table[j]=v+1;
        ++count;
        return true;
    }
};

struct Data {
    int input, low_start, f, bits;
    bool canonical;
};

struct Engine {
    int b;
    Seen seen;
    std::vector<Key> level, next;
    std::vector<Data> choice[2];
    Key pack(int a,int h,int c,int z) const {
        return a+2*h+4*c+8*(z+1);
    }
    Key target(int d) const {
        Key v=0;
        for (int j=0;j<2;j++) {
            int a=2*d/b;
            d=2*d%(b-1);
            int c=2*d/b;
            d=2*d%(b-1);
            v|=pack(a,a,c,d-c)<<(24*j);
        }
        return v;
    }
    void invert(int j,int entry) {
        int t=entry&1, h=(entry>>1)&1, C=(entry>>2)&1, Z=(entry>>3)-1;
        auto &out=choice[j];
        out.clear();
        for (int f=0;f<2;f++) {
            int s=Z+b*f, x=s-b*C;
            if (s<0 || s>2*b-2 || x< -1 || x>=b) continue;
            for (int c : {0,1}) for (int r : {0,1}) {
                // The two B digits have sum s and known difference.
                int twice=s+c-h+b*(r-t);
                if (twice%2) continue;
                int lo=twice/2, hi=s-lo;
                if (lo<0 || hi<0 || lo>=b || hi>=b) continue;
                int q=lo+b*t-c;
                if (q<0 || q>2*b-2 || q+h!=hi+b*r) continue;
                out.push_back({q,x,f,c+2*r,f && hi && !c && !r});
            }
        }
    }
    bool expand(Key key) {
        invert(0,key&0xffffff);
        invert(1,key>>24);
        for (const auto &a:choice[0]) for (const auto &d:choice[1]) {
            for (int k=0;k<4;k++) {
                int c=k&1,e=k>>1;
                int x=a.low_start+c,y=d.input-x;
                int r=d.low_start+e,s=a.input-r;
                if (std::min({x,y,r,s})<0 || std::max({x,y,r,s})>=b) continue;
                if (a.canonical && d.canonical && k==0 && y==1 && s==1) return true;
                Key t=(a.bits+4*c+8*(y-a.f+1))|
                      (Key(d.bits+4*e+8*(s-d.f+1))<<24);
                if (seen.take(t)) next.push_back(t);
            }
        }
        return false;
    }
    int distance(int base,int d) {
        b=base;
        seen.clear();
        level.clear();
        level.push_back(target(d));
        seen.take(level[0]);
        for (int j=1;!level.empty();j++) {
            next.clear();
            for (Key s:level) {
                if (expand(s)) return j;
                if (seen.count>90000000) throw std::runtime_error("incomplete");
            }
            next.swap(level);
        }
        return 0;
    }
};
}

int main() try {
    int b,d;
    Engine audit;
    while (std::cin>>b>>d) {
        if (b<26 || b>100001 || d<=0 || d>=b-1 || 15*d%(b-1)) return 2;
        int w=audit.distance(b,d);
        std::cout<<b<<" "<<d<<" "<<w<<" "<<audit.seen.count<<'\n';
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
