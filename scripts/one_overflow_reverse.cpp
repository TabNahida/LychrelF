// One overflow. Explore the exact deferred cuts from the stable middle outwards.
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Key = std::uint64_t;
struct Cut {
    int low, high, bit, offset;
    Key id() const {
        return (((Key(offset+1)<<1)|bit)<<32) | (Key(low)<<16) | high;
    }
};
struct Back {
    int b, p, x, y, best, width;
    // At the overflow x is the new low digit minus the unknown
    // incoming low carry. The exterior high carry there is y.
    Key edges=0, vertices=0;
    std::vector<Cut> queue;
    std::unordered_set<Key> visited;

    void invert(int pos, int low, int high, int sum,
                int c, int h, bool positive) {
        if (pos==p-1) {
            for (int g=0; g<2; ++g) {
                int left=sum-x-g;
                if (x+g<0 || x+g>=b || left<0 || left>=b) continue;
                // Check the separate exterior even if the ordinary cut
                // with its stored entries has been visited before.
                if (positive && !c && !h && !g && left==1 && y==1 && !best)
                    best=width;
                Cut out{c,h,g,left-y};
                ++edges;
                if (visited.insert(out.id()).second) queue.push_back(out);
            }
            return;
        }
        int C=low&1, H=high&1;
        for (int carry=0; carry<=1; ++carry) {
            int twice=sum+b*(C+carry)-H;
            if (twice<0) continue;
            int q=twice/2, a=twice&1;
            int l=q+a-b*C, r=q+H-b*carry;
            if (l<0 || l>=b || r<0 || r>=b || q>2*b-2) continue;
            invert(pos+1,low>>1,high>>1,q,c|(a<<pos),h|(carry<<pos),positive && r>0);
        }
    }
    int distance(int digit) {
        int ordinary=0, d=digit;
        for (int i=0; i<p-1; ++i) {
            ordinary=ordinary*2+int(2*d>=b);
            d=2*d%(b-1);
        }
        int bit=2*d>=b;
        if (2*d%(b-1)!=digit) throw std::runtime_error("middle");
        Cut terminal{ordinary,ordinary,bit,digit-bit};
        queue.clear();
        visited.clear();
        if (visited.bucket_count()>10000) visited.rehash(0);
        queue.push_back(terminal);
        visited.insert(terminal.id());
        best=0;
        std::size_t i=0;
        for (width=1; i<queue.size(); ++width) {
            auto end=queue.size();
            for (; i<end; ++i) {
                Cut s=queue[i];
                for (y=0; y<=1; ++y) {
                    int q=s.offset+b*y;
                    x=q-b*s.bit;
                    if (q>=0 && q<=2*b-2 && x>=-1 && x<b)
                        invert(0,s.low,s.high,q,0,0,true);
                }
            }
            if (queue.size()>12000000) throw std::runtime_error("resource limit, no decision");
        }
        vertices+=queue.size();
        return best;
    }
};
int main() try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int b, count;
    std::string word;
    Back search;
    while (std::cin>>b>>word>>count) {
        if (word.size()<3 || word.size()>17 || b<4 || b>300000000 ||
            word!=std::string(word.size()-1,'0')+"1" || count<1 || count>b-2) return 2;
        search.b=b;search.p=int(word.size());
        search.edges=search.vertices=0;
        std::vector<int> ds(count);
        for (int &d:ds) {
            if (!(std::cin>>d) || d<1 || d>=b-1) return 2;
            d=search.distance(d);
        }
        std::cout<<b<<' '<<word<<' '<<search.vertices<<' '<<search.edges;
        for (int d:ds) std::cout<<' '<<d;
        std::cout<<'\n';
    }
    return 0;
} catch (const std::exception &error) {
    std::cerr<<error.what()<<'\n';
    return 1;
}
