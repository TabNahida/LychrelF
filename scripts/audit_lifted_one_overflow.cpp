// Independent audit using (offset, carry, ordinary low bits, ordinary high bits).
// The lifted congruence and no-exception theorem are the only reductions shared
// with the producer. Recover actual sums and carries without the A coordinate.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

namespace {
using Number = std::int64_t;
using Id = std::uint64_t;
struct Entry {
    Number z;
    int c, low, high;
    Id code() const { return (Id(z+1)<<13)|(c<<12)|(low<<6)|high; }
};
struct Queue {
    std::vector<Entry> data;
    std::unordered_set<Id> seen;
    size_t head;
    int depth;
    void start(Entry cut) {
        data.clear();
        seen.clear();
        if (seen.bucket_count()>1000) seen.rehash(0);
        head=depth=0;
        data.push_back(cut);
        seen.insert(cut.code());
    }
};

struct Audit {
    int scale, denominator;
    Number b;
    Queue in, out;
    int distance = 0;
    Number steps = 0;

    void append(Queue &a, const Queue &other, Entry t) {
        if (a.seen.insert(t.code()).second) {
            a.data.push_back(t);
            if (other.seen.contains(t.code())) distance = a.depth+other.depth+1;
        }
    }

    void from_center(Entry t) {
        // Undo the ordinary rows directly, last bit first. Track leading
        // positivity in case the resulting cut is the exterior.
        Number sum = t.z+b*t.c;
        int low = 0;
        bool leading = (t.c==1);
        for (int bit=1; bit<scale; bit*=2) {
            int H = bool(t.high&bit), C = bool(t.low&bit);
            Number doubled = sum+2*b*C-H;
            if (doubled<0) return;
            Number q = doubled/2;
            int a = doubled%2;
            Number x = q+a-b*C, y = q+H-b*C;
            if (q>2*b-2 || x<0 || x>=b || y<0 || y>=b) return;
            leading = leading && y>0;
            low += bit*a;
            sum = q;
        }
        for (int c : {0,1}) {
            Number x = t.z+c, y = sum-x;
            if (x<0 || x>=b || y<0 || y>=b) continue;
            Entry v{y-t.c,c,low,t.low};
            if (v.code()!=Entry{0,0,0,0}.code() || leading) append(out,in,v);
        }
    }

    void from_ends(Entry s, bool root) {
        // The no-exception result fixes ordinary low outputs to s.high
        // and fixes the overflowing high output to its low output C.
        // Write x0=z_new+s.c. Close the temporal cycle on z_new.
        for (int C=int(root); C<=1; ++C) {
            Number y0 = s.z+C;
            if (y0<int(root) || y0>=b) continue;
            Number rhs = b*(2*s.high+C)-s.low-scale*(s.c+y0);
            int D = scale-1;
            if (rhs < -D || rhs > b*D) continue;
            Number first = (rhs+D)/D-1;
            for (Number z=first; z>=first-1; --z) {
                int H = int(rhs-D*z);
                if (H>D || z< -1 || z>=b || z+s.c<0 || z+s.c>=b) continue;
                Number q = z+s.c+y0;
                bool ok = true;
                for (int bit=scale/2; bit; bit/=2) {
                    Number a = q+bool(s.low&bit), d = q+bool(H&bit);
                    if (a/b!=bool(s.high&bit) || d/b!=a/b || d%b<int(root)) {
                        ok = false;
                        break;
                    }
                    q = a%b+d%b;
                }
                if (ok && q==z+b*C) append(in,out,{z,C,s.high,H});
            }
        }
    }

    int length(Number d) {
        int low=0;
        Number x=d;
        for (int bit=scale/2; bit; bit/=2) {
            low += bit*(2*x/b);
            x = (2*x)%(b-1);
        }
        int c=2*x/b;
        if ((2*x)%(b-1)!=d) throw std::logic_error("nonrecurrent");
        in.start({0,0,0,0});
        out.start({d-c,c,low,low});
        distance=0;
        // Alternate by smaller pending layer, starting at the stable end.
        while (!distance && in.head<in.data.size() && out.head<out.data.size()) {
            bool toward = in.data.size()-in.head < out.data.size()-out.head;
            Queue &q = toward ? in : out;
            size_t end = q.data.size();
            while (q.head<end && !distance) {
                Entry v = q.data[q.head++];
                ++steps;
                if (toward) from_ends(v, q.depth==0);
                else from_center(v);
                if (in.data.size()+out.data.size()>16000000)
                    throw std::runtime_error("incomplete audit");
            }
            ++q.depth;
        }
        return distance;
    }

    void run(int p, Number lo, Number hi) {
        scale=1<<(p-1);
        denominator=2*scale-1;
        steps=0;
        Number hits=0, tested=0;
        // For each numerator, enumerate admissible k modulo B by checking
        // the original stable congruence directly at the first B multiples.
        for (int j=1; j<denominator; ++j) {
            for (int r=1; r<=denominator; ++r) {
                Number d0 = r*denominator*j;
                if ((scale*scale*d0-denominator*(j/2))%(denominator*denominator)) continue;
                Number first = lo+(r-lo%denominator+denominator)%denominator;
                for (Number k=first; k<=hi; k+=denominator) {
                    b = k*denominator*denominator+1;
                    ++tested;
                    Number d = k*denominator*j;
                    int w = length(d);
                    if (w) {
                        ++hits;
                        std::cout<<"found "<<b<<" "<<d<<" "<<w<<'\n';
                    }
                }
            }
        }
        std::cout<<"range "<<p<<" "<<lo<<" "<<hi<<" "<<tested<<" "<<steps<<" "<<hits<<std::endl;
    }
};
}

int main() try {
    int p;
    Number low, high;
    Audit audit;
    while (std::cin>>p>>low>>high) {
        if ((p!=3 && p!=5 && p!=7) || low<1 || high<low || high>25000000) return 2;
        audit.run(p,low,high);
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
