// Exhaust all-width graphs for the short-period base minima. On one layer
// every pair sum is scale*q0 + offset. Intersect the admissible q0 interval
// with both column inequalities, then close the temporal cycle exactly.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
using Key = std::uint64_t;
using Int = std::int64_t;
struct Search {
    int b, p;
    std::string delta;
    int pos[7]{}, mask[6]{}, c[6]{}, h[6]{};
    Int factor[6]{}, bias[6]{};
    bool first = false;
    std::unordered_set<Key> seen;
    std::vector<Key> nodes;
    Key edges = 0;

    Search(int base, const std::string &word) : b(base), p(word.size()), delta(word) {
        if (p<2 || p>6 || delta.back()!='1' || b<4 || b>2000000)
            throw std::invalid_argument("short-period case");
        for (int i=0; i<p; ++i) {
            int width = delta[i]=='1' ? 1+std::bit_width(unsigned(b)) : 2;
            pos[i+1]=pos[i]+width;
            mask[i]=(1<<width)-1;
        }
        if (pos[p]>64 || delta.find('0')==std::string::npos)
            throw std::invalid_argument("encoding");
    }

    void layer(int i, Int scale, Int v, Int lo, Int hi, Key out) {
        if (i==p) {
            if ((-v)%(scale-1)) return;
            Int initial=-v/(scale-1);
            if (initial<lo || initial>hi) return;
            for (int j=0; j<p; ++j) if (delta[j]=='1') {
                Int z=initial*factor[j]+bias[j];
                out|=Key(z+1)<<(pos[j]+1);
            }
            ++edges;
            if (seen.insert(out).second) nodes.push_back(out);
            return;
        }
        bool overflow = delta[i]=='1';
        for (int bit=first && overflow; bit<=1; ++bit) {
            // At an overflow bit is the deferred exterior high carry.
            // At an ordinary step it is the next interior high carry.
            Int left=scale*lo+v, right=scale*hi+v;
            int y=0;
            if (overflow) {
                y=h[i]+bit;
                if (y<0 || y>=b) continue;
                left=std::max<Int>(left,b*bit-1);
                right=std::min<Int>(right,b*bit+b-1);
                factor[i]=scale;
                bias[i]=v-b*bit;
            } else {
                y=bit-b*h[i];
                left=std::max<Int>(left,int(first)-y);
                right=std::min<Int>(right,b-1-y);
            }
            for (int C=0; C<=1; ++C) {
                Int a=std::max<Int>(left,b*C-c[i]);
                Int z=std::min<Int>(right,b*C+b-1-c[i]);
                if (z<a) continue;
                Int start=(a-v+scale-1)/scale, stop=(z-v)/scale;
                if (start>stop) continue;
                int mult=overflow ? 1 : 2;
                Key label=C+(overflow ? 0 : 2*bit);
                layer(i+1,mult*scale,mult*v+c[i]+y-b*C,start,stop,out|(label<<pos[i]));
            }
        }
    }

    Key terminal(int d) const {
        int start=d;
        Key t=0;
        for (int i=0; i<p; ++i) {
            int e=2*d/b, rem=2*d%b;
            t|=Key(e+2*(delta[i]=='1' ? rem+1 : e))<<pos[i];
            d=rem+e;
        }
        if (d!=start) throw std::logic_error("middle");
        return t;
    }

    void run(const std::vector<int> &digits) {
        std::vector<Key> targets;
        for (int d:digits) targets.push_back(terminal(d));
        std::vector<int> dist(digits.size());
        nodes.push_back(0); // root kept separate
        std::size_t j=0;
        for (int depth=0; j<nodes.size(); ++depth) {
            std::size_t end=nodes.size();
            for (; j<end; ++j) {
                Key state=nodes[j];
                first=!j;
                if (!first) {
                    for (std::size_t k=0; k<targets.size(); ++k)
                        if (state==targets[k]) dist[k]=depth;
                    for (int i=0; i<p; ++i) {
                        int x=(state>>pos[i])&mask[i];
                        c[i]=x&1;
                        h[i]=(x>>1)-int(delta[i]=='1');
                    }
                }
                layer(0,1,0,int(first),first ? b : 2*b-2,0);
            }
        }
        std::cout<<b<<" "<<delta<<" "<<nodes.size()<<" "<<edges;
        for (int d:dist) std::cout<<" "<<d;
        std::cout<<'\n';
    }
};
}

int main() {
    int b, n;
    std::string word;
    while (std::cin>>b>>word>>n) {
        std::vector<int> digits(n);
        for (int &d:digits) if (!(std::cin>>d)) return 2;
        Search(b,word).run(digits);
    }
}
