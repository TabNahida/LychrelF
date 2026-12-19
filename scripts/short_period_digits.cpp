// Independent full-buffer search at periods four through six.
// Solve for the first low digit modulo b, then check literal additions.
// All interior carries on overflowing high columns are tried at the end.
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using Key=std::uint64_t;
struct Plain {
    int b, n, g=0, width, det, idx[6]{}, x[6]{}, h[6]{}, pending[6]{}, z[6]{};
    std::string steps;
    std::vector<int> multiples[64];
    std::vector<Key> queue;
    std::unordered_map<Key, int> distances;
    Key edges=0;
    Plain(int base, std::string word)
      : b(base), n(word.size()), width(std::bit_width(unsigned(base-1))), steps(word) {
        if (b<4 || b>2000000 || n>6 || n<2 || steps.back()!='1')
            throw std::invalid_argument("parameters");
        Key start=0;
        for (int i=0; i<n; ++i) if (steps[i]=='1') {
            idx[i]=2*n+width*g++;
            if (idx[i]+width>64) throw std::invalid_argument("key");
            start|=(Key(1)<<(n+i))|(Key(1)<<idx[i]);
        }
        det=(1<<(n-g))-1;
        if (det<1) throw std::invalid_argument("singular");
        for (int j=0; j<det; ++j)
            multiples[(det-(j*b)%det)%det].push_back(j*b);
        queue.push_back(start);
    }

    void finish(int i, Key out, int depth) {
        while (i<n && !idx[i]) ++i;
        if (i==n) {
            ++edges;
            if (distances.emplace(out,depth+1).second) queue.push_back(out);
            return;
        }
        for (int carry=0; carry<=1; ++carry) {
            int y=z[i]+carry;
            if (y<0 || y>=b) continue;
            finish(i+1,out|(Key(carry)<<(n+i))|(Key(y)<<idx[i]),depth);
        }
    }

    void expand(Key s, int depth) {
        for (int i=0; i<n; ++i) {
            x[i]=(s>>i)&1;
            h[i]=(s>>(i+n))&1;
            pending[i]=(s>>idx[i])&((1u<<width)-1);
        }
        for (int code=0; code<=det; ++code) {
            int y=pending[n-1], c=code, offset=y;
            Key line=0;
            for (int i=0; i<n; ++i) {
                if (idx[i]) {
                    offset+=x[i]+pending[i];
                } else {
                    line|=Key(c&1)<<(i+n);
                    offset=2*offset+x[i]+(c&1);
                    c>>=1;
                }
            }
            int r=((y-offset)%b+b)%b;
            for (int multiple:multiples[r%det]) {
                int initial=(r+multiple)/det;
                int a=initial, high=y;
                Key out=line;
                bool ok=true;
                for (int i=0; i<n; ++i) {
                    int sum=a+high;
                    a=(sum+x[i])%b;
                    out|=Key((sum+x[i])/b)<<i;
                    if (idx[i]) {
                        z[i]=sum-b*h[i];
                        high=pending[i];
                    } else {
                        int temp=sum+((line>>(n+i))&1);
                        high=temp%b;
                        if (temp/b!=h[i] || (!depth && !high)) {
                            ok=false;
                            break;
                        }
                    }
                }
                if (ok && a==initial) finish(0,out,depth);
            }
        }
    }

    void run(const std::vector<int> &digits) {
        std::size_t u=0;
        for (int depth=0; u<queue.size(); ++depth) {
            std::size_t stop=queue.size();
            for (; u<stop; ++u) expand(queue[u],depth);
        }
        std::cout<<b<<' '<<steps<<' '<<queue.size()<<' '<<edges;
        for (int d:digits) {
            Key t=0;
            for (int i=0; i<n; ++i) {
                int c=(2*d>=b);
                t|=(Key(c)<<i)|(Key(c)<<(n+i));
                d=2*d%(b-1);
                if (idx[i]) t|=Key(d)<<idx[i];
            }
            auto it=distances.find(t);
            std::cout<<' '<<(it==distances.end() ? 0 : it->second);
        }
        std::cout<<'\n';
    }
};
}

int main() {
    int b,n;
    std::string bits;
    while (std::cin>>b>>bits>>n) {
        std::vector<int> ds(n);
        for (auto &d:ds) if (!(std::cin>>d)) return 1;
        Plain(b,bits).run(ds);
    }
}
