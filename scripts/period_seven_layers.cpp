// Multi-overflow cases at period seven. Exhaust either the complete
// forward graph or the complete reverse graph, one direction per case.
// A bounded run that exhausts neither is not an exclusion.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = __uint128_t;
using Int = std::int64_t;
using Id = std::uint32_t;
struct Queue {
    std::vector<Word> data;
    std::vector<Id> index;
    size_t head=0;

    size_t slot(Word x) const {
        std::uint64_t h=std::uint64_t(x)*0xbf58476d1ce4e5b9ULL ^
                        std::uint64_t(x>>64)*0x94d049bb133111ebULL;
        h=(h^(h>>32))*0xd6e8feb86659fd93ULL;
        size_t at=(h^(h>>29))&(index.size()-1);
        while (index[at] && data[index[at]-1]!=x) at=(at+1)&(index.size()-1);
        return at;
    }
    bool contains(Word x) const {
        return !index.empty() && index[slot(x)]!=0;
    }
    void push(Word x) {
        if (3*data.size()>=2*index.size()) {
            index.assign(std::max<size_t>(16,index.size()*2),0);
            for (Id i=0; i<data.size(); ++i) index[slot(data[i])]=i+1;
        }
        Id &id=index[slot(x)];
        if (id) return;
        data.push_back(x);
        id=Id(data.size());
    }
    void clear() {
        head=0;
        data.clear();
        index.clear();
    }
};

struct Forward {
    Int b;
    std::string pattern;
    int shift[7], low[7];
    Int mask[7], high[7], factor[7], addend[7];
    Queue q;
    bool first;

    void init(Int base,const std::string &word) {
        b=base;
        pattern=word;
        q.clear();
        int pos=0;
        for (int i=0;i<7;i++) {
            int size=word[i]=='1' ? 1+std::bit_width(std::uint64_t(b)) : 2;
            shift[i]=pos;
            mask[i]=(1LL<<size)-1;
            pos+=size;
            low[i]=0;
            high[i]=0;
        }
        if (pos>128) throw std::logic_error("encoding");
        first=true;
        layer(0,1,0,1,b,0);
        first=false;
    }

    // The current input sum is a*s+v in the unknown first sum s.
    // Carry choices intersect its allowable interval with [lo,hi].
    void layer(int i,Int a,Int v,Int lo,Int hi,Word key) {
        if (i==7) {
            if ((-v)%(a-1)) return;
            Int s=-v/(a-1);
            if (s<lo || s>hi) return;
            for (int j=0;j<7;++j)
                if (pattern[j]=='1') key|=Word(s*factor[j]+addend[j]+1)<<(shift[j]+1);
            q.push(key);
            return;
        }
        bool overflow=pattern[i]=='1';
        for (int f=first && overflow;f<=1;++f) {
            Int left=a*lo+v, right=a*hi+v;
            Int y;
            if (overflow) {
                y=high[i]+f;
                if (y<0 || y>=b) continue;
                left=std::max(left,b*f-1);
                right=std::min(right,b*f+b-1);
                factor[i]=a;
                addend[i]=v-b*f;
            } else {
                y=f-b*high[i];
                left=std::max(left,int(first)-y);
                right=std::min(right,b-1-y);
            }
            for (int C=0;C<=1;++C) {
                Int u=std::max(left,b*C-low[i]), z=std::min(right,b*(C+1)-1-low[i]);
                if (z<u) continue;
                Int start=(u-v+a-1)/a, stop=(z-v)/a;
                if (start>stop) continue;
                int mult=overflow?1:2;
                Word label=C+(overflow ? 0 : 2*f);
                layer(i+1,mult*a,mult*v+low[i]+y-b*C,start,stop,key|(label<<shift[i]));
            }
        }
    }

    void expand() {
        Word state=q.data[q.head++];
        for (int i=0;i<7;++i) {
            Int x=Int((state>>shift[i])&mask[i]);
            low[i]=x&1;
            high[i]=(x>>1)-int(pattern[i]=='1');
        }
        layer(0,1,0,0,2*b-2,0);
    }

    void exclude() const {
        for (int j=1;j<127;++j) {
            Int d=(b-1)/127*j;
            Word t=0;
            for (int i=0;i<7;++i) {
                Int c=2*d/b, rem=2*d%b;
                t|=Word(c+2*(pattern[i]=='1'?rem+1:c))<<shift[i];
                d=rem+c;
            }
            if (q.contains(t)) throw std::runtime_error("terminal reached");
        }
    }
};

// At an overflow, for a fixed U store a two-bit set of possible low
// carries C. Offsets are then U-C. Each queued record is one Cartesian
// product. Unrelated products are never unioned coordinate by coordinate.
struct Option {
    Int start,x;
    int ordinary,f;
    bool exterior;
};
struct Reverse {
    Int b;
    int g, width, span[3], shift[3];
    std::vector<Option> options[3];
    Queue q;

    void init(Int base,const std::string &word) {
        b=base;
        q.clear();
        width=2+std::bit_width(std::uint64_t(b+1));
        int pos=0, length=0;
        g=0;
        for (char a:word) {
            if (a=='1') {
                if (g>=3) throw std::logic_error("group count");
                shift[g]=pos;
                span[g++]=length;
                pos+=2*length+width;
                length=0;
            } else ++length;
        }
        if (pos>128) throw std::logic_error("reverse encoding");
        for (int j=1;j<127;++j) {
            Int d=(b-1)/127*j;
            Word key=0;
            int i=0;
            for (char a:word) {
                int c=2*d>=b;
                d=2*d%(b-1);
                if (a=='1') {
                    key|=Word(4*(d+1)+(1<<c))<<i;
                    i+=width;
                } else {
                    key|=Word(3*c)<<i;
                    i+=2;
                }
            }
            q.push(key);
        }
    }
    void invert(int i,int j,int code,Int t,Int x,int f,int out,bool ok) {
        if (j<0) {
            options[i].push_back({t,x,out,f,ok});
            return;
        }
        int C=(code>>(2*j))&1, H=(code>>(2*j+1))&1;
        for (int h=0;h<=1;++h) {
            Int twice=t+b*(C+h)-H;
            if (twice<0) continue;
            Int s=twice/2;
            int c=twice&1;
            Int a=s+c-b*C, y=s+H-b*h;
            if (a>=0 && a<b && y>=0 && y<b && s<=2*b-2)
                invert(i,j-1,code,s,x,f,out|((c+2*h)<<(2*j)),ok&&!c&&!h&&y>0);
        }
    }
    void join(int i,const Option &v,const Option &first,Word key,bool ok) {
        if (i>=3 || i>=g) throw std::logic_error("group index");
        for (auto &u:options[(i+1)%g]) {
            if (i==g-1 && &u!=&first) continue;
            Int x=v.x, a=u.start-x;
            // For c=0,1 the two actual digits are x+c and a-c.
            int bits=(x>=0 && x<b && a>=0 && a<b)+2*(x>=-1 && x<b-1 && a>=1 && a<=b);
            if (!bits) continue;
            Int U=a-v.f;
            bool root=ok && v.exterior && (bits&1) && a==1;
            Word record=Word(v.ordinary)|(Word(4*(U+1)+bits)<<(2*span[i]));
            Word out=key|(record<<shift[i]);
            if (i==g-1) {
                if (root) throw std::runtime_error("reached exterior");
                q.push(out);
            } else join(i+1,u,first,out,root);
        }
    }
    void expand() {
        Word state=q.data[q.head++];
        for (int i=0;i<g;++i) {
            options[i].clear();
            Word entry=state>>shift[i];
            int ordinary=int(entry&((1<<(2*span[i]))-1));
            Int value=Int((entry>>(2*span[i]))&((1LL<<width)-1));
            Int U=(value>>2)-1;
            for (int C=0;C<=1;++C) if ((value>>C)&1) {
                Int z=U-C;
                if (z< -1 || z>=b) throw std::logic_error("offset");
                for (int f=0;f<=1;++f) {
                    Int s=z+b*f, x=s-b*C;
                    if (s>=0 && s<=2*b-2 && x>=-1 && x<b)
                        invert(i,span[i]-1,ordinary,s,x,f,0,f);
                }
            }
            if (options[i].empty()) return;
        }
        for (const auto &u:options[0]) join(0,u,u,0,true);
    }
};

struct Batch {
    Forward next;
    Reverse prior;
    void run(const std::string &word, int lo, int hi) {
        Int in=0, out=0, back=0, peak=0;
        int heavy=0;
        for (int k=lo;k<=hi;k++) {
            Int b=16129LL*k+1;
            next.init(b,word);
            bool active=false;
            while (true) {
                for (int i=0;i<1024 && next.q.head<next.q.data.size();++i) next.expand();
                if (next.q.head==next.q.data.size()) {
                    next.exclude();
                    break;
                }
                if (!active) {
                    prior.init(b,word);
                    active=true;
                }
                for (int i=0;i<3072 && prior.q.head<prior.q.data.size();++i) prior.expand();
                if (prior.q.head==prior.q.data.size()) {
                    ++back;
                    break;
                }
                if (next.q.head>12000000) {
                    std::cerr<<word<<" "<<k<<" limit, no decision"<<std::endl;
                    throw std::runtime_error("incomplete run");
                }
            }
            in+=1+next.q.head;
            if (active) out+=prior.q.head;
            if (Int(next.q.head)>peak) { peak=next.q.head; heavy=k; }
        }
        std::cout<<word<<' '<<lo<<' '<<hi<<' '<<in<<' '<<out<<' '<<back<<' '<<peak<<' '<<heavy<<std::endl;
    }
};
}

int main() try {
    int low, high;
    std::string word;
    while (std::cin>>word>>low>>high) {
        if ((word!="0000101" && word!="0001001" && word!="0010101") ||
            low<1 || high<low || high>331599) return 2;
        Batch batch;
        batch.run(word,low,high);
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
