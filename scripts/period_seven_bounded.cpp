// Restart a large period-seven case layer by layer. Both engines can
// use this driver. Evicting a cache entry may repeat work but can never
// suppress an as-yet-unexplored state.
#define main seven_primary_driver
#include "period_seven_layers.cpp"
#undef main
#define main seven_audit_driver
#include "audit_period_seven.cpp"
#undef main

namespace {
struct Radial {
    std::vector<Word> level, recent;
    bool zero=false;
    std::uint64_t expanded=0;
    explicit Radial(int bits) : recent(size_t(1)<<bits) {}
    bool fresh(Word w) {
        if (!w) {
            bool old=zero;
            zero=true;
            return !old;
        }
        std::uint64_t h=std::uint64_t(w)*0x9e3779b97f4a7c15ULL ^
                        std::uint64_t(w>>64)*0x94d049bb133111ebULL;
        h=(h^(h>>31))*0xd6e8feb86659fd93ULL;
        auto &s=recent[(h^(h>>29))&(recent.size()-1)];
        if (s==w) return false;
        s=w;
        return true;
    }
    void accept(const std::vector<Word> &values,size_t start=0) {
        expanded+=level.size();
        level.clear();
        for (size_t i=start;i<values.size();i++)
            if (fresh(values[i])) level.push_back(values[i]);
        if (level.size()>10000000) throw std::runtime_error("frontier guard");
    }
    template<class Engine> void primary(Engine &e) {
        e.q.clear();
        for (Word s:level) e.q.push(s);
        size_t now=e.q.data.size();
        while (e.q.head<now) e.expand();
        accept(e.q.data,now);
    }
};

void run(bool audit,const std::string &word,int k,int bits) {
    Audit a(word);
    Forward f;
    Reverse r;
    Radial from(bits), to(bits);
    if (audit) {
        a.prepare(k);
        a.inward(0,true);
        for (Code s:a.stable) if (a.front.member(s)) throw std::logic_error("root hit");
        from.accept(a.front.values);
        a.start_reverse();
        to.accept(a.back.values);
    } else {
        N b=16129LL*k+1;
        f.init(b,word);
        f.exclude();
        from.accept(f.q.data);
        r.init(b,word);
        to.accept(r.q.data);
    }
    std::uint64_t mark=0;
    while (!from.level.empty() && !to.level.empty()) {
        bool inward=from.expanded*(audit?2:3)<=to.expanded;
        if (audit) {
            if (inward) {
                a.front.reset();
                for (Code x:from.level) a.inward(x,false);
                for (Code s:a.stable) if (a.front.member(s)) throw std::logic_error("hit");
                from.accept(a.front.values);
            } else {
                a.back.reset();
                for (Code x:to.level) a.outward(x);
                to.accept(a.back.values);
            }
        } else if (inward) {
            from.primary(f);
            f.exclude();
        } else to.primary(r);
        if (from.expanded+to.expanded>=mark) {
            std::cerr<<word<<" "<<k<<" "<<from.expanded<<" "<<from.level.size()<<" "
                     <<to.expanded<<" "<<to.level.size()<<std::endl;
            mark+=10000000;
        }
    }
    std::cout<<(audit?"audit":"primary")<<" "<<word<<" "<<k<<" "<<bits<<" "
             <<from.expanded+1<<" "<<to.expanded<<" "<<int(to.level.empty())<<std::endl;
}
}

int main() try {
    int k,bits;
    std::string engine,word;
    while (std::cin>>engine>>word>>k>>bits) {
        if ((word!="0001001" && word!="0000101" && word!="0010101") ||
            k<1 || k>331599 || bits<12 || bits>28 ||
            (engine!="primary" && engine!="audit")) return 2;
        run(engine=="audit",word,k,bits);
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr<<e.what()<<std::endl;
    return 1;
}
