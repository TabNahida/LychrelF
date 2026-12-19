// Ordered selection of power-of-two Lychrel seeds, in exact integer arithmetic.
#include "neutral_tree.hpp"
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <string>

using namespace strip;

int main() {
    try {
        int base, pairs, even;
        std::string rank;
        while (std::cin>>base) {
            check(bool(std::cin>>pairs>>even>>rank), "missing query");
            check(base>=2 && std::has_single_bit(unsigned(base)), "base must be a power of two");
            check(pairs>=0 && (even==0 || even==1), "invalid length or parity");
            Tree t(std::countr_zero(unsigned(base)));
            bool select=rank!="-";
            mpz_class index=select ? mpz_class(rank,10) : mpz_class(0);
            check(index>=0, "negative rank");
            using Layer = std::map<Id,mpz_class>;
            std::vector<Layer> paths(1);
            paths[0][0]=1;
            for (int i=0; i<pairs; ++i) {
                Layer next;
                for (const auto& [v,count] : paths.back())
                    t.edges(v,true,[&](Edge e){next[e.dest]+=count*e.weight;});
                if (select) paths.push_back(std::move(next));
                else paths[0]=std::move(next);
            }
            const auto& total=paths.back().at(0);
            check(index<total, "rank outside this length");
            std::cout << total;
            if (select) {
                Word left, right;
                Id current=0;
                for (int i=pairs-1; i>=0; --i) {
                    bool chosen=false;
                    t.edges(current,false,[&](Edge e){
                        if (chosen) return;
                        auto it=paths[i].find(e.dest);
                        if (it==paths[i].end()) return;
                        const auto& count=it->second;
                        if (index>=count*e.weight) {
                            index-=count*e.weight;
                            return;
                        }
                        mpz_class offset=index/count;
                        int high=std::max(0,e.sum-base+1)+int(offset.get_ui());
                        left.push_back(high);
                        right.push_back(e.sum-high);
                        index%=count;
                        current=e.dest;
                        chosen=true;
                    });
                    check(chosen, "no selected arc");
                }
                check(!current && index==0, "failed to return");
                std::cout << " 1 0";
                for (int q : left) std::cout << ' ' << q;
                for (int j=0; j<2+even; ++j) std::cout << ' ' << base-1;
                std::cout << ' ' << base-2 << ' ' << base-1 << " 0";
                for (auto it=right.rbegin(); it!=right.rend(); ++it) std::cout << ' ' << *it;
                std::cout << " 0 0";
            }
            std::cout << std::endl;
        }
        check(std::cin.eof(), "invalid base");
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
