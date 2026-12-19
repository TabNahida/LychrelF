// Exhaustive retained-width Q growth returns at every requested six-map horizon.
// Each radial source represents all digit splits because the first sum depends
// only on opposite digit sums. No machine integer stores the evolving word.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

constexpr int CAPACITY = 256;
using Word = std::array<unsigned char, CAPACITY>;

bool q_step(Word& word, int& width) {
    Word first{};
    int carry = 0;
    for (int i=0; i<width; ++i) {
        const int sum = word[i]+word[width-1-i]+carry;
        first[i] = sum%19;
        carry = sum/19;
    }
    if (carry) return false;
    carry = 1;
    for (int i=0; i<width; ++i) {
        const int sum = first[i]+first[width-1-i]+carry;
        word[i] = sum%19;
        carry = sum/19;
    }
    word[width++] = carry;
    return true;
}

struct Edge { std::uint64_t source, target, earlier_returns; };

int main(int argc, char** argv) {
    try {
        const int maximum_width = argc>1 ? std::stoi(argv[1]) : 8;
        const int maximum_blocks = argc>2 ? std::stoi(argv[2]) : 6;
        const int minimum_width = argc>3 ? std::stoi(argv[3]) : 0;
        if (minimum_width<0 || maximum_width<minimum_width || maximum_width>10 ||
            maximum_blocks<1 || maximum_blocks>32 || maximum_width+6*maximum_blocks>=CAPACITY)
            throw std::invalid_argument("width range must lie in 0..10; block bound must lie in 1..32");
        const int padding[3] = {16,23,9};
        for (int source_width=minimum_width; source_width<=maximum_width; ++source_width) {
            std::uint64_t count=1;
            for (int i=0; i<source_width/2; ++i) count*=37;
            if (source_width%2) count*=19;
            std::vector<std::uint64_t> survived(maximum_blocks,0), failures(6*maximum_blocks,0);
            std::vector<std::vector<Edge>> edges(maximum_blocks);
            for (std::uint64_t code=0; code<count; ++code) {
                Word word{};
                std::uint64_t residual=code;
                for (int i=0; i<source_width/2; ++i) {
                    const int sum=residual%37;
                    residual/=37;
                    word[i]=std::min(sum,18);
                    word[source_width-1-i]=std::max(sum-18,0);
                }
                if (source_width%2) word[source_width/2]=residual;
                int width=source_width;
                std::uint64_t return_mask=0;
                for (int step=1; step<=6*maximum_blocks; ++step) {
                    if (!q_step(word,width)) { ++failures[step-1]; break; }
                    if (step%6) continue;
                    const int blocks=step/6;
                    ++survived[blocks-1];
                    bool matches=true;
                    for (int i=0; i<3*blocks; ++i)
                        if (word[i]+word[width-1-i]!=padding[i%3]) { matches=false; break; }
                    if (!matches) continue;
                    std::uint64_t target=0, place=1;
                    for (int i=0; i<source_width/2; ++i) {
                        target+=place*(word[3*blocks+i]+word[width-1-3*blocks-i]);
                        place*=37;
                    }
                    if (source_width%2) target+=place*word[3*blocks+source_width/2];
                    edges[blocks-1].push_back({code,target,return_mask});
                    return_mask|=std::uint64_t(1)<<(blocks-1);
                }
            }
            std::cout<<"{\"width\":"<<source_width<<",\"radial_centers\":"<<count
                     <<",\"maximum_blocks\":"<<maximum_blocks<<",\"failure_counts_by_step\":[";
            for (std::size_t i=0; i<failures.size(); ++i) { if(i)std::cout<<',';std::cout<<failures[i]; }
            std::cout<<"],\"returns\":[";
            for (int q=0; q<maximum_blocks; ++q) {
                if(q)std::cout<<',';
                std::cout<<"{\"blocks\":"<<q+1<<",\"successful_maps\":"<<6*(q+1)
                         <<",\"survivors\":"<<survived[q]<<",\"edges\":[";
                for (std::size_t i=0; i<edges[q].size(); ++i) {
                    if(i)std::cout<<',';
                    const Edge& edge=edges[q][i];
                    std::cout<<'['<<edge.source<<','<<edge.target<<','<<edge.earlier_returns<<']';
                }
                std::cout<<"]}";
            }
            std::cout<<"]}"<<std::endl;
        }
    } catch (const std::exception& error) {
        std::cerr<<error.what()<<'\n';
        return 2;
    }
}
