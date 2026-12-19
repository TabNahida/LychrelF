// Compute all ten balanced matricizations on ordinary six-digit ancestors.
// Build literal bipartite adjacency lists. Removing duplicate rows/columns,
// zero lines, and then unit pivots gives ranks valid over every field.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using U = std::uint64_t;
using Word = std::array<int,6>;
using Rows = std::vector<std::vector<int>>;

U reverse(U n, U b) {
    U r = 0;
    while (n) {
        r = r*b + n%b;
        n /= b;
    }
    return r;
}

std::vector<Word> inputs(int b) {
    U goal = 0;
    for (int digit : {1,0,b-1,b-2,b-1,0,0}) goal = goal*b + digit;
    U b2 = b*b, b3 = b*b2, b4 = b*b3, b5 = b*b4, b6 = b*b5;
    std::vector<Word> words;
    // Evaluate ordinary integer reversal after the first step. Width
    // never decreases, and a seven-digit number cannot map to the goal.
    for (int a=1; a<=2*b-2; ++a)
        for (int c=0; c<=2*b-2; ++c)
            for (int e=0; e<=2*b-2; ++e) {
                U n = a*(b5+1)+c*(b4+b)+e*(b3+b2);
                while (n < b6) n += reverse(n,b);
                if (n != goal) continue;
                for (int u=std::max(1,a-b+1); u<b && u<=a; ++u)
                    for (int v=std::max(0,c-b+1); v<b && v<=c; ++v)
                        for (int w=std::max(0,e-b+1); w<b && w<=e; ++w)
                            words.push_back({u,v,w,e-w,c-v,a-u});
            }
    return words;
}

Rows transpose(const Rows& rows, int width) {
    Rows cols(width);
    for (int i=0; i<int(rows.size()); ++i)
        for (int j : rows[i]) cols[j].push_back(i);
    return cols;
}

void compact(Rows& a) {
    std::erase_if(a, [](const auto& row) { return row.empty(); });
    std::sort(a.begin(), a.end());
    a.erase(std::unique(a.begin(), a.end()), a.end());
}

int rank(Rows rows) {
    const int width = int(rows.size());
    for (auto& row : rows) {
        std::sort(row.begin(), row.end());
        if (std::adjacent_find(row.begin(), row.end()) != row.end())
            throw std::logic_error("repeated six-digit word");
    }
    compact(rows);
    auto cols = transpose(rows, width);
    compact(cols);
    rows = transpose(cols, int(rows.size()));
    // Degree and xor allow a unit line to locate its sole live neighbor.
    const int split = int(rows.size()), n = split + int(cols.size());
    std::vector<int> degree(n), neighbor(n), todo;
    int edges = 0;
    for (int i=0; i<split; ++i)
        for (int j : rows[i]) {
            ++edges; ++degree[i]; ++degree[split+j];
            neighbor[i] ^= split+j; neighbor[split+j] ^= i;
        }
    for (int i=0; i<n; ++i) if (degree[i]==1) todo.push_back(i);
    int pivots = 0;
    auto erase = [&](int a, int b) {
        if (!degree[b]) return;
        --edges;
        neighbor[b] ^= a;
        if (--degree[b]==1) todo.push_back(b);
    };
    while (!todo.empty()) {
        int i = todo.back();
        todo.pop_back();
        if (!degree[i]) continue;
        if (degree[i] != 1) throw std::logic_error("not a unit line");
        int pivot = neighbor[i];
        if (!degree[pivot]) throw std::logic_error("inactive pivot");
        if (pivot < split) {
            for (int j : rows[pivot]) erase(pivot, split+j);
        } else {
            for (int j : cols[pivot-split]) erase(pivot, j);
        }
        degree[pivot] = 0;
        ++pivots;
    }
    if (edges != 0) throw std::logic_error("unit elimination incomplete");
    return pivots;
}

void scan(int b) {
    if (b<2 || b>80) throw std::invalid_argument("use 2 <= base <= 80 for literal tables");
    auto words = inputs(b);
    std::cout << b << ' ' << words.size();
    for (int i=1; i<5; ++i) for (int j=i+1; j<6; ++j) {
        Rows rows(b*b*b);
        for (const auto& w : words) {
            int r=0, c=0;
            for (int k=0; k<6; ++k) {
                if (k==0 || k==i || k==j) r=r*b+w[k];
                else c=c*b+w[k];
            }
            rows[r].push_back(c);
        }
        std::cout << ' ' << rank(std::move(rows));
    }
    std::cout << '\n';
}
} // namespace

int main() {
    try {
        int b;
        while (std::cin >> std::ws && !std::cin.eof()) {
            if (!(std::cin >> b)) throw std::invalid_argument("invalid base");
            scan(b);
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
