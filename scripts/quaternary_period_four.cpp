// Exhaust the exact eight-layer Q carry product for period-four growth.
// Integer arithmetic only. No source-width, path-length, or state-count cap.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

using Word = std::uint64_t;
struct Edge { int output, target; };
struct State {
    Word rows;
    unsigned queue, dfa;
    bool operator==(const State& other) const {
        return rows == other.rows && queue == other.queue && dfa == other.dfa;
    }
};
struct StateHash {
    std::size_t operator()(const State& state) const {
        Word x = state.rows ^ (Word(state.queue*41 + state.dfa)*0x9e3779b97f4a7c15ULL);
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
};

std::vector<Edge> columns[64][7];
int middle[64][5];
int dfa[41][7], dfa_mask[41];
constexpr int period = 4, layers = 8, queue_modulus = 2401;

void make_columns() {
    for (int state = 0; state < 64; ++state) {
        int c = state&1, d = (state>>1)&1, e = (state>>2)&1;
        int f = (state>>3)&1, pending = state>>4;
        for (int symbol = 0; symbol < 7; ++symbol) {
            int cc = (symbol+c)/4, u = (symbol+c)%4;
            for (int dd = 0; dd < 2; ++dd) for (int ff = 0; ff < 2; ++ff) {
                int v = symbol+dd-4*d;
                if (v < 0 || v > 3) continue;
                int ee = (u+v+e)/4, a = (u+v+e)%4, z = u+v+ff-4*f;
                if (z < 0 || z > 3) continue;
                columns[state][symbol].push_back({a+pending,
                    cc+2*dd+4*ee+8*ff+16*z});
            }
        }
        // Center code zero means absent; codes one through four mean digits 0..3.
        middle[state][0] = c == d && e == f ? pending : -1;
        for (int x = 0; x < 4; ++x) {
            int z = (2*x+c)%4, a = (2*z+e)%4;
            middle[state][x+1] = (2*x+c)/4 == d && (2*z+e)/4 == f ? a+pending : -1;
        }
    }
}

void propagate(Word rows, int count, int symbol, Word next, int level,
               const std::function<void(int, Word)>& emit) {
    if (!count) { emit(symbol, next); return; }
    for (auto edge : columns[rows&63][symbol])
        propagate(rows>>6, count-1, edge.output,
                  next | (Word(edge.target) << (6*level)), level+1, emit);
}

// Producer closure passes the entire growing radial suffix forward one Q layer
// at a time. The independent checker uses recursive deletion of the first layer.
struct Suffix {
    std::vector<int> pairs;
    int center;
    bool operator<(const Suffix& other) const {
        return pairs != other.pairs ? pairs < other.pairs : center < other.center;
    }
    bool operator==(const Suffix& other) const {
        return pairs == other.pairs && center == other.center;
    }
};
std::vector<Suffix> pass_suffix(int row, const Suffix& suffix) {
    std::vector<std::pair<int, std::vector<int>>> paths{{row, {}}};
    for (int symbol : suffix.pairs) {
        std::vector<std::pair<int, std::vector<int>>> next;
        for (const auto& path : paths) for (auto edge : columns[path.first][symbol]) {
            auto pairs = path.second;
            pairs.push_back(edge.output);
            next.push_back({edge.target, pairs});
        }
        paths = std::move(next);
    }
    std::vector<Suffix> next;
    for (const auto& path : paths) {
        int output = middle[path.first][suffix.center];
        if (output < 0) continue;
        auto pairs = path.second;
        if (suffix.center) pairs.push_back(output);
        next.push_back({pairs, suffix.center ? 0 : output+1});
    }
    return next;
}
int terminal_mask(Word rows, int queue) {
    std::vector<int> required;
    for (int i = 0; i < period; ++i) { required.push_back(queue%7); queue /= 7; }
    int mask = 0;
    for (int center = 0; center < 5; ++center) {
        std::vector<Suffix> suffixes{{{}, center}};
        for (int layer = 0; layer < layers && !suffixes.empty(); ++layer) {
            std::vector<Suffix> next;
            for (const auto& suffix : suffixes) {
                auto outputs = pass_suffix((rows>>(6*layer))&63, suffix);
                next.insert(next.end(), outputs.begin(), outputs.end());
            }
            std::sort(next.begin(), next.end());
            next.erase(std::unique(next.begin(), next.end()), next.end());
            suffixes = std::move(next);
        }
        for (const auto& suffix : suffixes)
            if (suffix.pairs == required && suffix.center == center) { mask |= 1<<center; break; }
    }
    return mask;
}

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "usage: quaternary_period_four DFA_TABLE\n"; return 2; }
    std::ifstream input(argv[1]);
    int count = 0; input >> count;
    if (count != 41) throw std::runtime_error("the frozen DFA must have 41 states");
    for (int i = 0; i < count; ++i) {
        for (int symbol = 0; symbol < 7; ++symbol) input >> dfa[i][symbol];
        input >> dfa_mask[i];
        for (int symbol = 0; symbol < 7; ++symbol)
            if (dfa[i][symbol] < 0 || dfa[i][symbol] >= count) throw std::runtime_error("invalid DFA edge");
        if (dfa_mask[i] < 0 || dfa_mask[i] > 31) throw std::runtime_error("invalid center mask");
    }
    if (!input) throw std::runtime_error("incomplete DFA input");
    make_columns();
    std::vector<State> states;
    std::unordered_map<State, unsigned, StateHash> index;
    index.reserve(1200000);
    for (unsigned bits = 0; bits < (1U<<layers); ++bits) {
        Word rows = 0;
        for (int layer = 0; layer < layers; ++layer)
            rows |= Word(bits&(1U<<layer) ? 28 : 4) << (6*layer);
        State state{rows, 800, 0}; // 800 = 2+2*7+2*7^2+2*7^3.
        index[state] = states.size(); states.push_back(state);
    }
    std::vector<std::vector<std::pair<unsigned, unsigned>>> transitions;
    std::vector<unsigned> masks;
    std::uint64_t edge_count = 0, accepting_labels = 0, accepting_states = 0, complement = 0;
    for (unsigned source = 0; source < states.size(); ++source) {
        State state = states[source]; // Appending targets may reallocate states.
        unsigned mask = terminal_mask(state.rows, state.queue);
        masks.push_back(mask);
        accepting_states += mask != 0;
        for (int bit = 0; bit < 5; ++bit) if (mask&(1U<<bit)) {
            ++accepting_labels; complement += !(dfa_mask[state.dfa]&(1<<bit));
        }
        std::vector<std::pair<unsigned, unsigned>> edges;
        for (int symbol = 0; symbol < 7; ++symbol) {
            std::vector<Word> next_rows;
            propagate(state.rows, layers, symbol, 0, 0, [&](int output, Word rows) {
                if (output == static_cast<int>(state.queue%7)) next_rows.push_back(rows);
            });
            std::sort(next_rows.begin(), next_rows.end());
            next_rows.erase(std::unique(next_rows.begin(), next_rows.end()), next_rows.end());
            for (Word rows : next_rows) {
                State next{rows, state.queue/7+unsigned(symbol)*(queue_modulus/7),
                           unsigned(dfa[state.dfa][symbol])};
                auto inserted = index.emplace(next, states.size());
                if (inserted.second) states.push_back(next);
                edges.push_back({symbol, inserted.first->second});
            }
        }
        std::sort(edges.begin(), edges.end());
        edge_count += edges.size(); transitions.push_back(std::move(edges));
    }
    std::cout << "{\"period\":4,\"maps\":8,\"state_count\":" << states.size()
              << ",\"transition_count\":" << edge_count
              << ",\"accepting_state_count\":" << accepting_states
              << ",\"accepting_center_labels\":" << accepting_labels
              << ",\"complement_accepting_center_labels\":" << complement << ",\"roots\":[";
    for (unsigned i = 0; i < (1U<<layers); ++i) { if (i) std::cout << ','; std::cout << i; }
    std::cout << "],\"states\":[";
    for (unsigned i = 0; i < states.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << '[' << states[i].rows << ',' << states[i].queue << ',' << states[i].dfa << ']';
    }
    std::cout << "],\"terminal_masks\":[";
    for (unsigned i = 0; i < masks.size(); ++i) { if (i) std::cout << ','; std::cout << masks[i]; }
    std::cout << "],\"transitions\":[";
    for (unsigned i = 0; i < transitions.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << '[';
        for (unsigned j = 0; j < transitions[i].size(); ++j) {
            if (j) std::cout << ',';
            std::cout << '[' << transitions[i][j].first << ',' << transitions[i][j].second << ']';
        }
        std::cout << ']';
    }
    std::cout << "]}\n";
}
