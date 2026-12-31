// Necessary conditions on eventually periodic decimal growth words.
// Enumerate primitive necklaces on four pairs, then extend a separate
// labelled graph for each word. No equality of the sums one turn apart.
#include "decimal_layers.hpp"

#include <iostream>
#include <map>
#include <string>
#include <unordered_map>

namespace {
using namespace std;
using namespace decimal_layers;
using Set = vector<Id>;
struct Hash {
    size_t operator()(const Set &s) const {
        uint64_t r = s.size();
        for (Id x : s)
            r = (r ^ x) * 0x9e3779b97f4a7c15ULL;
        return r ^ (r >> 25);
    }
};

// Each arc stores 2*destination + growth. Remove vertices with no
// incoming walk of arbitrary length, then read labels on sets of vertices.
struct Four {
    static constexpr Id first = 19*19*19, count = 19*first;
    vector<Set> arcs{count};
    vector<array<Id,2>> next;
    unordered_map<Set,Id,Hash> ids;
    vector<const Set *> sets;
    size_t transient = 0, failed = 0;
    vector<string> words;

    void enter(int j, Id gate, Id src, Id dst, Id growth) {
        if (j == 4) {
            arcs[src].push_back(2*dst+growth);
            return;
        }
        for (auto [q,r,k] : rule.moves[gate])
            if (j || (q && r > q%10))
                enter(j+1, k, 19*src+q, 19*dst+r, growth);
    }

    Id index(Set &s) {
        sort(s.begin(), s.end());
        s.erase(unique(s.begin(),s.end()),s.end());
        auto [it,fresh] = ids.try_emplace(move(s), ids.size());
        if (fresh) {
            sets.push_back(&it->first);
            next.push_back({0,0});
        }
        return it->second;
    }

    Four() {
        enter(0, encode(1,0,0), 0,0,0);
        enter(0, encode(10,0,0), 0,0,1);
        Set in(count), dead, start, lag(count, 1);
        for (Id i = first; i < count; ++i)
            for (Id z : arcs[i])
                ++in[z/2];
        for (Id i = first; i < count; ++i)
            if (!in[i])
                dead.push_back(i);
        for (size_t j = 0; j < dead.size(); ++j)
            for (Id z : arcs[dead[j]])
                if (!--in[z/2]) {
                    lag[z/2] = lag[dead[j]]+1;
                    dead.push_back(z/2);
                }
        // FIFO order gives the longest incoming walk plus one.
        for (Id i : dead)
            transient = max(transient, size_t(lag[i]));
        for (Id i = first; i < count; ++i)
            if (in[i])
                start.push_back(i);
        Set empty;
        check(index(empty)==0 && index(start)==1, "bad initial sets");
        for (Id id = 1; id < sets.size(); ++id) {
            Set to[2];
            for (Id i : *sets[id])
                for (Id arc : arcs[i])
                    to[arc%2].push_back(arc/2);
            for (int k : {0,1}) {
                Id j = index(to[k]);
                next[id][k] = j;
            }
        }
    }

    bool repeat(Id s, const string &word) {
        size_t length = word.size();
        while (s) {
            Id v = s;
            for (char c : word) {
                v = next[v][c-'0'];
                ++length;
                if (!v) {
                    // Allow up to a whole turn minus one to align the word.
                    failed = max(failed, length+word.size()-1);
                    return false;
                }
            }
            if (v == s)
                return true;
            check(sets[v]->size() < sets[s]->size(), "round image did not shrink");
            s = v;
        }
        return false;
    }

    // A prefix of a necklace is continued by the period letter or by
    // a larger letter. In the second case the whole new prefix is Lyndon.
    void generate(string &word, size_t period, Id state, size_t limit) {
        if (!state)
            return;
        if (period == word.size() && repeat(state,word))
            words.push_back(word);
        if (word.size() >= limit)
            return;
        char c = word[word.size()-period];
        word += c;
        generate(word, period, next[state][c-'0'], limit);
        if (c == '0') {
            word.back() = '1';
            generate(word, word.size(), next[state][1], limit);
        }
        word.pop_back();
    }

    void list(int limit) {
        failed = 2*limit-1; // includes any failure during the first turn
        string w = "0";
        generate(w,1,next[1][0],limit);
        check(!repeat(next[1][1],"1"), "constant growth");
        cout << "bound " << transient+failed << '\n';
        for (const string &s : words)
            cout << s << '\n';
    }
};

// Fast images of 19-bit masks. The first column is treated separately.
struct Transfer {
    Id lo[1024]{}, hi[512]{};
    void build(const Id *m) {
        for (Id i = 1; i < 1024; ++i)
            lo[i] = Relations::image(m, i);
        for (Id i = 1; i < 512; ++i)
            hi[i] = Relations::image(m, i<<10);
    }
    Id operator()(Id mask) const { return lo[mask&1023] | hi[mask>>10]; }
};

// A growth gate with offset 0..8 does not yet determine the incoming
// high carry. Codes 26..43 and 46..63 store an extra restriction to
// zero or one. Extending that gate resolves the ambiguity.
struct Cells {
    Transfer forward[64], reverse[64];
    vector<Move> options[64][19];
    Cells() {
        for (int k = 0; k < 26; ++k) {
            for (int mode = 0; mode <= (k >= 6 && k < 24 ? 2 : 0); ++mode) {
                int pos = k + 20*mode;
                Id out[19]{}, in[19]{};
                for (auto m : rule.moves[k]) {
                    // q = 10*u + next_offset in a growing row.
                    if (mode && int(m.before) - offset(m.label) != 10*(mode-1))
                        continue;
                    options[pos][m.before].push_back(m);
                    out[m.before] |= 1u << m.after;
                    in[m.after] |= 1u << m.before;
                }
                forward[pos].build(out);
                reverse[pos].build(in);
            }
        }
    }
};
const Cells cells;
constexpr Id mark = 64;

// From a fixed prefix there are at most two outputs (the two inward
// high carries). The mark records equality of every output pair so far.
struct Node {
    Id to[2]{};
    uint8_t gate[2]{}, n = 0;
    void add(Id v, Id k) {
        check(n < 2, "too many carry choices");
        to[n] = v;
        gate[n++] = uint8_t(k);
    }
};

// Bound the possible past and future of a rejected prefix. Keep two
// ports per extended prefix, and one for a leaf. A true addition goes
// up the tree, across a unit edge at its first rejection, then down.
// The single shared vertex 0 represents all fully retained leaves.
// See docs/decimal-templates.md.
struct Context {
    struct Vertex {
        Id first = missing, degree = 0;
        uint16_t past = 0, future = 0;
    };
    struct Link { Id key, next; };
    using Ports = array<Id,2>;
    vector<Vertex> graph{Vertex{}};
    vector<Link> links;
    vector<Ports> parents;
    int remaining;

    explicit Context(int depth) : remaining(depth) {}

    Id make() {
        graph.emplace_back();
        return Id(graph.size()-1);
    }
    void add(Id a, Id b, Id weight) {
        links.push_back({2*b+weight,graph[a].first});
        graph[a].first = Id(links.size()-1);
        ++graph[b].degree;
    }
    void append(const vector<Node> &nodes, const Set &ok, bool first) {
        Id n = Id(nodes.size());
        check(remaining > 0 && (first || parents.size() == n), "score layer");
        check(graph.size()+38ull*n < 150000000 && links.size()+114ull*n < 900000000,
              "score budget");
        --remaining;
        vector<Ports> cellsAt, next;
        cellsAt.reserve(19*n);
        graph.reserve(graph.size()+23*n);
        links.reserve(links.size()+64*n);
        for (Id i = 0; i < n; ++i) {
            for (Id q = 0; q < 19; ++q) {
                Id a = 0, b = 0;
                if (!(ok[i] >> q & 1))
                    a = b = make();
                else if (remaining) {
                    a = make();
                    b = make();
                    next.push_back({a,b});
                }
                cellsAt.push_back({a,b});
                if (!first) {
                    add(parents[i][0],a,0);
                    add(b,parents[i][1],0);
                }
            }
        }
        for (Id i = 0; i < n; ++i)
            for (int j = 0; j < nodes[i].n; ++j) {
                Id k = nodes[i].gate[j] & (mark-1), v = nodes[i].to[j];
                for (auto [q,r,unused] : rule.moves[k]) {
                    if (first && (!q || r <= q%10))
                        continue;
                    if (!((ok[i] >> q) & (ok[v] >> r) & 1))
                        add(cellsAt[19*i+q][1],cellsAt[19*v+r][0],1);
                }
            }
        parents.swap(next);
    }

    // Topological order away from the shared vertex, which saturates
    // both bounds. The independent reader checks every inequality.
    void write() {
        check(!remaining, "incomplete score graph");
        Set order;
        order.reserve(graph.size());
        for (Id i = 0; i < graph.size(); ++i)
            if (!graph[i].degree)
                order.push_back(i);
        graph[0].past = graph[0].future = 65535;
        auto raise = [](uint16_t &v, uint16_t u, Id bit) {
            v = max(v,uint16_t(min(65535u,u+bit)));
        };
        for (size_t h = 0; h < order.size(); ++h) {
            auto &a = graph[order[h]];
            for (Id j = a.first; j != missing; j = links[j].next) {
                Id key = links[j].key;
                auto &b = graph[key/2];
                raise(b.past,a.past,key%2);
                if (--b.degree == 0)
                    order.push_back(key/2);
            }
        }
        check(order.size() == graph.size(),"cyclic score graph");
        for (size_t h = order.size(); h-- > 0;) {
            auto &a = graph[order[h]];
            for (Id j = a.first; j != missing; j = links[j].next) {
                Id key = links[j].key;
                raise(a.future,graph[key/2].future,key%2);
            }
        }
        for (auto &v : graph)
            for (unsigned x : {v.past,v.future}) {
                cout.put(char(x&255));
                cout.put(char(x>>8));
            }
        cout.flush();
        check(bool(cout),"score write");
    }
};

struct Cycle {
    Context *context = nullptr;
    int period;
    uint64_t left = 0, right = 0;
    vector<Node> nodes;
    Set offset;
    explicit Cycle(const string &w) : period(w.size()), nodes(period), offset(period+1) {
        for (int i = 0; i < period; ++i) {
            offset[i] = i;
            nodes[i].add((i+1)%period, mark | encode(w[i]=='0' ? 1 : 10,0,0));
        }
        offset[period] = period;
    }

    // For an insertion test, copy the rows [cut,cut+block) with
    // successor numbers relative to the next row. The two boundary
    // masks must agree after EVERY sweep, not just at convergence.
    int cut = 0, block = 0;
    void boundary(const Set &ok) const {
        auto first = offset[cut], end = offset[cut+1];
        auto other = offset[cut+block];
        check(end-first == offset[cut+block+1]-other &&
              equal(ok.begin()+first, ok.begin()+end, ok.begin()+other),
              "the inserted block does not preserve the sweep");
    }

    void copies(int start, int length) {
        check(0 < start && start < period && 0 < length && length < period-start, "bad cut");
        cut = start;
        block = length;
        for (int d = 1; d <= 64; ++d) {
            auto old = nodes.size();
            int result = extend(d==1, 10000000);
            if (result == 0) {
                cout << d << ' ' << old << '\n';
                return;
            }
            check(result == 1, "insertion check over budget");
        }
        throw runtime_error("no contradiction at these depths");
    }
    uint64_t phases(bool wide = false) const {
        uint64_t result = 0;
        for (int i = 0; i < period; ++i)
            for (Id j = offset[i]; j < offset[i+1]; ++j) {
                const Node &v = nodes[j];
                if ((v.gate[0] | v.gate[1]) & mark) {
                    if (wide)
                        return 1;
                    result |= uint64_t(1) << i;
                    break;
                }
            }
        return result;
    }

    // First remove extensions with no past, then those with no future.
    // A full turn with no change ends each pass. The second pass preserves
    // incoming support because a predecessor can use the same future.
    bool prune(Set &ok, Set &temp, bool outer, bool past) {
        vector<uint64_t> lag(period);
        int t = past ? 0 : period-1;
        int count = 0;
        bool live = true, stable = true;
        for (int unchanged = 0; block || unchanged < period;) {
            int u = (t+1)%period;
            for (Id i = offset[t]; i < offset[t+1]; ++i) {
                auto &a = nodes[i];
                for (int j = 0; j < a.n; ++j) {
                    Id k = a.gate[j] & (mark-1), v = a.to[j];
                    if (outer) {
                        for (auto [q,r,b] : rule.moves[k]) {
                            if (!q || r <= q%10)
                                continue;
                            if (past && (ok[i] >> q & 1))
                                temp[v] |= 1u << r;
                            if (!past && (ok[v] >> r & 1))
                                temp[i] |= 1u << q;
                        }
                    } else if (past)
                        temp[v] |= cells.forward[k](ok[i]);
                    else
                        temp[i] |= cells.reverse[k](ok[v]);
                }
            }
            int row = past ? u : t;
            bool changed = false;
            Id remaining = 0;
            for (Id i = offset[row]; i < offset[row+1]; ++i) {
                Id mask = ok[i] & temp[i];
                changed |= mask != ok[i];
                remaining |= mask;
                ok[i] = mask;
                temp[i] = 0;
            }
            // Charge one more time step than the source when a
            // restriction is new. An unchanged row needs no extra time.
            if (changed)
                lag[row] = max(lag[row], lag[past ? t : u]+1);
            if (block) {
                live &= remaining != 0;
                stable &= !changed;
                if (++count == period) {
                    boundary(ok);
                    if (!live || stable)
                        return live;
                    count = 0;
                    stable = true;
                }
            } else if (!remaining) {
                (past ? left : right) += lag[row];
                return false;
            }
            unchanged = changed ? 0 : unchanged+1;
            t = past ? u : (t+period-1)%period;
        }
        (past ? left : right) += *max_element(lag.begin(),lag.end());
        return true;
    }

    // Return zero for an empty layer, one for a completed extension,
    // and two for an unexamined layer beyond the memory limit.
    int extend(bool outer, Id budget, Set *codes = nullptr, bool append = false) {
        Id n = nodes.size();
        Set ok(n,all_sums), start(n);
        if (!prune(ok,start,outer,true) || !prune(ok,start,outer,false))
            return 0;
        Id count = 0;
        for (Id i = 0; i < n; ++i) {
            start[i] = count;
            count += popcount(ok[i]);
        }
        if (count > budget)
            return 2;
        if (context)
            context->append(nodes,ok,outer);
        Set updated(codes ? count : 0);
        vector<Node> out(count);
        for (Id i = 0; i < n; ++i) {
            auto &a = nodes[i];
            Id id = start[i];
            for (Id s = ok[i]; s; s &= s-1, ++id) {
                Id q = countr_zero(s);
                if (codes)
                    updated[id] = append ? 19*(*codes)[i]+q : (*codes)[i];
                for (int j = 0; j < a.n; ++j) {
                    Id k = a.gate[j] & (mark-1), v = a.to[j];
                    for (auto [unused,r,b] : cells.options[k][q]) {
                        if (outer && (!q || r <= q%10))
                            continue;
                        if (ok[v] >> r & 1) {
                            bool same = r == 2*((q+(k&1))%10);
                            Id tag = b | (same ? a.gate[j]&mark : 0);
                            out[id].add(start[v]+popcount(ok[v]&((1u<<r)-1)), tag);
                        }
                    }
                }
                check(out[id].n, "missing successor after pruning");
            }
        }
        for (int i = 0; i < period; ++i)
            offset[i] = start[offset[i]];
        offset[period] = count;
        nodes.swap(out);
        if (codes)
            codes->swap(updated);
        // Score and projection modes use the very same unfiltered graph.
        if (block || context || codes)
            return 1;
        ++left; // sift needs the incoming edge of each tested source
        return sift() ? 1 : 0;
    }

    // A path through a vertex must admit its carry after some arrival.
    // Offsets -1 and 9 with opposed low carry give ShortCarry's two
    // forced values. All other arrivals leave the choice unconstrained.
    bool sift() {
        vector<uint8_t> permitted(nodes.size());
        for (const Node &a : nodes)
            for (int j = 0; j < a.n; ++j) {
                Id k = a.gate[j] & (mark-1);
                permitted[a.to[j]] |= k == 4 ? 1 : k == 25 ? 2 : 3;
            }
        for (int t = 0; t < period; ++t) {
            bool live = false;
            for (Id i = offset[t]; i < offset[t+1]; ++i) {
                auto &a = nodes[i];
                Id m = permitted[i];
                if (m != 3) {
                    Node b;
                    for (int j = 0; j < a.n && m; ++j) {
                        Id k = a.gate[j] & (mark-1);
                        if (k >= 6 && k < 24)
                            b.add(a.to[j], a.gate[j]+20*m);
                        else if (m == (k >= 2 && k <= 5 ? 2u : 1u))
                            b.add(a.to[j], a.gate[j]);
                    }
                    a = b;
                }
                live |= a.n > 0;
            }
            if (!live)
                return false;
        }
        return true;
    }



    // Project only the first k sums. If history is set, the last tested
    // vertex must be the source of a marked edge. Take its reverse closure.
    void prefixes(int k, int depth, bool history) {
        Set code(period);
        for (int j = 0; j < depth; ++j)
            check(extend(!j, 15000000, &code, j<k) == 1, "incomplete prefix graph");
        Id n = nodes.size();
        vector<uint8_t> allowed(n,!history);
        if (history) {
            Set heads(n,missing), sources, links, queue;
            for (Id i = 0; i < n; ++i) {
                const auto &a = nodes[i];
                for (int j = 0; j < a.n; ++j) {
                    Id v = a.to[j];
                    sources.push_back(i);
                    links.push_back(heads[v]);
                    heads[v] = sources.size()-1;
                    if ((a.gate[j]&mark) && !allowed[i]) {
                        allowed[i] = 1;
                        queue.push_back(i);
                    }
                }
            }
            for (size_t j = 0; j < queue.size(); ++j)
                for (Id e = heads[queue[j]]; e != missing; e = links[e]) {
                    Id u = sources[e];
                    if (!allowed[u]) {
                        allowed[u] = 1;
                        queue.push_back(u);
                    }
                }
        }
        // A mark is counted at its source. The edge on which the visit
        // itself occurs need not lead to another visit.
        cout << n << ' ' << left << ' ' << right << '\n';
        for (int t = 0; t < period; ++t) {
            map<array<Id,2>,Id> tally;
            for (Id i = offset[t]; i < offset[t+1]; ++i) {
                if (!allowed[i])
                    continue;
                Id q = code[i];
                ++tally[{q,0}];
                const auto &a = nodes[i];
                for (int j = 0; j < a.n; ++j) {
                    if (a.gate[j]&mark)
                        ++tally[{q,1}];
                    if (allowed[a.to[j]])
                        ++tally[{q,code[a.to[j]]+2}];
                }
            }
            for (const auto &[pair,value] : tally)
                cout << t << ' ' << pair[0] << ' ' << pair[1] << ' ' << value << '\n';
        }
    }

    // Explore all possible distances from a marked edge to a later one.
    // At depth 13 only one residue modulo 12 survives for 0001.
    void spacing() {
        for (int depth = 0; depth < 13; ++depth)
            check(extend(depth == 0, 2000000) == 1, "incomplete spacing graph");
        Id n = nodes.size();
        Set reached(n), queue;
        auto add = [&](Id i, Id r) {
            if (!(reached[i] >> r & 1)) {
                reached[i] |= 1u << r;
                queue.push_back(r*n+i);
            }
        };
        for (const Node &a : nodes)
            for (int j = 0; j < a.n; ++j)
                if (a.gate[j]&mark)
                    add(a.to[j],1);
        Id mask = 0, first = missing;
        size_t pos = 0;
        for (Id s = 1; pos < queue.size(); ++s) {
            size_t end = queue.size();
            while (pos < end) {
                Id key = queue[pos++];
                const Node &a = nodes[key%n];
                check(key/n == s%12, "distance out of order");
                for (int j = 0; j < a.n; ++j) {
                    if (a.gate[j]&mark) {
                        first = min(first, s);
                        mask |= 1u << (s%12);
                    }
                    add(a.to[j],(s+1)%12);
                }
            }
        }
        cout << n << ' ' << phases() << ' ' << first << ' ' << mask << ' '
             << left << ' ' << right << '\n';
    }

    string test(Id budget, bool wide) {
        for (int j = 0; j < 64; ++j) {
            uint64_t l = left, r = right;
            int state = extend(j == 0, budget);
            if (state == 0)
                return to_string(j+1)+" 0 0 "+to_string(left)+" "+to_string(right);
            if (state == 2)
                return to_string(j)+" "+to_string(nodes.size())+" "+to_string(phases(wide))
                     +" "+to_string(l)+" "+to_string(r);
        }
        return "64 "+to_string(nodes.size())+" "+to_string(phases(wide))
                    +" "+to_string(left)+" "+to_string(right);
    }
};
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc == 2 && string(argv[1]) == "spacing") {
            Cycle("0001").spacing();
        } else if (argc == 4 && string(argv[1]) == "scores") {
            string w = argv[2];
            int depth = stoi(argv[3]);
            check(!w.empty() && w.size() <= 53 && w.find_first_not_of("01") == string::npos &&
                  1 <= depth && depth <= 64, "bad score parameters");
            ios::sync_with_stdio(false);
            Context proof(depth);
            Cycle g(w);
            g.context = &proof;
            for (int i = 0; i < depth; ++i)
                check(g.extend(!i,15000000) == 1,"incomplete score layer");
            proof.write();
        } else if (argc == 6 && string(argv[1]) == "prefixes") {
            string w = argv[2], policy = argv[5];
            int k = stoi(argv[3]), depth = stoi(argv[4]);
            check(!w.empty() && w.size() <= 53 && w.find_first_not_of("01") == string::npos &&
                  1 <= k && k <= 7 && k <= depth && depth <= 64 &&
                  (policy == "all" || policy == "before"), "bad prefix arguments");
            Cycle(w).prefixes(k,depth,policy == "before");
        } else if (argc == 2 && string(argv[1]) == "insert") {
            string s;
            int cut, block;
            while (cin >> s) {
                check(s.size() <= 1024 && s.find_first_not_of("01") == string::npos
                      && bool(cin >> cut >> block), "bad insertion");
                Cycle(s).copies(cut, block);
            }
        } else if (argc == 3 && string(argv[1]) == "list") {
            int n = stoi(argv[2]);
            check(n > 0 && n <= 53, "use a maximum period from 1 to 53");
            Four().list(n);
        } else {
            // Long scans need only the existence of a marked phase.
            bool wide = argc == 4 && string(argv[1]) == "long";
            check(wide || (argc == 4 && string(argv[1]) == "check"), "bad arguments");
            int cap = stoi(argv[2]), threads = stoi(argv[3]);
            check(cap >= 100 && cap <= 60000000 && threads > 0 && threads <= 64, "bad limits");
            vector<string> words;
            string s;
            while (cin >> s) {
                check(s.size() <= (wide ? 512u : 53u) && s.find_first_not_of("01") == string::npos, "bad word");
                words.push_back(s);
            }
            vector<string> result(words.size());
#pragma omp parallel for schedule(dynamic,1) num_threads(threads)
            for (size_t i = 0; i < words.size(); ++i)
                result[i] = Cycle(words[i]).test(cap,wide);
            for (size_t i = 0; i < words.size(); ++i)
                cout << words[i] << ' ' << result[i] << '\n';
        }
        if (!cout)
            return 1;
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
