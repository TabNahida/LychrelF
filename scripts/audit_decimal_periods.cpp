// Independent decimal period audit. Generate words backwards, with
// ordinary high/low carries and no pre-filter on initial pairs. Extend
// the temporal graphs by indexing edges by the incoming high carry.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using namespace std;
using U = uint32_t;
using List = vector<U>;
constexpr U sentinel = numeric_limits<U>::max();
void require(bool ok, const char *message) {
    if (!ok)
        throw logic_error(message);
}

struct SetHash {
    size_t operator()(const List &v) const {
        size_t x = 0;
        for (U u : v)
            x = 1000003*x + u + 1;
        return x;
    }
};
struct Words {
    static constexpr U floor = 19*19*19, ceil = 19*floor;
    unordered_map<List,U,SetHash> index;
    vector<const List *> data;
    vector<array<U,2>> edges;
    vector<string> answer;
    size_t stop = 0;
    U insert(List &a) {
        auto [pos, created] = index.try_emplace(move(a), index.size());
        if (created) {
            data.push_back(&pos->first);
            edges.push_back({});
        }
        return pos->second;
    }

    Words() {
        vector<List> pred(ceil);
        List starts, empty;
        for (U x = floor; x < ceil; ++x) {
            starts.push_back(x);
            for (int incoming : {0,1}) {
                int q[4], h[4];
                U z = x;
                int rise = incoming;
                for (int i = 3; i >= 0; --i) {
                    q[i] = z%19;
                    z /= 19;
                    h[i] = (q[i]+rise)%10;
                    rise = (q[i]+rise)/10;
                }
                U y = 0;
                int c = 0;
                for (int i = 0; i < 4; ++i) {
                    int high = i < rise ? 1 : h[i-rise];
                    y = y*19+(q[i]+c)%10+high;
                    c = (q[i]+c)/10;
                }
                require(y >= floor && y < ceil, "invalid output");
                pred[y].push_back(2*x+rise);
            }
        }
        require(insert(empty)==0 && insert(starts)==1, "initial sets");
        for (U i = 1; i < data.size(); ++i) {
            List v[2];
            for (U y : *data[i])
                for (U z : pred[y])
                    v[z&1].push_back(z/2);
            for (int b : {1,0}) {
                auto &a = v[b];
                sort(a.begin(),a.end());
                a.erase(unique(a.begin(),a.end()),a.end());
                U j = insert(a);
                edges[i][b] = j;
            }
        }
    }

    bool repeats(const string &w, U v) {
        size_t length = w.size();
        while (v) {
            U old = v;
            for (char b : w) {
                v = edges[v][b-'0'];
                ++length;
                if (!v) {
                    stop = max(stop, length+w.size()-1);
                    return false;
                }
            }
            if (v == old)
                return true;
            require(data[v]->size() < data[old]->size(),"unexpected preimage size");
        }
        return false;
    }

    // A nonconstant least rotation starts with a longest run of zeroes.
    // Test strict minimality against every rotation before reporting it.
    void walk(string &s, int run, int leading, U v, int limit) {
        if (!v)
            return;
        if (s.back() == '1') {
            bool minimal = true;
            string z = s+s;
            for (size_t i = 1; i < s.size() && minimal; ++i)
                minimal = z.compare(i,s.size(),s) > 0;
            if (minimal && repeats(s,v)) {
                string word(s.rbegin(),s.rend()), best = word;
                z = word+word;
                for (size_t i = 1; i < word.size(); ++i)
                    if (z.compare(i,word.size(),best) < 0)
                        best = z.substr(i,word.size());
                answer.push_back(best);
            }
        }
        if (int(s.size()) == limit)
            return;
        s.push_back('1');
        walk(s,0,leading ? leading : run,edges[v][1],limit);
        if (!leading || run < leading) {
            s.back() = '0';
            walk(s,run+1,leading,edges[v][0],limit);
        }
        s.pop_back();
    }
    void list(int limit) {
        stop = 2*limit-1;
        require(!repeats("1",edges[1][1]) && !repeats("0",edges[1][0]), "constant word");
        string s = "0";
        walk(s,1,0,edges[1][0],limit);
        sort(answer.begin(),answer.end());
        cout << "bound " << stop << '\n';
        for (const string &x : answer)
            cout << x << '\n';
    }
};

constexpr U flag = U(1)<<31, all = (U(1)<<19)-1;
struct Mask {
    U first[512]{}, last[1024]{};
    void add(int i, int j) {
        int width = i<9 ? 512 : 1024, step = 1 << (i<9 ? i : i-9);
        for (int x = step; x < width; x += 2*step)
            for (int r = 0; r < step; ++r)
                (i<9 ? first : last)[x+r] |= U(1)<<j;
    }
    U operator()(U x) const { return first[x&511] | last[x>>9]; }
};
struct Laws {
    // high = 10 means the digit comes from the current pair (flat step).
    Mask pre[11][2][2], post[11][2][2];
    explicit Laws(bool mark = false) {
        for (int high = 0; high <= 10; ++high)
            for (int low : {0,1})
                for (int x = 0; x <= 18; ++x)
                    for (int inner : {0,1}) {
                        int u = (x+inner)/10;
                        int h = high == 10 ? (x+inner)%10 : (high+u)%10;
                        if (mark && h != (x+low)%10)
                            continue;
                        int y = h+(x+low)%10;
                        pre[high][low][u].add(y,x);
                        post[high][low][u].add(x,y);
                    }
    }
};
const Laws law, equal_digits(true);

struct Prefix {
    // next[u] refers to the edge with incoming high carry u.
    U next[2]{sentinel,sentinel};
    uint8_t low = 0, last = 0;
};

// Each score bounds the available past and future of a partial
// trajectory, clipped at 65535. No deletion ranks or topological sort
// from the generator are used here. Validate every transfer instead.
struct ScoreReader {
    struct Point { U past, future; };
    struct Range { Point entry, exit; };
    int k, depth, left, right, layer = 0;
    uint64_t read = 0, moves = 0;
    vector<Range> bounds;
    map<array<U,2>,U> counts;
    Point point() {
        unsigned char bytes[4];
        require(bool(cin.read(reinterpret_cast<char*>(bytes),4)),"short score file");
        ++read;
        return {bytes[0]+256u*bytes[1],bytes[2]+256u*bytes[3]};
    }
    ScoreReader(int k, int depth, int l, int r) :
        k(k), depth(depth), left(l), right(r) {
        Point terminal = point();
        require(terminal.past == 65535 && terminal.future == 65535,"terminal scores");
    }
    static void transfer(Point a, Point b, U weight) {
        require(b.past >= min(65535u,a.past+weight) &&
                a.future >= min(65535u,b.future+weight),"bad score inequality");
    }
    void check_layer(const string &word, const vector<Prefix> &v, const List &base,
                     const List &keep, const List &codes, U place, U size) {
        ++layer;
        require((layer == 1 || v.size() == bounds.size()) && v.size() <= 4000000,
                "score shape");
        vector<Range> cases(19*v.size()), next(size);
        U end = 0;
        for (U t = 0; t < word.size(); ++t) {
            for (U i = base[t]; i < base[t+1]; ++i)
                end += popcount(keep[i]);
            // The ordinary verifier numbers every phase in decreasing
            // lexicographic order. Read the proof in the opposite order.
            U id = end;
            for (U i = base[t+1]; i-- > base[t];) {
                for (U q = 0; q < 19; ++q) {
                    bool active = keep[i] >> q & 1;
                    bool leaf = !active || layer == depth;
                    Range &u = cases[19*i+q];
                    if (active && leaf)
                        u = {{65535,65535},{65535,65535}};
                    else {
                        u.entry = point();
                        u.exit = leaf ? u.entry : point();
                    }
                    if (active)
                        next[--id] = u;
                    if (layer > 1) {
                        transfer(bounds[i].entry,u.entry,0);
                        transfer(u.exit,bounds[i].exit,0);
                    }
                    if (leaf && u.entry.past >= U(left) && u.entry.future >= U(right)) {
                        require(layer >= k,"unresolved short prefix");
                        U key = codes[i]+place*q, a = 0;
                        for (int s = 0; s < k; ++s) {
                            a = 19*a + key%19;
                            key /= 19;
                        }
                        ++counts[{t,a}];
                    }
                }
            }
        }
        for (U t = 0; t < word.size(); ++t) {
            bool grow = word[t] == '1';
            for (U i = base[t]; i < base[t+1]; ++i) {
                const auto &a = v[i];
                for (U q = layer == 1; q < 19; ++q)
                    for (U bit : {1u,0u}) {
                        U c = (q+bit)/10, to = a.next[c];
                        if (to == sentinel)
                            continue;
                        U j = to&~flag;
                        U h = grow ? (a.last+c)%10 : (q+bit)%10;
                        U r = h+(q+a.low)%10;
                        if ((layer == 1 && !h) || (keep[i] >> q & keep[j] >> r & 1))
                            continue;
                        ++moves;
                        transfer(cases[19*i+q].exit,cases[19*j+r].entry,1);
                    }
            }
        }
        bounds.swap(next);
    }
    void finish() {
        require(cin.peek() == char_traits<char>::eof() && cin.eof(), "extra score data");
        cout << read << ' ' << moves << ' ' << bounds.size() << '\n';
        for (auto &[key,n] : counts)
            cout << key[0] << ' ' << key[1] << ' ' << n << '\n';
    }
};

struct Verifier {
    ScoreReader *proof = nullptr;
    int p;
    const string &word;
    List base;
    vector<Prefix> v;
    uint64_t before = 0, after = 0;

    explicit Verifier(const string &w) : p(w.size()), word(w), base(p+1), v(p) {
        for (int i = 0; i < p; ++i) {
            base[i+1] = i+1;
            v[i].next[w[i]-'0'] = U((i+1)%p) | flag;
        }
    }

    // For an insertion test, copy the rows [cut,cut+block) with
    // successor numbers relative to the next row. The two boundary
    // masks must agree after EVERY sweep, not just at convergence.
    int cut = 0, block = 0;
    void boundary(const List &keep) const {
        auto first = base[cut], end = base[cut+1];
        auto other = base[cut+block];
        require(end-first == base[cut+block+1]-other &&
              equal(keep.begin()+first, keep.begin()+end, keep.begin()+other),
              "the inserted block does not preserve the sweep");
    }

    void copies(int start, int length) {
        require(0 < start && start < p && 0 < length && length < p-start, "bad cut");
        cut = start;
        block = length;
        for (int d = 1; d <= 64; ++d) {
            auto old = v.size();
            int result = grow(d==1, 10000000);
            if (result == -1) {
                cout << d << ' ' << old << '\n';
                return;
            }
            require(result == 1, "insertion check over budget");
        }
        throw runtime_error("no contradiction at these depths");
    }
    uint64_t hits(bool wide = false) const {
        uint64_t mask = 0;
        for (int t = 0; t < p; ++t)
            for (U i = base[t]; i < base[t+1]; ++i)
                for (U w : v[i].next)
                    if (w != sentinel && (w&flag)) {
                        if (wide)
                            return 1;
                        mask |= uint64_t(1)<<t;
                    }
        return mask;
    }

    // Delete sinks first, then sources. Only revisit a layer when its
    // neighbour changed. All surviving extensions at a vertex are a mask.
    bool restrict_rows(List &keep, List &temp, bool future) {
        vector<uint64_t> distance(p);
        deque<int> tasks;
        vector<bool> pending(p,true);
        for (int i = 0; i < p; ++i)
            tasks.push_back(future ? p-1-i : i);
        bool any = true, changed = false;
        while (!tasks.empty()) {
            int t = tasks.front();
            tasks.pop_front();
            pending[t] = false;
            bool growth = word[t]=='1';
            for (U i = base[t]; i < base[t+1]; ++i) {
                auto &a = v[i];
                int h = growth ? a.last : 10;
                for (int u : {0,1})
                    if (a.next[u] != sentinel) {
                        U j = a.next[u]&~flag;
                        if (future)
                            temp[i] |= law.pre[h][a.low][u](keep[j]);
                        else
                            temp[j] |= law.post[h][a.low][u](keep[i]);
                    }
            }
            int row = future ? t : (t+1)%p;
            U live = 0, diff = 0;
            for (U i = base[row]; i < base[row+1]; ++i) {
                diff |= keep[i]&~temp[i];
                keep[i] &= temp[i];
                live |= keep[i];
                temp[i] = 0;
            }
            if (diff) {
                int source = future ? (t+1)%p : t;
                distance[row] = max(distance[row], distance[source]+1);
            }
            if (block) {
                any &= live != 0;
                changed |= diff != 0;
                if (tasks.empty()) {
                    boundary(keep);
                    if (!any || !changed)
                        return any;
                    for (int r = 0; r < p; ++r)
                        tasks.push_back(future ? p-1-r : r);
                    changed = false;
                }
                continue;
            }
            if (!live) {
                (future ? after : before) += distance[row];
                return false;
            }
            int next = (t+(future ? p-1 : 1))%p;
            if (diff && !pending[next]) {
                tasks.push_back(next);
                pending[next] = true;
            }
        }
        (future ? after : before) += *max_element(distance.begin(), distance.end());
        return true;
    }

    int grow(bool first, U cap, List *labels = nullptr, U place = 0) {
        List keep(v.size(),first ? all-1 : all), start(v.size());
        if (!restrict_rows(keep,start,true) || !restrict_rows(keep,start,false))
            return -1;
        U n = 0;
        for (U i = 0; i < v.size(); ++i) {
            start[i] = n;
            n += popcount(keep[i]);
        }
        if (n > cap)
            return 0;
        if (proof)
            proof->check_layer(word,v,base,keep,*labels,place,n);
        List updated(labels ? n : 0);
        vector<Prefix> more(n);
        List split(p+1);
        for (int t = 0; t < p; ++t) {
            bool growth = word[t]=='1';
            split[t+1] = t+1<p ? start[base[t+1]] : n;
            for (U i = base[t]; i < base[t+1]; ++i) {
                U z = start[i];
                auto &a = v[i];
                for (U bits = keep[i]; bits;) {
                    U q = bit_width(bits)-1;
                    bits ^= U(1)<<q;
                    if (labels)
                        updated[z] = (*labels)[i] + place*q;
                    auto &b = more[z++];
                    b.low = (q+a.low)/10;
                    b.last = q%10;
                    for (U inner : {0u,1u}) {
                        U u = (q+inner)/10, arc = a.next[u];
                        if (arc == sentinel)
                            continue;
                        U h = growth ? (a.last+u)%10 : (q+inner)%10;
                        U l = (q+a.low)%10;
                        require(!first || h>0, "leading zero");
                        U dst = arc&~flag;
                        if (keep[dst] >> (h+l) & 1) {
                            U tag = h == l ? arc&flag : 0;
                            // Number extensions in decreasing order of q.
                            b.next[inner] = tag | (start[dst]+popcount(keep[dst]>>(h+l+1)));
                        }
                    }
                    require(b.next[0] != sentinel || b.next[1] != sentinel,"unmatched extension");
                }
            }
        }
        base.swap(split);
        v.swap(more);
        if (labels)
            labels->swap(updated);
        // Scores are attached to the graph before the two-step carry filter.
        if (block || proof || labels)
            return 1;
        ++before;
        if (!sift())
            return -1;
        return 1;
    }

    // Propagate one forced carry between consecutive rows. The pair
    // before the cut has residue 9 exactly when last == 9.
    bool sift() {
        vector<uint8_t> allowed(v.size());
        for (int t = 0; t < p; ++t)
            for (U i = base[t]; i < base[t+1]; ++i) {
                const auto &a = v[i];
                for (int k = 0; k < 2; ++k)
                    if (a.next[k] != sentinel) {
                        int mask = 3;
                        if (word[t] == '1' && a.last == 9 && k != a.low)
                            mask = 1 << a.low;
                        allowed[a.next[k]&~flag] |= mask;
                    }
            }
        for (int t = 0; t < p; ++t) {
            bool live = false;
            for (U i = base[t]; i < base[t+1]; ++i)
                for (int k = 0; k < 2; ++k) {
                    if (!(allowed[i] >> k & 1))
                        v[i].next[k] = sentinel;
                    live |= v[i].next[k] != sentinel;
                }
            if (!live)
                return false;
        }
        return true;
    }



    // Record the outer sums least significant first. The independent
    // projection computes reachability by sweeps in descending time order.
    void prefixes(int k, int depth, bool history) {
        List label(p);
        U place = 1;
        for (int d = 1; d <= depth; ++d) {
            require(grow(d==1,15000000,&label, d<=k ? place : 0)==1, "incomplete prefix graph");
            if (d <= k)
                place *= 19;
        }
        auto unpack = [k](U code) {
            U q = 0;
            for (int j = 0; j < k; ++j) {
                q = 19*q + code%19;
                code /= 19;
            }
            return q;
        };
        vector<uint8_t> seen(v.size(),!history);
        bool changed = history;
        while (changed) {
            changed = false;
            for (int t = p-1; t >= 0; --t) {
                for (U i = base[t]; i < base[t+1]; ++i) {
                    if (seen[i])
                        continue;
                    for (U u : v[i].next)
                        if (u != sentinel && ((u&flag) || seen[u&~flag])) {
                            seen[i] = 1;
                            changed = true;
                            break;
                        }
                }
            }
        }
        cout << v.size() << ' ' << before << ' ' << after << '\n';
        map<array<U,3>,U> counts;
        for (int t = 0; t < p; ++t) {
            for (U i = base[t]; i < base[t+1]; ++i) {
                if (!seen[i])
                    continue;
                U s = unpack(label[i]);
                ++counts[{U(t),s,0}];
                // When a new high digit is delayed, both choices at the
                // inner boundary can give the same output prefix.
                for (int h = 0; h < 2; ++h) {
                    U u = v[i].next[h];
                    if (u == sentinel || (h && u == v[i].next[0]))
                        continue;
                    if (u&flag)
                        ++counts[{U(t),s,1}];
                    if (seen[u&~flag])
                        ++counts[{U(t),s,2+unpack(label[u&~flag])}];
                }
            }
        }
        for (const auto &[idx,total] : counts)
            cout << idx[0] << ' ' << idx[1] << ' ' << idx[2] << ' ' << total << '\n';
    }

    // Reverse breadth-first traversal. Start at the sources of marks,
    // measuring zero steps there. A previous mark costs one more step
    // than the distance reached at its destination.
    void spacing() {
        for (int d = 1; d <= 13; ++d)
            require(grow(d == 1, 2000000) == 1, "incomplete spacing graph");
        U n = v.size();
        List index(n+1), prev, seen(n);
        deque<pair<U,U>> todo;
        for (U i = 0; i < n; ++i)
            for (U arc : v[i].next)
                if (arc != sentinel) {
                    ++index[(arc&~flag)+1];
                    if ((arc&flag) && !seen[i]) {
                        seen[i] = 1;
                        todo.emplace_back(i,0);
                    }
                }
        for (U i = 1; i <= n; ++i)
            index[i] += index[i-1];
        prev.resize(index[n]);
        List pos = index;
        for (U i = 0; i < n; ++i)
            for (U arc : v[i].next)
                if (arc != sentinel)
                    prev[pos[arc&~flag]++] = i|(arc&flag);
        U minimum = sentinel, possible = 0;
        while (!todo.empty()) {
            auto [j,d] = todo.front();
            todo.pop_front();
            U mask = 1u << ((d+1)%12);
            for (U k = index[j]; k < index[j+1]; ++k) {
                U i = prev[k]&~flag;
                if (prev[k]&flag) {
                    minimum = min(minimum,d+1);
                    possible |= mask;
                }
                if (!(seen[i]&mask)) {
                    seen[i] |= mask;
                    todo.emplace_back(i,d+1);
                }
            }
        }
        cout << n << ' ' << hits() << ' ' << minimum << ' ' << possible << ' '
             << before << ' ' << after << '\n';
    }

    string check(U cap, bool wide) {
        int d = 0;
        while (d < 64) {
            uint64_t l = before, r = after;
            int status = grow(!d, cap);
            if (status < 0)
                return to_string(d+1)+" 0 0 "+to_string(before)+" "+to_string(after);
            if (!status) {
                before = l;
                after = r;
                break;
            }
            ++d;
        }
        return to_string(d)+" "+to_string(v.size())+" "+to_string(hits(wide))
               +" "+to_string(before)+" "+to_string(after);
    }
};

// Remember the supported sums at the flat anchor. Number the children
// of each prefix in increasing order. Keep the parent/sum pairs so a
// backwards pass can remove dead prefixes before the next round.
// This replay never stores a list of strings.
struct Projection {
    vector<List> live, base, parent;
    List mapped;
    void reset() {
        mapped.assign(1,0);
        parent.clear();
    }
    void restrictAt(int col, List &keep, U first, U end) const {
        if (col > int(live.size()))
            return;
        require(end-first == mapped.size(), "prefix coordinates");
        const auto &masks = live[col-1];
        for (U i = first; i < end; ++i)
            keep[i] &= masks.at(mapped[i-first]);
    }
    void remember(int col, const List &keep, U first, U end) {
        require(int(parent.size())+1 == col, "out of order");
        parent.emplace_back();
        auto &next = parent.back();
        List links;
        for (U i = first; i < end; ++i) {
            U choices = keep[i];
            require(choices < 1024 && i-first < 100000000, "invalid flat mark");
            for (U m = choices; m; m &= m-1) {
                U d = countr_zero(m);
                next.push_back(10*(i-first)+d);
                if (col <= int(live.size())) {
                    U k = mapped.at(i-first), mask = live[col-1].at(k);
                    require(mask >> d & 1, "prefix left the projected set");
                    links.push_back(base[col-1].at(k)+popcount(mask & ((1u<<d)-1)));
                }
            }
        }
        mapped.swap(links);
    }
    string extreme(bool last) const {
        string word;
        U at = 0;
        for (size_t i = 0; i < live.size(); ++i) {
            U m = live[i].at(at);
            require(m != 0, "unreachable trie node");
            word += char('0'+(last ? 31-countl_zero(m) : countr_zero(m)));
            at = base[i].at(at)+(last ? popcount(m)-1 : 0);
        }
        return word;
    }
    void project(int depth) {
        require(depth >= 1 && depth >= int(live.size()) && depth <= int(parent.size()),
                "bad projection");
        live.assign(depth,List());
        base.assign(depth,List());
        List valid(parent.back().size(),1);
        U total = 0;
        for (int i = int(parent.size())-1; i >= 0; --i) {
            List masks(i ? parent[i-1].size() : 1);
            for (size_t j = 0; j < valid.size(); ++j) {
                if (valid[j]) {
                    U code = parent[i][j];
                    masks.at(code/10) |= 1u<<(code%10);
                }
            }
            if (i < depth) {
                U size = 0;
                for (U mask : masks) {
                    if (!mask)
                        continue;
                    live[i].push_back(mask);
                    base[i].push_back(size);
                    size += popcount(mask);
                }
                if (i+1 == depth)
                    total = size;
                else
                    require(size == live[i+1].size(), "projection ranks");
            }
            valid.swap(masks);
        }
        require(total > 0, "empty projection");
        cout << "keep " << depth << ' ' << total << ' ' << extreme(false)
             << ' ' << extreme(true) << '\n';
    }
};

// Open intervals used for the short-period palindrome test. Here time
// zero is the anchor, with an optional palindrome test. The last vertex has no outgoing edge.
struct Open {
    int first, last, phase;
    vector<uint8_t> equal;
    int origin;
    string bits;
    vector<Prefix> state;
    List begin;
    U at(int t) const { return begin[t-first]; }
    Open(const string &w, int p, int a, int b, const vector<int> &marks) :
        first(a), last(b), phase(p), equal(b-a), origin(a), bits(w), state(b-a+1), begin(b-a+2) {
        for (int t : marks) {
            require(a <= t && t < b && !equal[t-a], "mark outside window or repeated");
            equal[t-a] = 1;
        }
        for (int i = 0; i < int(begin.size()); ++i)
            begin[i] = i;
        for (int t = a; t < b; ++t)
            state[t-a].next[gain(t)] = t-a+1;
    }
    bool gain(int t) const {
        int n = bits.size();
        return bits[((t+phase)%n+n)%n]=='1';
    }
    bool step(int col, int lo, int hi, Projection *prefixes = nullptr,
              Projection *peer = nullptr, int offset = 0) {
        require(first <= lo && lo <= 0 && 1 <= hi && hi <= last, "window expanded");
        List keep(state.size(), col == 1 ? all-1 : all), temp(state.size());
        if (prefixes)
            prefixes->restrictAt(col,keep,at(0),at(1));
        bool active = peer && first <= offset && offset < last && col <= int(peer->live.size());
        if (active)
            peer->restrictAt(col,keep,at(offset),at(offset+1));
        for (bool backward : {true,false}) {
            for (int k = 0; k < last-first; ++k) {
                int t = backward ? last-1-k : first+k;
                bool gain_here = gain(t);
                auto &rules = equal[t-origin] ? equal_digits : law;
                for (U i = at(t); i < at(t+1); ++i) {
                    auto &a = state[i];
                    int h = gain_here ? a.last : 10;
                    for (int u : {1,0}) {
                        U j = a.next[u];
                        if (j == sentinel)
                            continue;
                        if (backward)
                            temp[i] |= rules.pre[h][a.low][u](keep[j]);
                        else
                            temp[j] |= rules.post[h][a.low][u](keep[i]);
                    }
                }
                int row = t+!backward;
                U live = 0;
                for (U i = at(row); i < at(row+1); ++i) {
                    keep[i] &= temp[i];
                    live |= keep[i];
                    temp[i] = 0;
                }
                if (!live)
                    return false;
            }
        }
        if (prefixes)
            prefixes->remember(col,keep,at(0),at(1));
        if (active && lo <= offset && offset < hi)
            peer->remember(col,keep,at(offset),at(offset+1));
        List split;
        uint64_t n = 0;
        for (int t = lo; t <= hi; ++t) {
            split.push_back(n);
            for (U i = at(t); i < at(t+1); ++i) {
                temp[i] = U(n);
                n += popcount(keep[i]);
            }
            require(n < 100000000, "window too large");
        }
        split.push_back(n);
        vector<Prefix> fresh(n);
        for (int t = lo; t < hi; ++t) {
            bool grow = gain(t);
            for (U i = at(t); i < at(t+1); ++i) {
                auto &a = state[i];
                U id = temp[i];
                for (U live=keep[i]; live;) {
                    U q = countr_zero(live);
                    live &= live-1;
                    auto &b = fresh[id++];
                    b.low = (q+a.low)/10;
                    b.last = q%10;
                    for (U carry : {1u,0u}) {
                        U u = (q+carry)/10, j = a.next[u];
                        if (j == sentinel)
                            continue;
                        int h = grow ? (a.last+u)%10 : (q+carry)%10;
                        int l = (q+a.low)%10;
                        if ((col == 1 && h == 0) || (equal[t-origin] && h != l))
                            continue;
                        if (keep[j] >> (h+l) & 1)
                            b.next[carry] = temp[j]+popcount(keep[j]&((1u<<(h+l))-1));
                    }
                    require(b.next[0] != sentinel || b.next[1] != sentinel,"no continuation");
                }
            }
        }
        state.swap(fresh);
        begin.swap(split);
        first = lo;
        last = hi;
        return true;
    }
};

void windows(bool marked, int gap = 0) {
    string w;
    while (cin >> w) {
        int p, a, b, depth;
        require(w.size() <= 1024u && w.find_first_not_of("01")==string::npos, "word");
        require(bool(cin >> p >> a >> b >> depth) && 0 <= p && p < int(w.size())
                && -30000 <= a && a <= 0 && 1 <= b && b <= 30000
                && 0 <= depth && depth <= 500, "window parameters");
        vector<int> marks;
        if (marked)
            marks.push_back(0);
        if (gap)
            marks.push_back(gap);
        Open test(w,p,a,b,marks);
        cout << w << ' ' << p;
        for (int j = 1; j <= depth; ++j) {
            int l, r;
            require(bool(cin >> l >> r) && test.step(j,l,r), "unexpected empty window");
            cout << ' ' << test.state.size();
        }
        require(!test.step(depth+1,0,1), "mark survived");
        cout << " empty\n";
    }
    require(cin.eof(), "incomplete window");
}

// Like the single-window audit, with the option of replaying earlier
// layers from the original interval under a proved prefix restriction.
void feedback(vector<int> marks, bool anchors, bool shape = false) {
    string w;
    int count;
    require(bool(cin >> w >> count) && count > 0 && count <= 1024 && w.size() <= 1024 &&
            w.find_first_not_of("01") == string::npos, "word and plan count");
    while (count--) {
        int p, rounds;
        require(bool(cin >> p >> rounds) && p >= 0 && p < int(w.size()) && w[p] == '0' &&
                rounds > 0 && rounds <= 1000, "feedback phase");
        require(!shape || rounds == 1, "shape takes one round");
        int distance = anchors ? marks.at(1) : 0;
        require(!anchors || (distance > 0 && distance % int(w.size()) == 0),
                "wrong anchor phase");
        Projection sets[2];
        while (rounds--) {
            int side = 0;
            if (anchors)
                require(bool(cin >> side) && (side == 0 || side == 1), "bad anchor");
            int offset = side ? -distance : distance;
            Projection &prefixes = sets[side];
            Projection *peer = anchors ? &sets[1-side] : nullptr;
            if (peer) {
                marks[1] = offset;
                peer->reset();
            }
            int a, b, depth, k;
            require(bool(cin >> a >> b >> depth >> k) && -30000 <= a && a <= 0 &&
                    b >= 1 && b <= 30000 && 0 <= depth && depth <= 500 && (rounds || shape ? 1 <= k && k <= depth : k == 0),
                    "feedback plan");
            Open test(w,p,a,b,marks);
            prefixes.reset();
            for (int i = 1; i <= depth; ++i) {
                int l, r;
                require(bool(cin >> l >> r) && test.step(i,l,r,&prefixes,peer,offset), "empty too early");
                cout << p << ' ' << i << ' ' << test.at(1)-test.at(0)
                     << ' ' << test.state.size() << '\n';
            }
            if (k) {
                prefixes.project(k);
            } else {
                require(!test.step(depth+1,0,1,&prefixes,peer,offset), "joint marks survived");
                cout << p << ' ' << depth+1 << " empty\n";
            }
        }
    }
    string trailing;
    require(!(cin >> trailing), "trailing plan");
}
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc == 2 && string(argv[1]) == "spacing") {
            string w = "0001";
            Verifier(w).spacing();
        } else if (argc == 7 && string(argv[1]) == "scores") {
            string w = argv[2];
            int k = stoi(argv[3]), depth = stoi(argv[4]);
            int l = stoi(argv[5]), r = stoi(argv[6]);
            require(!w.empty() && w.size() <= 53 && w.find_first_not_of("01") == string::npos &&
                    1 <= k && k <= 7 && k <= depth && depth <= 64 && 0 <= l && l < 65536 &&
                    0 <= r && r < 65536, "bad score parameters");
            ios::sync_with_stdio(false);
            cin.tie(nullptr);
            ScoreReader scores(k,depth,l,r);
            Verifier engine(w);
            engine.proof = &scores;
            List labels(w.size());
            U place = 1;
            for (int i = 0; i < depth; ++i) {
                require(engine.grow(!i,15000000,&labels,i<k ? place : 0)==1,
                        "incomplete score layer");
                if (i<k)
                    place *= 19;
            }
            scores.finish();
        } else if (argc == 6 && string(argv[1]) == "prefixes") {
            string w = argv[2], policy = argv[5];
            int k = stoi(argv[3]), depth = stoi(argv[4]);
            require(!w.empty() && w.size() <= 53 && w.find_first_not_of("01") == string::npos &&
                  1 <= k && k <= 7 && k <= depth && depth <= 64 &&
                  (policy == "all" || policy == "before"), "bad prefix arguments");
            Verifier(w).prefixes(k,depth,policy == "before");
        } else if (argc == 2 && string(argv[1]) == "shape") {
            feedback({0},false,true);
        } else if (argc == 2 && string(argv[1]) == "windows") {
            windows(true);
        } else if ((argc >= 2 && string(argv[1]) == "feedback") ||
                   (argc == 3 && string(argv[1]) == "anchors")) {
            vector<int> marks{0};
            for (int j = 2; j < argc; ++j) {
                string token = argv[j];
                size_t end = 0;
                marks.push_back(stoi(token,&end));
                require(end == token.size(), "bad mark offset");
            }
            feedback(marks,string(argv[1]) == "anchors");
        } else if (argc == 3 && string(argv[1]) == "pair") {
            int gap = stoi(argv[2]);
            require(gap != 0, "bad separation");
            windows(true,gap);
        } else if (argc == 2 && string(argv[1]) == "runs") {
            windows(false);
        } else if (argc == 2 && string(argv[1]) == "insert") {
            string s;
            int cut, block;
            while (cin >> s) {
                require(s.size() <= 1024 && s.find_first_not_of("01") == string::npos
                      && bool(cin >> cut >> block), "bad insertion");
                Verifier(s).copies(cut, block);
            }
        } else if (argc == 3 && string(argv[1]) == "list") {
            int limit = stoi(argv[2]);
            require(limit > 0 && limit <= 53, "bad length");
            Words().list(limit);
        } else {
            // Long scans need only the existence of a marked phase.
            bool wide = argc == 4 && string(argv[1]) == "long";
            require(wide || (argc == 4 && string(argv[1]) == "check"), "bad arguments");
            int limit = stoi(argv[2]), threads = stoi(argv[3]);
            require(limit >= 100 && limit <= 60000000 && threads > 0 && threads <= 64, "bad limits");
            vector<string> job;
            string s;
            while (cin >> s) {
                require(s.size() <= (wide ? 512u : 53u) && s.find_first_not_of("01") == string::npos, "bad word");
                job.push_back(s);
            }
            vector<string> results(job.size());
#pragma omp parallel for schedule(dynamic,1) num_threads(threads)
            for (size_t i = 0; i < job.size(); ++i)
                results[i] = Verifier(job[i]).check(limit,wide);
            for (size_t i = 0; i < job.size(); ++i)
                cout << job[i] << ' ' << results[i] << '\n';
        }
        if (!cout)
            return 1;
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
