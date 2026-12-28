// Twelve-step decimal returns with fixed depth or a cap on the unchecked
// middle. A device thread holds 48 BCD digits. The host checks surviving
// profiles digit by digit and finishes the remaining rounds.
#include <cuda_runtime.h>
#include <array>
#include <algorithm>
#include <map>
#include <chrono>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <cstdint>
using namespace std;
namespace {
using Digit = unsigned char;
using Small = unsigned;
using Wide = unsigned long long;
constexpr int total_rounds = 12, width_limit = 30;
static_assert(width_limit + 3 * 5 < 48); // at least five rounds plus a spare nibble
constexpr Small capacity = 1 << 20;
struct Path {
    int name, group;
    int first, stop;
    Digit cut[12];
};
struct Hit {
    Small prefix, index, rounds;
};
struct Stats {
    Small size;
    Small frequency[8];
};
using Clock = chrono::steady_clock;
void require(bool a, const char *m) {
    if (!a)
        throw runtime_error(m);
}
void gpu(cudaError_t err) {
    if (err != cudaSuccess)
        throw runtime_error(cudaGetErrorString(err));
}
template <class T> struct Device {
    T *p;
    explicit Device(size_t n) { gpu(cudaMalloc(&p, n * sizeof(T))); }
    ~Device() { cudaFree(p); }
    void write(const T *src, size_t n) {
        gpu(cudaMemcpy(p, src, n * sizeof(T), cudaMemcpyHostToDevice));
    }
};
__host__ __device__ int offset(int v) { return v < 4 ? -(v / 2) : v / 2 - 3; }
__host__ __device__ Wide power(int n, Wide b = 10) {
    Wide v = 1;
    for (int i = 0; i < n; i++)
        v *= b;
    return v;
}
// Little-endian BCD with a spare nibble above the live digits.
struct Packed {
    Small d[6];
    __host__ __device__ void put(int i, Small a) { d[i / 8] |= a << (4 * (i % 8)); }
    __device__ __forceinline__ static Small reverse(Small x) {
        Small r = __byte_perm(x, 0, 0x0123);
        return ((r & 0x0f0f0f0fu) << 4) | ((r >> 4) & 0x0f0f0f0fu);
    }
    template <int top> __device__ __forceinline__ void add(Small carry, int shift) {
        Small r[6], x[6], y[6], z[6], parity[7]{};
#pragma unroll
        for (int j = 0; j <= top; j++)
            r[j] = reverse(d[j]);
#pragma unroll
        for (int j = 0; j < 6; j++) {
            x[j] = d[j] + 0x66666666u;
            y[j] = j > top
                       ? 0u
                       : __funnelshift_rc(r[top - j], j < top ? r[top - j - 1] : 0u, 32 - shift);
        }
        // Bias each decimal digit by six before one multiword addition.
        // Parity at the next digit tells which biased nibbles failed to
        // carry. Subtract six from those nibbles only.
        asm("{\n\t"
            ".reg .u32 t,a,b,c,d,e,f;\n\t"
            "add.cc.u32 t, %18, 0xffffffff;\n\t"
            "addc.cc.u32 a, %6,  %12;\n\t"
            "addc.cc.u32 b, %7,  %13;\n\t"
            "addc.cc.u32 c, %8,  %14;\n\t"
            "addc.cc.u32 d, %9,  %15;\n\t"
            "addc.cc.u32 e, %10, %16;\n\t"
            "addc.u32 f, %11, %17;\n\t"
            "mov.u32 %0,a;mov.u32 %1,b;mov.u32 %2,c;\n\t"
            "mov.u32 %3,d;mov.u32 %4,e;mov.u32 %5,f;\n\t}"
            : "=r"(z[0]), "=r"(z[1]), "=r"(z[2]), "=r"(z[3]), "=r"(z[4]), "=r"(z[5])
            : "r"(x[0]), "r"(x[1]), "r"(x[2]), "r"(x[3]), "r"(x[4]), "r"(x[5]), "r"(y[0]),
              "r"(y[1]), "r"(y[2]), "r"(y[3]), "r"(y[4]), "r"(y[5]), "r"(carry));
#pragma unroll
        for (int j = 0; j <= top; j++)
            parity[j] = d[j] ^ y[j] ^ z[j];
#pragma unroll
        for (int j = 0; j <= top; j++) {
            Small no = (~__funnelshift_r(parity[j], parity[j + 1], 4)) & 0x11111111u;
            d[j] = z[j] - 6u * no;
        }
    }
    // A switch is needed only when the growing word crosses an
    // eight-digit boundary. A cut encodes both possible high carries.
    // Nine extra sums suffice while r <= 6. The minimum input
    // middle is 15 digits in this mode, hence 18 after one round.
    __device__ __forceinline__ Small at(int i) const {
        Small v = 0;
#pragma unroll
        for (int j = 0; j < 6; j++)
            if (i / 8 == j)
                v = d[j];
        return (v >> (4 * (i % 8))) & 15;
    }
    __device__ __forceinline__ Wide pairs(int w) const {
        Wide out = 0;
#pragma unroll
        for (int i = 0; i < 9; i++)
            out |= Wide(at(i) + at(w - 1 - i)) << (5 * i);
        return out;
    }
    template <int top, bool moving, int turns>
    __device__ __forceinline__ bool part(const Small *table, int &slot, int &w, int &j, int &round,
                                         Wide &last, int cap) {
        do {
            int shift = 4 * (w & 7);
            Small u = table[12 * slot + j];
            add<top>(u & 1u, shift);
            // Above w digits the sum can have only carry 0 or 1.
            Small h = d[top] >> shift;
            Small mask = (u >> (2 + 8 * h));
            Small next = mask & 15u;
            if (next == 15)
                return false;
            d[top] += (next - h) << shift;
            slot = (mask >> 4) & 15u;
            w += (u >> 1) & 1u;
            if (++j == 12) {
                j = 0;
                if constexpr (moving) {
                    Wide word = pairs(w);
                    int need = (w - 3 - cap + 1) / 2;
                    if (((last ^ word) & ((1ull << (5 * need)) - 1)) != 0)
                        return false;
                    last = word;
                }
                if (++round == turns)
                    return false;
            }
        } while (w / 8 == top);
        return true;
    }
    template <bool moving, int turns>
    __device__ __forceinline__ int rounds(const Small *table, int slot, int w, int cap) {
        Wide last = 0;
        int j = 0, r = 0;
        if (w < 8 && !part<0, moving, turns>(table, slot, w, j, r, last, cap))
            return r;
        if (w < 16 && !part<1, moving, turns>(table, slot, w, j, r, last, cap))
            return r;
        if (w < 24 && !part<2, moving, turns>(table, slot, w, j, r, last, cap))
            return r;
        if (w < 32 && !part<3, moving, turns>(table, slot, w, j, r, last, cap))
            return r;
        if (w < 40 && !part<4, moving, turns>(table, slot, w, j, r, last, cap))
            return r;
        if (w < 48)
            part<5, moving, turns>(table, slot, w, j, r, last, cap);
        return r;
    }
};
struct Head {
    Packed value;
    Wide index;
    Small row;
};

__global__ void tails(Head *out, Small n, Small start, int m, int k) {
    Small slot = blockIdx.x * blockDim.x + threadIdx.x;
    if (slot >= n)
        return;
    Small code = slot + start;
    Packed x{};
    for (int j = k; j < m / 2; j++) {
        int q = code % 19;
        code /= 19;
        x.put(j, min(9, q));
        x.put(m - 1 - j, max(0, q - 9));
    }
    if (m & 1)
        x.put(m / 2, code);
    out[slot] = {x, start + slot, 0};
}
template <bool moving, int turns>
__global__ void check_all(const Head *tails, Small n, int width, const Head *starts, Small idx,
                          const Small *data, Hit *hits, Stats *stats, int save, int cap) {
    Small a = blockIdx.x * blockDim.x + threadIdx.x;
    if (a >= n)
        return;
    auto z = tails[a];
    Small i = idx + blockIdx.y;
    const auto &p = starts[i];
    Packed v;
#pragma unroll
    for (int k = 0; k < 6; k++)
        v.d[k] = p.value.d[k] | z.value.d[k];
    int r = v.rounds<moving, turns>(data + 24 * (p.row >> 4), p.row & 15, width, cap);
    if (r >= 2) {
        Small mask = __match_any_sync(__activemask(), r);
        if ((threadIdx.x & 31) == __ffs(mask) - 1)
            atomicAdd(&stats->frequency[r], Small(__popc(mask)));
    }
    if (r >= save) {
        Small slot = atomicAdd(&stats->size, 1u);
        if (slot < capacity)
            hits[slot] = {i, Small(z.index), Small(r)};
    }
}

// Even slots fix the first path, odd slots allow all continuations with
// the same exterior sums. The prefix through step j selects a unique slot.
vector<Small> dispatch(const vector<Path> &paths) {
    vector<Small> table(24 * paths.size());
    for (int i = 0; i < int(paths.size()); i++) {
        const auto &p = paths[i];
        require(p.stop - p.first <= 8, "large group");
        for (int flex = 0; flex <= 1; ++flex)
            for (int j = 0; j < 12; j++) {
                int a = p.cut[j];
                Small u = (a & 1) | 2 * (a >= 4);
                for (int h = 0; h < 2; ++h) {
                    int found = 15, letter = -1;
                    for (int k = flex ? p.first : i; k < (flex ? p.stop : i + 1); k++) {
                        const auto &digits = paths[k].cut;
                        if (!equal(p.cut, p.cut + j, digits))
                            continue;
                        int other = digits[j];
                        require((other & 1) == (a & 1) && (other >= 4) == (a >= 4),
                                "incompatible group");
                        int d = h + offset(other);
                        if (d < 0 || d >= (a >= 4 ? 10 : 1))
                            continue;
                        if (letter >= 0) {
                            require(letter == other, "ambiguous prefix");
                            continue;
                        }
                        letter = other;
                        int slot = j == 11 ? 1 : 2 * (k - p.first) + flex;
                        found = slot * 16 + d;
                    }
                    u |= Small(found) << (2 + 8 * h);
                }
                table[24 * i + 12 * flex + j] = u;
            }
    }
    return table;
}

vector<Path> read_paths() {
    vector<Path> rows;
    Path p{};
    while (cin >> p.name) {
        require(bool(cin >> p.group), "group");
        int gain = 0;
        for (auto &u : p.cut) {
            int v;
            require(bool(cin >> v) && v >= 0 && v < 26, "cut");
            u = v;
            gain += v >= 4;
        }
        require(gain == 3 && (rows.empty() || p.group >= rows.back().group), "input order");
        rows.push_back(p);
    }
    require(cin.eof() && !rows.empty() && rows.size() <= 65535, "input");
    for (int i = 0; i < int(rows.size());) {
        int j = i;
        while (j < int(rows.size()) && rows[i].group == rows[j].group)
            j++;
        for (int u = i; u < j; u++)
            rows[u].first = i, rows[u].stop = j;
        // At a branch the incoming low carry agrees and the two tests
        // on X+reverse(X) are disjoint.
        for (int u = i; u < j; u++)
            for (int v = i; v < u; v++) {
                int k = 0;
                while (k < 12 && rows[u].cut[k] == rows[v].cut[k])
                    k++;
                require(k < 12, "duplicate cut");
                int x = rows[u].cut[k], y = rows[v].cut[k];
                require((x & 1) == (y & 1) && ((x < 4) == (y < 4)) &&
                            abs(offset(x) - offset(y)) == (x < 4 ? 1 : 10),
                        "overlapping alternatives");
            }
        i = j;
    }
    return rows;
}

using Word = array<int, width_limit + 3 * total_rounds>;
// Recheck every long-lived profile one digit at a time on the CPU.
bool step(Word &x, int m, const Path &p) {
    Word y;
    for (int j = 0; j < 12; j++) {
        int c = p.cut[j] & 1;
        for (int i = 0; i < m; i++) {
            int w = x[i] + x[m - 1 - i] + c;
            c = w / 10;
            y[i] = w % 10;
        }
        c += offset(p.cut[j]);
        if (c < 0 || c > (p.cut[j] >= 4 ? 9 : 0))
            return false;
        if (p.cut[j] >= 4)
            y[m++] = c;
        for (int i = 0; i < m; i++)
            x[i] = y[i];
    }
    return true;
}
struct Solver {
    vector<Path> paths;
    Device<Small> labels;
    Device<Stats> stats{1};
    Device<Hit> queue{capacity};
    Device<Head> tail{capacity};
    map<int, int> index;
    vector<pair<int, Wide>> masks;
    const int k;
    int cap = 0;
    Solver(int depth, string file) : paths(read_paths()), labels(24 * paths.size()), k(depth) {
        auto transitions = dispatch(paths);
        labels.write(transitions.data(), transitions.size());
        for (int i = 0; i < int(paths.size()); i++)
            require(index.emplace(paths[i].name, i).second, "duplicate row");
        if (k == 0) {
            for (int i = 0; i < int(paths.size()); ++i)
                masks.emplace_back(i, 0);
            return;
        }
        ifstream in(file);
        require(in.good(), "prefix file");
        int name, count;
        while (in >> name) {
            require(bool(in >> count) && count > 0, "size");
            for (int i = 0; i < count; i++) {
                Wide x;
                require(bool(in >> x) && x < power(k, 19), "prefix");
                masks.emplace_back(index.at(name), x);
            }
        }
        require(in.eof() && !masks.empty(), "incomplete prefix");
        sort(masks.begin(), masks.end());
        require(adjacent_find(masks.begin(), masks.end()) == masks.end(), "duplicate prefix");
    }
    int test(int n, int row, Wide code) {
        Word x{};
        for (int i = 0; i < n / 2; i++) {
            int q = code % 19;
            code /= 19;
            x[i] = min(q, 9);
            x[n - 1 - i] = max(0, q - 9);
        }
        if (n & 1)
            x[n / 2] = code;
        const Path &p = paths[row];
        require(step(x, n, p), "first replay");
        int r = 1;
        for (; r < total_rounds; r++) {
            int j = p.first;
            for (; j < p.stop; j++) {
                Word y = x;
                if (step(y, n + 3 * r, paths[j])) {
                    if (cap) {
                        int w = n + 3 * r;
                        for (int h = 0; 2 * h < w - cap; h++)
                            if (x[h] + x[w - 1 - h] != y[h] + y[w + 2 - h])
                                return r;
                    }
                    x = y;
                    break;
                }
            }
            if (j == p.stop)
                break;
        }

        return r;
    }
    void search(int m, int threshold) {
        // Spare nibble for a carry, even when the final width is reached.
        if (m <= 26 && threshold > 6)
            runPacked<7>(m, threshold);
        else if (m <= 29 && threshold > 5)
            runPacked<6>(m, threshold);
        else
            runPacked<5>(m, threshold);
    }
    template <int turns> void runPacked(int m, int threshold) {
        require(m + 3 * turns < 48, "packed width");
        require(!cap || (15 <= m && m <= cap && cap <= m + 1), "cap or parity");
        auto start = Clock::now();
        require((!k || 2 * k + 2 <= m) && m <= width_limit, "width");
        int save = min(turns, threshold);
        vector<Head> prefixes;
        prefixes.reserve(masks.size());
        for (auto [i, mask] : masks) {
            Packed x{};
            Wide j = mask, encoded = 0;
            for (int n = k; n-- > 0;) {
                int q = j % 19;
                j /= 19;
                x.put(m - 1 - n, max(0, q - 9));
                x.put(n, min(9, q));
                encoded = encoded * 19 + q;
            }
            int base = paths[i].first;
            prefixes.push_back({x, encoded, Small(base * 16 + 2 * (i - base))});
        }
        require(prefixes.size() < (1ull << 32) - 65536, "prefix count");
        constexpr size_t chunk = 1ull << 23;
        Device<Head> starts(min(chunk, prefixes.size()));
        Wide size = power(m / 2 - k, 19) * (m % 2 ? 10 : 1);
        require(size < (1ull << 32) - capacity, "tail count");
        require(prefixes.size() <= UINT64_MAX / size, "search too large");
        vector<Hit> hits;
        Wide checked = 0, count[total_rounds + 1]{};
        auto elapsed = [&]() { return chrono::duration<double>(Clock::now() - start).count(); };
        for (size_t first = 0; first < prefixes.size(); first += chunk) {
            Small limit = min(chunk, prefixes.size() - first);
            starts.write(prefixes.data() + first, limit);
            for (Small off = 0; off < size; off += capacity) {
                Small n = min<Wide>(capacity, size - off);
                tails<<<(n + 127) / 128, 128>>>(tail.p, n, off, m, k);
                gpu(cudaGetLastError());
                // A full batch usually returns few hits. If it exceeds the
                // queue, retry that same range in smaller batches. Neither
                // counters nor output are committed before this succeeds.
                Small batch = min(65535u, (1u << 25) / n);
                for (Small i = 0; i < limit;) {
                    Small number = min(batch, limit - i);
                    gpu(cudaMemset(stats.p, 0, sizeof(Stats)));
                    dim3 grid((n + 127) / 128, number);
                    if (cap)
                        check_all<true, turns><<<grid, 128>>>(tail.p, n, m, starts.p, i, labels.p,
                                                              queue.p, stats.p, save, cap);
                    else
                        check_all<false, turns><<<grid, 128>>>(tail.p, n, m, starts.p, i, labels.p,
                                                               queue.p, stats.p, save, 0);
                    gpu(cudaGetLastError());
                    Stats z;
                    gpu(cudaMemcpy(&z, stats.p, sizeof(Stats), cudaMemcpyDeviceToHost));
                    Small expected = 0;
                    for (int j = save; j <= turns; j++)
                        expected += z.frequency[j];
                    require(z.size == expected, "hit count");
                    if (z.size > capacity) {
                        require(number > 1, "queue too small for one prefix");
                        batch = number / 2;
                        continue;
                    }
                    Wide total = 0;
                    for (int j = turns; j >= 2; j--) {
                        total += z.frequency[j];
                        count[j] += total;
                    }
                    if (z.size) {
                        hits.resize(z.size);
                        gpu(cudaMemcpy(hits.data(), queue.p, z.size * sizeof(Hit),
                                       cudaMemcpyDeviceToHost));
                        for (auto hit : hits) {
                            auto &v = prefixes.at(first + hit.prefix);
                            Wide code = v.index + power(k, 19) * hit.index;
                            int row = int(v.row >> 4) + (v.row & 15) / 2;
                            int r = test(m, row, code);
                            require(hit.rounds == Small(min(turns, r)) && r >= save,
                                    "continuation replay");
                            for (int s = turns + 1; s <= r; s++)
                                ++count[s];
                            if (r >= threshold)
                                cout << "F " << m << " " << paths[row].name << " " << code << " "
                                     << r << "\n";
                        }
                    }
                    i += number;
                    checked += Wide(n) * number;
                    if ((checked % (1ull << 32)) < Wide(n) * number)
                        cerr << m << " " << checked << " " << count[turns] << " " << elapsed()
                             << endl;
                }
            }
        }
        require(checked == size * prefixes.size(), "missed trial");
        cout << "D " << m << " " << checked;
        for (int j = 2; j <= total_rounds; j++)
            cout << " " << count[j];
        cout << endl;
        cerr << "time " << m << " " << elapsed() << endl;
    }
};
} // namespace
int main(int argc, char **argv) try {
    require(argc == 6 || argc == 8, "cuda_fixed MIN MAX FROM_ROUND DEPTH FILE [--cap M]");
    int lo = stoi(argv[1]), hi = stoi(argv[2]), k = stoi(argv[3]), d = stoi(argv[4]);
    require(d >= 0 && d <= 14 && k >= 2 && k <= total_rounds && 0 <= lo && lo <= hi &&
                hi <= width_limit,
            "args");
    gpu(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
    Solver s(d, argv[5]);
    if (argc == 8) {
        require(string(argv[6]) == "--cap" && stoi(argv[7]) > 0, "gap cap");
        s.cap = stoi(argv[7]);
    }
    for (int i = lo; i <= hi; i++)
        s.search(i, k);
    cout.flush();
    require(bool(cout), "write");
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
