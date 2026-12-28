// CUDA audit of decimal visit forests. Only the preorder file format is
// shared with the CPU search and verifier. No digit tables or pruning hints.
#include <cuda_runtime.h>
#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using U = unsigned;
using Count = unsigned long long;
using Byte = unsigned char;
constexpr U limit = 37;
constexpr U tag = 224;

void require(bool ok, const char *reason) {
    if (!ok)
        throw std::runtime_error(reason);
}
void gpu(cudaError_t status) {
    if (status != cudaSuccess)
        throw std::runtime_error(cudaGetErrorString(status));
}

U parse(std::string_view s, U max) {
    U n;
    auto [p, ec] = std::from_chars(s.begin(), s.end(), n);
    require(ec == std::errc{} && p == s.end() && n && n <= max, "argument out of range");
    return n;
}

template <class T> struct Device {
    T *p = nullptr;
    Device() = default;
    Device(const Device &) = delete;
    Device &operator=(const Device &) = delete;
    explicit Device(size_t n) {
        if (n)
            gpu(cudaMalloc(&p, n * sizeof(T)));
    }
    ~Device() {
        if (p)
            cudaFree(p);
    }
};

class File {
    FILE *f;
    Byte buf[1 << 17];
    U at = 0, end = 0;

  public:
    explicit File(const char *path) : f(std::fopen(path, "rb")) {
        require(f, "cannot open forest");
    }
    ~File() { std::fclose(f); }
    int next() {
        if (at == end) {
            end = std::fread(buf, 1, sizeof buf, f);
            at = 0;
            require(!std::ferror(f), "read failed");
            if (!end)
                return -1;
        }
        return buf[at++];
    }
};

// Sibling rows occupy consecutive slots. Labels below 224 are visit times.
// Higher labels encode a child's rank among the non-leaf children.
struct Row {
    U base;
    Byte minimum, label[19];
};
static_assert(sizeof(Row) == 24);

struct Host {
    static constexpr U chunk = 1 << 17;
    std::vector<std::unique_ptr<Row[]>> blocks;
    std::array<U, limit + 1> levels{};
    Count leaves = 0, tested = 0;
    U count = 0, depth = 0, even = 255, all = 255;

    void append(const Row &r) {
        require(count < 1000000000u, "row limit");
        if (count % chunk == 0)
            blocks.emplace_back(std::make_unique_for_overwrite<Row[]>(chunk));
        blocks.back()[count % chunk] = r;
        ++count;
    }

    Row read(File &f, U k, bool palindrome) {
        require(k < limit, "excessive depth");
        ++levels[k];
        Row kids[19], out;
        out.minimum = 255;
        out.label[0] = 0;
        U n = 0;
        for (U i = !k; i <= 18; ++i) {
            int v = f.next();
            bool possible = palindrome && !(i & 1);
            if (v == 255) {
                kids[n] = read(f, k + 1, possible);
                out.minimum = std::min(out.minimum, kids[n].minimum);
                out.label[i] = tag + n++;
            } else {
                require(v >= 0 && v < int(tag), "invalid leaf");
                out.minimum = std::min(out.minimum, Byte(v));
                out.label[i] = v;
                if (possible)
                    even = std::min(even, U(v));
                ++leaves;
                tested += v > 1;
                depth = std::max(depth, k + 1);
            }
        }
        out.base = count;
        for (U i = 0; i < n; i++)
            append(kids[i]);
        return out;
    }

    explicit Host(File &in) {
        require(in.next() == 255, "root is not a branch");
        Row root = read(in, 0, true);
        append(root);
        all = root.minimum;
        require(leaves == 18ull * count, "tree size");
    }

    void upload(Row *ptr) {
        for (U i = 0; i < count; i += chunk) {
            auto &b = blocks[i / chunk];
            gpu(cudaMemcpy(ptr + i, b.get(), sizeof(Row) * std::min(chunk, count - i),
                           cudaMemcpyHostToDevice));
            b.reset();
        }
    }
};

struct Tree {
    const Row *rows;
    U root;
    __device__ U next(U id, U q) const {
        if (id < tag)
            return id;
        const Row &r = rows[id - tag];
        U c = r.label[q];
        return c < tag ? c : r.base + c;
    }
    __device__ U value(U id) const { return id < tag ? id : rows[id - tag].minimum; }
};

// At most 36 already chosen sums before the new digit. Low lanes
// are outermost. The 37th digit can only occur at a leaf.
struct Path {
    Count a, b, c;
    U id;
    __device__ U get(U j) const {
        Count lane = j < 12 ? a : j < 24 ? b : c;
        return (lane >> (5 * (j % 12))) & 31;
    }
    __device__ void push(U j, U digit) {
        Count v = Count(digit) << (5 * (j % 12));
        if (j < 12)
            a |= v;
        else if (j < 24)
            b |= v;
        else
            c |= v;
    }
};

// Carry into the high end is chosen independently for each tested edge.
// The mask stores *every* carry from that pass, including the input.
// A second pass computes the low digits in the opposite direction.
__device__ bool edge(Tree tree, Tree fewer, const Path &p, U k, U last, U e, U price) {
    Count carries = e;
    for (int i = int(k); i >= 0; --i) {
        U q = i == int(k) ? last : p.get(i);
        carries = (carries << 1) | (q + (carries & 1) >= 10);
    }
    bool grew = carries & 1;
    U high = 1, low = 0, stay = tree.root, hit = fewer.root;
    bool match = true;
    for (U i = 0; i <= k; ++i) {
        U q = i == k ? last : p.get(i);
        U y = q + low;
        low = y >= 10;
        y -= 10 * low;
        U v = q + ((carries >> 1) & 1) - 10 * (carries & 1);
        U x = grew ? high : v;
        high = v;
        carries >>= 1;
        if (!i && !x)
            return false;
        match &= x == y;
        stay = tree.next(stay, x + y);
        hit = fewer.next(hit, x + y);
        if (hit < tag && (price <= 1 + hit || (!match && stay < tag)))
            break;
    }
    return price <= 1 + fewer.value(hit) || (!match && price <= 1 + tree.value(stay));
}

struct Totals {
    U next, failed;
    Count leaves, tested;
};

// Bounded launches allow other work on a display GPU. The exact number of
// children is independently known before launching each level.
__global__ void verify(Tree tree, Tree fewer, const Path *paths, Path *out, U k, U jobs, U cap,
                       Totals *status) {
    U i = blockIdx.x * blockDim.x + threadIdx.x;
    bool leaf = false, test = false;
    if (i < jobs) {
        U q = i % 19;
        if (k || q) {
            Path p = paths[i / 19];
            U label = tree.next(p.id, q);
            if (label >= tag) {
                U dest = atomicAdd(&status->next, 1u);
                if (dest >= cap)
                    atomicExch(&status->failed, 1u);
                else {
                    p.push(k, q);
                    p.id = label;
                    out[dest] = p;
                }
            } else {
                leaf = true;
                test = label > 1;
                if (test && (!edge(tree, fewer, p, k, q, 0, label) ||
                             !edge(tree, fewer, p, k, q, 1, label)))
                    atomicExch(&status->failed, 1u);
            }
        }
    }
    U a = __ballot_sync(0xffffffffu, leaf), b = __ballot_sync(0xffffffffu, test);
    if (!(threadIdx.x & 31)) {
        atomicAdd(&status->leaves, Count(__popc(a)));
        atomicAdd(&status->tested, Count(__popc(b)));
    }
}

void audit(const Host &tree, Tree now, Tree prev) {
    U cap[2] = {0, 0};
    for (U k = 0; k < tree.depth; ++k)
        cap[k % 2] = std::max(cap[k % 2], tree.levels[k]);
    Device<Path> first(cap[0]), second(cap[1]);
    Device<Totals> d(1);
    Path p{0, 0, 0, now.root};
    gpu(cudaMemcpy(first.p, &p, sizeof p, cudaMemcpyHostToDevice));
    Totals sums{};
    gpu(cudaMemset(d.p, 0, sizeof(Totals)));
    for (U k = 0; k < tree.depth; ++k) {
        gpu(cudaMemset(d.p, 0, sizeof(U)));
        constexpr U batch = 1 << 19;
        for (U start = 0; start < tree.levels[k]; start += batch) {
            U n = 19 * std::min(batch, tree.levels[k] - start);
            verify<<<(n + 127) / 128, 128>>>(now, prev, first.p + start, second.p, k, n,
                                             tree.levels[k + 1], d.p);
            gpu(cudaGetLastError());
        }
        gpu(cudaMemcpy(&sums, d.p, sizeof sums, cudaMemcpyDeviceToHost));
        require(!sums.failed && sums.next == tree.levels[k + 1], "invalid transition or frontier");
        std::swap(first.p, second.p);
    }
    require(sums.leaves == tree.leaves && sums.tested == tree.tested, "edge coverage");
}

using Clock = std::chrono::steady_clock;
double since(Clock::time_point start) {
    return std::chrono::duration<double>(Clock::now() - start).count();
}
} // namespace

int main(int argc, char **argv) try {
    require(argc == 4 || (argc == 5 && std::string_view(argv[4]) == "even"),
            "usage: cuda_window FILE VISITS MINIMUM [even]");
    U levels = parse(argv[2], 18), target = parse(argv[3], 223);
    File f(argv[1]);
    auto start = Clock::now();
    gpu(cudaSetDevice(0));
    Device<Row> previous;
    Tree fewer{nullptr, 0};
    double parseTime = 0, transfer = 0, compute = 0;
    for (U i = 1; i <= levels; ++i) {
        auto a = Clock::now();
        Host host(f);
        parseTime += since(a);
        a = Clock::now();
        Device<Row> now(host.count);
        host.upload(now.p);
        Tree current{now.p, tag + host.count - 1};
        transfer += since(a);
        a = Clock::now();
        audit(host, current, fewer);
        compute += since(a);
        std::cout << i << ' ' << host.all << ' ' << host.count << ' ' << host.leaves << ' '
                  << host.depth << ' ' << 2 * host.tested << std::endl;
        if (i == levels) {
            if (argc == 5)
                std::cout << "even " << host.even << std::endl;
            require((argc == 5 ? host.even : host.all) >= target, "insufficient minimum");
        }
        std::swap(previous.p, now.p);
        fewer = current;
    }
    require(f.next() == -1, "trailing data");
    std::cerr << "read " << parseTime << " copy " << transfer << " check " << compute << " total "
              << since(start) << " seconds\n";
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
