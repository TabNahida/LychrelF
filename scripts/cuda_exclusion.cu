// Palindrome tests on a strip of decimal additions.
// Replay the same interval plan as decimal_exclusion. A resource limit never
// constitutes an exclusion. End time indices refer to states, not arcs.
#include <algorithm>
#include <bit>
#include <cub/cub.cuh>
#include <cuda_runtime.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using namespace std;
using U = unsigned;
using B = unsigned long long;
constexpr U block = 256;
constexpr U full = (1u << 19) - 1;
constexpr int gates = 26;
constexpr char word[] = "10101001010100101000100010101001001110000111000110000";
constexpr int modes = 4 * gates;
constexpr unsigned table_size = modes * 2048;
static_assert(sizeof(word) == 54);
void demand(bool ok, const char *s) {
  if (!ok)
    throw runtime_error(s);
}
void gpu(cudaError_t s) {
  if (s != cudaSuccess)
    throw runtime_error(cudaGetErrorString(s));
}
template <class T> struct Buffer {
  T *out = nullptr;
  explicit Buffer(size_t n) { gpu(cudaMalloc(&out, n * sizeof(T))); }
  ~Buffer() {
    if (out)
      cudaFree(out);
  }
  Buffer(const Buffer &) = delete;
  Buffer &operator=(const Buffer &) = delete;
  void put(const vector<T> &v) {
    gpu(cudaMemcpy(out, v.data(), v.size() * sizeof(T),
                   cudaMemcpyHostToDevice));
  }
  void get(vector<T> &v) {
    gpu(cudaMemcpy(v.data(), out, v.size() * sizeof(T),
                   cudaMemcpyDeviceToHost));
  }
};
using Edge = uint2;
__host__ __device__ Edge edge(U x, U y, U g) {
  return make_uint2((x << 3) | (g & 7), (y << 2) | (g >> 3));
}
__device__ U gate(Edge e) { return (e.x & 7) | ((e.y & 3) << 3); }
__device__ U src(Edge e) { return e.x >> 3; }
__device__ U dst(Edge e) { return e.y >> 2; }

struct Rules {
  U out[modes][19]{};
  U in[modes][19]{};
  U paths[modes][19]{};
  Rules() {
    for (int k = 0; k < modes; k++) {
      int flags = k / gates, z = k % gates;
      int d = z < 4 ? 1 : 10;
      int a = z < 4 ? -(z / 2) : (z - 4) / 2 - 1;
      int c = z & 1;
      for (int q = 0; q <= 18; q++)
        for (int h = 0; h < 10; h++) {
          int b = q + 10 * a - d * h;
          if (b < -1 || b >= d)
            continue;
          int l = (q + c) % 10, t = (q + c) / 10;
          if ((flags & 1) && l != h)
            continue;
          if ((flags & 2) && (!q || !h))
            continue;
          int g = (d == 1 ? -2 * b : 4 + 2 * (b + 1)) + t;
          U code = 1 + (h + l) + 32 * g;
          demand(!(out[k][q] >> (h + l) & 1u), "duplicate transition");
          demand(code < 65536 && !(paths[k][q] >> 16), "path encoding");
          paths[k][q] = paths[k][q] * 65536 + code;
          out[k][q] |= 1u << (h + l);
          in[k][h + l] |= 1u << q;
        }
    }
  }
  vector<U> tables(bool reverse) {
    vector<U> r(table_size);
    for (U i = 0; i < modes; ++i)
      for (U s = 0; s < 2048; ++s) {
        U m = s < 1024 ? s : (s - 1024) << 10;
        for (int j = 0; j < 19; j++)
          if ((m >> j) & 1u)
            r[i * 2048 + s] |= reverse ? in[i][j] : out[i][j];
      }
    return r;
  }
};

template <bool backward>
__global__ void propagate(const Edge *a, U n, U *m, const U *table, U offset) {
  U i = blockDim.x * blockIdx.x + threadIdx.x;
  if (i >= n)
    return;
  Edge e = a[i];
  U x = m[backward ? dst(e) : src(e)] & full;
  if (!x)
    return;
  const U *z = table + 2048 * (gate(e) + offset);
  U y = z[x & 1023] | z[1024 + (x >> 10)];
  if (y)
    atomicOr(&m[backward ? src(e) : dst(e)], y);
}
__global__ void combine(U n, U *l, const U *r, U *p) {
  U i = blockDim.x * blockIdx.x + threadIdx.x;
  if (i < n) {
    U z = l[i] & r[i] & full;
    l[i] = z;
    p[i] = __popc(z);
  }
  if (i == n)
    p[i] = 0;
}
__global__ void gather(const U *p, U n, U *offsets) {
  U i = blockDim.x * blockIdx.x + threadIdx.x;
  if (i < n)
    offsets[i] = p[offsets[i]];
}
struct Options {
  const Edge *arcs;
  const U *mask, *tab, *code;
  U lo, hi, head;
  __device__ U table(U i, Edge e) const {
    return (gate(e) + head + gates * U(lo <= i && i < hi)) * 19;
  }
  __device__ U count(U i) const {
    Edge e = arcs[i];
    U m = mask[src(e)], b = mask[dst(e)], c = 0;
    if (b) {
      auto z = tab + table(i, e);
      while (m) {
        U q = __ffs(m) - 1;
        m &= m - 1;
        c += __popc(z[q] & b);
      }
    }
    return c;
  }
  __device__ void emit(U i, U start, Edge *out, const U *p, U base) const {
    Edge e = arcs[i];
    U x = src(e), y = dst(e), a = mask[x], b = mask[y];
    auto z = code + table(i, e);
    U u = p[x] - base, v = p[y] - base;
    while (a) {
      U q = __ffs(a) - 1;
      a &= a - 1;
      U t = z[q];
      while (t) {
        U r = (t & 65535u) - 1;
        t >>= 16;
        U w = 1u << (r & 31);
        if (b & w)
          out[start++] = edge(u, v + __popc(b & (w - 1)), r >> 5);
      }
      ++u;
    }
  }
};
__global__ void tally(Options f, U left, U right, B *amount) {
  using Op = cub::BlockReduce<U, block>;
  __shared__ typename Op::TempStorage s;
  U i = blockIdx.x * block + threadIdx.x + left;
  U n = i < right ? f.count(i) : 0;
  U c = Op(s).Sum(n);
  if (!threadIdx.x)
    amount[blockIdx.x] = c;
}
__global__ void boundaries(Options f, U left, U n, const B *amount, U *at,
                           B *res) {
  U j = blockDim.x * blockIdx.x + threadIdx.x;
  if (j >= n)
    return;
  U i = at[j], k = (i - left) / block;
  B r = amount[k];
  for (U a = left + k * block; a < i; ++a)
    r += f.count(a);
  res[j] = r;
}
__global__ void generate(Options f, U left, U right, const B *amount, Edge *out,
                         const U *p, U base) {
  using Op = cub::BlockScan<U, block>;
  __shared__ typename Op::TempStorage s;
  U i = blockIdx.x * block + threadIdx.x + left;
  U m = i < right ? f.count(i) : 0, off = 0;
  Op(s).ExclusiveSum(m, off);
  if (m)
    f.emit(i, U(amount[blockIdx.x]) + off, out, p, base);
}
U groups(U n) { return (n + block - 1) / block; }
__global__ void restrictAt(U *m, const U *a, U n) {
  U j = blockDim.x * blockIdx.x + threadIdx.x;
  if (j < n)
    m[j] &= a[j];
}
constexpr U nPivot = 160000;
struct Constraint {
  vector<string> words;
  int depth = 0;
  vector<string> live = {""};
  vector<U> allow(int j) {
    vector<U> a(live.size());
    size_t i = 0;
    for (const string &w : words) {
      while (i < live.size() && w.compare(0, j - 1, live[i]) > 0)
        i++;
      if (i == live.size())
        break;
      if (!w.compare(0, j - 1, live[i]))
        a[i] |= 1u << (w[j - 1] - 48);
    }
    return a;
  }
  void grow(const vector<U> &f) {
    demand(f.size() == live.size(), "wrong number of center vertices");
    vector<string> fresh;
    for (size_t k = 0; k < f.size(); k++) {
      U m = f[k];
      while (m) {
        U q = countr_zero(m);
        m &= m - 1;
        demand(q < 10, "non-flat phase");
        fresh.push_back(live[k] + char(48 + q));
      }
    }
    live = move(fresh);
  }
  void project(int k) {
    demand(!live.empty() && k > 0 && size_t(k) <= live.front().size(),
           "bad projection");
    for (auto &w : live)
      w.resize(k);
    demand(is_sorted(live.begin(), live.end()), "prefix order");
    live.erase(unique(live.begin(), live.end()), live.end());
    words = move(live);
    depth = k;
    cout << "keep " << k << " " << words.size() << " " << words.front() << " "
         << words.back() << endl;
  }
};
struct Graph {
  int begin = 0;
  vector<U> v, e;
  int length() const { return int(e.size()) - 1; }
  U nodes() const { return v.back(); }
  U arcs() const { return e.back(); }
};
struct Engine {
  U cap, space;
  Buffer<U> tab, back, out, code;
  Buffer<Edge> a, b;
  Buffer<U> front, tail, idx, cuts;
  Buffer<U> support{nPivot};
  Constraint con;
  bool feedback = false;
  Buffer<B> totals, stats;
  size_t work_size = 0;
  void *work = nullptr;
  explicit Engine(U n)
      : cap(n), space(2 * n), tab(table_size), back(table_size),
        out(modes * 19), code(modes * 19), a(space), b(space), front(n + 1),
        tail(n + 1), idx(n + 1), cuts(65536), totals(groups(space) + 1),
        stats(65536) {
    Rules d;
    tab.put(d.tables(false));
    back.put(d.tables(true));
    gpu(cudaMemcpy(out.out, d.out, sizeof(d.out), cudaMemcpyHostToDevice));
    gpu(cudaMemcpy(code.out, d.paths, sizeof(d.paths), cudaMemcpyHostToDevice));
    size_t w1 = 0, w2 = 0;
    gpu(cub::DeviceScan::ExclusiveSum(nullptr, w1, idx.out, idx.out,
                                      int(n + 1)));
    gpu(cub::DeviceScan::ExclusiveSum(nullptr, w2, totals.out, totals.out,
                                      int(groups(space) + 1)));
    work_size = max(w1, w2);
    gpu(cudaMalloc(&work, work_size));
  }
  ~Engine() {
    if (work)
      cudaFree(work);
  }
  bool lift(Graph &g, int j, int lo, int hi, bool finalTest = false) {
    int n = g.length();
    U N = g.nodes(), head = j == 1 ? 2 * gates : 0;
    U mid = -g.begin;
    demand(mid < U(n), "no marked row");
    gpu(cudaMemset(front.out, 0, N * sizeof(U)));
    gpu(cudaMemset(tail.out, 0, N * sizeof(U)));
    gpu(cudaMemset(front.out, 255, g.v[1] * sizeof(U)));
    gpu(cudaMemset(tail.out + g.v[n], 255, (N - g.v[n]) * sizeof(U)));
    bool use = j <= con.depth;
    if (use) {
      demand(con.live.size() == g.v[mid + 1] - g.v[mid], "wrong histories");
      support.put(con.allow(j));
    }
    for (int t = 0; t < n; t++) {
      if (use && t == int(mid))
        restrictAt<<<groups(con.live.size()), block>>>(
            front.out + g.v[t], support.out, con.live.size());
      U i = g.e[t], c = g.e[t + 1] - i;
      demand(c > 0, "missing all edges");
      propagate<false><<<groups(c), block>>>(a.out + i, c, front.out, tab.out,
                                             head + gates * (t == int(mid)));
    }
    for (int t = n - 1; t >= 0; t--) {
      U i = g.e[t], c = g.e[t + 1] - i;
      propagate<true><<<groups(c), block>>>(a.out + i, c, tail.out, back.out,
                                            head + gates * (t == int(mid)));
      if (use && t == int(mid))
        restrictAt<<<groups(con.live.size()), block>>>(
            tail.out + g.v[t], support.out, con.live.size());
    }
    combine<<<groups(N + 1), block>>>(N, front.out, tail.out, idx.out);
    gpu(cudaGetLastError());
    gpu(cub::DeviceScan::ExclusiveSum(work, work_size, idx.out, idx.out,
                                      int(N + 1)));
    vector<U> sizes = g.v;
    cuts.put(g.v);
    gather<<<groups(n + 2), block>>>(idx.out, n + 2, cuts.out);
    gpu(cudaGetLastError());
    cuts.get(sizes);
    vector<U> prefix = sizes;
    // A row with more than 2^32/19 input vertices might overflow
    // the count in the next lift. Forbid retaining that row. Differences
    // of prefixes on the kept interval still fit and are exact.
    for (int i = 0; i <= n; i++) {
      sizes[i] =
          g.v[i + 1] - g.v[i] > ~U(0) / 19 ? ~U(0) : prefix[i + 1] - prefix[i];
      if (!sizes[i])
        return false;
    }
    if (finalTest)
      return true;
    if (feedback) {
      demand(sizes[mid] <= nPivot, "history capacity");
      vector<U> possible(con.live.size());
      gpu(cudaMemcpy(possible.data(), front.out + g.v[mid],
                     possible.size() * sizeof(U), cudaMemcpyDeviceToHost));
      con.grow(possible);
      demand(con.live.size() == sizes[mid], "center rows");
    }
    B used = 0;
    for (int t = lo; t <= hi; t++)
      used += sizes[t];
    demand(used <= cap, "vertex capacity");
    Graph h;
    h.begin = g.begin + lo;
    h.v.push_back(0);
    U base = prefix[lo];
    for (int t = lo; t <= hi; t++)
      h.v.push_back(h.v.back() + sizes[t]);
    demand(h.nodes() == used, "vertex numbering");
    Options f{a.out,    front.out,    out.out, code.out,
              g.e[mid], g.e[mid + 1], head};
    U l0 = g.e[lo], r0 = g.e[hi], nt = groups(r0 - l0);
    gpu(cudaMemset(totals.out + nt, 0, sizeof(B)));
    tally<<<nt, block>>>(f, l0, r0, totals.out);
    gpu(cudaGetLastError());
    gpu(cub::DeviceScan::ExclusiveSum(work, work_size, totals.out, totals.out,
                                      int(nt + 1)));
    cuts.put(vector<U>(g.e.begin() + lo, g.e.begin() + hi + 1));
    vector<B> counts(hi - lo + 1);
    boundaries<<<groups(counts.size()), block>>>(
        f, l0, counts.size(), totals.out, cuts.out, stats.out);
    gpu(cudaGetLastError());
    stats.get(counts);
    if (counts.back() > space)
      throw length_error("arcs");
    for (B x : counts)
      h.e.push_back(U(x));
    demand(!h.e[0] && h.arcs() > 0, "inconsistent support");
    generate<<<nt, block>>>(f, l0, r0, totals.out, b.out, idx.out, base);
    gpu(cudaGetLastError());
    swap(a.out, b.out);
    g = move(h);
    return true;
  }
  void replay(int p, int rounds) {
    demand(0 <= p && p < 53 && 1 <= rounds && rounds <= 1000, "arguments");
    con = Constraint();
    feedback = rounds > 1;
    demand(!feedback || word[p] == '0', "feedback on a growing step");
    for (int round = 0; round < rounds; round++) {
      int first, last, depth, k;
      demand(bool(cin >> first >> last >> depth >> k), "incomplete round");
      demand(-30000 <= first && first <= 0 && 1 <= last && last <= 30000 &&
                 last - first + 1 <= int(cap),
             "interval");
      demand(0 <= depth && depth <= 500, "depth");
      bool done = round + 1 == rounds;
      demand(done ? k == 0 : (k > 0 && k <= depth && k >= con.depth),
             "projection");
      con.live = {""};
      Graph g;
      g.begin = first;
      vector<Edge> e;
      g.e.push_back(0);
      g.v.push_back(0);
      g.v.push_back(1);
      for (int t = first; t < last; t++) {
        U h = word[(t + p + 530000) % 53] == '1' ? 6 : 0;
        U i = e.size();
        e.push_back(edge(i, i + 1, h));
        g.e.push_back(i + 1);
        g.v.push_back(i + 2);
      }
      a.put(e);
      for (int j = 1; j <= depth; j++) {
        int lo, hi;
        demand(bool(cin >> lo >> hi), "incomplete interval");
        demand(g.begin <= lo && lo <= 0 && 1 <= hi &&
                   hi <= g.begin + g.length(),
               "losing the mark");
        demand(lift(g, j, lo - g.begin, hi - g.begin), "early exclusion");
        U m = -g.begin;
        cout << p << " " << j << " " << lo << " " << hi << " "
             << g.v[m + 1] - g.v[m] << " " << g.e[m + 1] - g.e[m] << " "
             << g.nodes() << " " << g.arcs() << endl;
      }
      if (!done)
        con.project(k);
      else {
        demand(!lift(g, depth + 1, -g.begin, 1 - g.begin, true),
               "a path remains");
        cout << p << " " << depth + 1 << " empty" << endl;
      }
    }
  }
};
} // namespace
int main(int argc, char **argv) try {
  demand(argc == 2, "usage: cuda_exclusion vertex_capacity < plan");
  auto n = stoull(argv[1]);
  demand(n > 0 && n < (1u << 29), "capacity");
  string w;
  int phases;
  demand(bool(cin >> w >> phases) && w == word && 1 <= phases && phases <= 53,
         "header");
  Engine e{U(n)};
  for (int i = 0; i < phases; i++) {
    int p, rounds;
    demand(bool(cin >> p >> rounds), "phase");
    e.replay(p, rounds);
  }
  gpu(cudaDeviceSynchronize());
  string rest;
  demand(!(cin >> rest), "trailing data");
  return 0;
} catch (const exception &x) {
  cerr << x.what() << endl;
  return 1;
}
