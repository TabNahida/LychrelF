// Test literal completions of six-pair decimal prefixes. Only a
// witness search: every unresolved row is kept for a later CPU pass.
// Input and output use the four fields produced by decimal_delay 6.
#include <chrono>
#include <fstream>
#include <iostream>
#include <array>
#include <stdint.h>
#include <algorithm>
#include <vector>
#include <stdexcept>
#include <string>
#include "decimal_bcd.cuh"
#include <string_view>
using namespace std;
namespace {
using Small = unsigned;
using Clock = chrono::steady_clock;
void gpu(cudaError_t err) {
    if (err != cudaSuccess)
        throw runtime_error(cudaGetErrorString(err));
}
template <typename T> struct Device {
    T *p;
    Device(size_t n) { gpu(cudaMalloc(&p, n * sizeof(T))); }
    ~Device() { cudaFree(p); }
};
struct Packed : decimal_bcd::Digits {
    __device__ __forceinline__ bool pal(int w) const {
        for (int j = 0; j < w / 2; j++)
            if (at(j) != at(w - 1 - j))
                return false;
        return true;
    }
    __device__ __forceinline__ bool target(int w, int t) {
        while (t--) {
            if (w >= 48)
                return false;
            int shift = 4 * (w % 8);
            switch (w / 8) {
            case 1:
                add<1>(0, shift);
                w += d[1] >> shift;
                break;
            case 2:
                add<2>(0, shift);
                w += d[2] >> shift;
                break;
            case 3:
                add<3>(0, shift);
                w += d[3] >> shift;
                break;
            case 4:
                add<4>(0, shift);
                w += d[4] >> shift;
                break;
            case 5:
                add<5>(0, shift);
                w += d[5] >> shift;
                break;
            default:
                return false;
            }
        }
        return pal(w);
    }
};
struct Query {
    Small code, t;
};

__global__ void search(const Query *rows, Small span, Small offset, Small n, int extra,
                       Small *answer) {
    Small i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n)
        return;
    Small j = i / span + offset, u = i % span;
    auto v = rows[j];
    int k = 6 + extra;
    int w = 2 * k + (u % 11 != 0);
    Small a = v.code, b = u / 11;
    Packed x{};
    for (int p = k - 1; p >= 0; --p) {
        int q;
        if (p >= 6) {
            q = b % 19;
            b /= 19;
        } else {
            q = a % 19;
            a /= 19;
        }
        x.put(w - 1 - p, min(q, 9));
        x.put(p, max(q - 9, 0));
    }
    if (w % 2)
        x.put(k, u % 11 - 1);
    if (x.target(w, v.t))
        atomicMin(&answer[j], u);
}
Small count(int z) {
    Small n = 11;
    while (z-- > 0)
        n *= 19;
    return n;
}
string digits(Small x, int k) {
    string s(k, '0');
    for (int j = k; j-- > 0;)
        s[j] = "0123456789ABCDEFGHI"[x % 19], x /= 19;
    return s;
}
string write(Small u, int k) { return digits(u / 11, k) + "_0123456789"[u % 11]; }

struct Row {
    string word, answer;
    int lower, target;
};
constexpr size_t batch = 1u << 20;
constexpr string_view letters = "0123456789ABCDEFGHI";
void run(vector<Row> &rows, int depth, Device<Query> &tasks, Device<Small> &answers) {
    vector<Query> work;
    vector<Small> index;
    for (Small j = 0; j < rows.size(); ++j) {
        auto &r = rows[j];
        if (r.word.size() != 6 || r.word.front() == '0' || r.lower < 1 || r.target < r.lower ||
            r.target > 39)
            throw runtime_error("invalid prefix or time");
        Small code = 0;
        for (char c : r.word) {
            auto q = letters.find(c);
            if (q == string_view::npos)
                throw runtime_error("sum");
            code = 19 * code + Small(q);
        }
        if (r.answer == "?") {
            work.push_back({code, Small(r.target)});
            index.push_back(j);
        }
    }
    vector<Small> h(work.size());
    auto begin = Clock::now();
    for (int k = 0; k <= depth && !work.empty(); ++k) {
        auto len = work.size();
        gpu(cudaMemcpy(tasks.p, work.data(), sizeof(Query) * len, cudaMemcpyHostToDevice));
        gpu(cudaMemset(answers.p, 0xff, sizeof(Small) * len));
        Small span = count(k), block = max(1u, (1u << 24) / span);
        for (Small off = 0; off < len; off += block) {
            Small n = min(Small(len) - off, block) * span;
            search<<<(n + 127) / 128, 128>>>(tasks.p, span, off, n, k, answers.p);
            gpu(cudaGetLastError());
            if (off % (block * 32) == 0)
                gpu(cudaDeviceSynchronize());
        }
        gpu(cudaMemcpy(h.data(), answers.p, sizeof(Small) * len, cudaMemcpyDeviceToHost));
        size_t j = 0;
        for (Small i = 0; i < len; i++) {
            if (h[i] == ~0u) {
                index[j] = index[i];
                work[j++] = work[i];
            } else {
                if (h[i] >= span)
                    throw runtime_error("invalid result");
                rows[index[i]].answer = write(h[i], k);
            }
        }
        work.resize(j);
        index.resize(j);
        cerr << "depth " << k << " trials " << len * span << " hits " << len - j << " left " << j
             << " elapsed " << chrono::duration<double>(Clock::now() - begin).count() << endl;
    }
    for (auto &r : rows)
        cout << r.word << " " << r.lower << " " << r.target << " " << r.answer << "\n";
    if (!cout.flush())
        throw runtime_error("write");
}
} // namespace
int main(int argc, char **argv) try {
    if (argc != 2 || string_view(argv[1]).size() != 1 || *argv[1] < '0' || *argv[1] > '5')
        throw invalid_argument("cuda_six MAX_EXTRA_PAIRS (0..5)");
    int depth = *argv[1] - '0';
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    gpu(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
    Device<Query> tasks(batch);
    Device<Small> answers(batch);
    vector<Row> rows;
    rows.reserve(batch);
    Row r;
    while (cin >> r.word) {
        if (!(cin >> r.lower >> r.target >> r.answer))
            throw runtime_error("truncated row");
        rows.push_back(r);
        if (rows.size() == batch) {
            run(rows, depth, tasks, answers);
            rows.clear();
        }
    }
    if (!cin.eof())
        throw runtime_error("input");
    if (!rows.empty())
        run(rows, depth, tasks, answers);
} catch (const exception &e) {
    cerr << e.what() << endl;
    return 1;
}
