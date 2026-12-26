// Finite part of the decimal all-nines lower bound. One byte per digit,
// least significant first. Only the independent verifier uses packed BCD
// for arithmetic. The two implementations exchange complete endpoint words.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define NINES_AVX2
#endif

namespace {
using Byte = std::uint8_t;
using Word = std::vector<Byte>;
using Add = int (*)(const Byte*, Byte*, int, bool);

int scalar(const Byte* x, Byte* out, int n, bool coeff) {
    int c = coeff;
    for (int i = 0; i < n; ++i) {
        int d = x[n-1-i];
        int v = x[i] + (coeff ? 9-d : d) + c;
        c = v >= 10;
        out[i] = v-10*c;
    }
    out[n] = c;
    return n+c;
}

#ifdef NINES_AVX2
// Read or write at most 31 padding bytes at either end. Only the valid
// lanes contribute to the next carry, even for a partial final block.
__attribute__((target("avx2")))
int blocks(const Byte* x, Byte* out, int n, bool coeff) {
    const auto nine = _mm256_set1_epi8(9);
    const auto reverse = _mm256_setr_epi8(
        15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0, 15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0);
    const auto index = _mm256_setr_epi64x(0, 0x0101010101010101LL,
                                           0x0202020202020202LL, 0x0303030303030303LL);
    const auto bits = _mm256_set1_epi64x(-9205322385119247871LL); // 0x8040201008040201
    std::uint64_t c = coeff;
    for (int i = 0; i < n; i += 32) {
        auto a = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(x+i));
        auto b = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(x+n-i-32));
        b = _mm256_shuffle_epi8(_mm256_permute4x64_epi64(b, 0x4e), reverse);
        if (coeff) b = _mm256_sub_epi8(nine, b);
        auto v = _mm256_add_epi8(a, b);
        // For v<9, v=9 and v>9 the two bits at this position add to
        // 0, 1 and 2. Binary carry propagation is exactly decimal carry
        // propagation. XOR removes the original bits, leaving carry-ins.
        std::uint64_t p = std::uint32_t(_mm256_movemask_epi8(
            _mm256_cmpgt_epi8(v, _mm256_set1_epi8(8))));
        std::uint64_t g = std::uint32_t(_mm256_movemask_epi8(_mm256_cmpgt_epi8(v, nine)));
        auto in = (p+g+c) ^ p ^ g;
        c = (in >> std::min(32, n-i)) & 1;
        auto bytes = _mm256_shuffle_epi8(_mm256_set1_epi32(static_cast<int>(in)), index);
        v = _mm256_sub_epi8(v, _mm256_cmpeq_epi8(_mm256_and_si256(bytes, bits), bits));
        auto tens = _mm256_and_si256(_mm256_cmpgt_epi8(v, nine), _mm256_set1_epi8(10));
        _mm256_storeu_si256(reinterpret_cast<__m256i*>(out+i), _mm256_sub_epi8(v, tens));
    }
    out[n] = c;
    return n+int(c);
}
#endif

struct Buffer {
    Word data;
    explicit Buffer(int n) : data(n+64) {}
    Byte* start() { return data.data()+32; }
};

struct Row {
    int d, s, width, best, when;
    Word packed;
};

Word pack(const Byte* x, int width) {
    Word w((width+1)/2);
    for (int j = 0; j < width; ++j) w[j/2] |= x[j] << (4*(j%2));
    return w;
}

void write(std::ostream& stream, const Row& r) {
    for (int x : {r.d, r.s, r.width, r.best, r.when})
        for (int i = 0; i < 4; ++i) stream.put(static_cast<char>(x >> (8*i)));
    stream.write(reinterpret_cast<const char*>(r.packed.data()), r.packed.size());
}

struct Job {
    int d, s;
    Word u;
};

Row scan(const Job& job, int bonus, Add add) {
    const int d = job.d;
    const int end = 2*d+bonus-1;
    const int capacity = 2*d+end-job.s;
    Buffer a(capacity), b(capacity);
    auto x = a.start(), y = b.start();
    for (int i = 0; i < d; ++i) {
        x[i] = 9-job.u[i];
        x[d+i] = job.u[i];
    }
    int n = 2*d;
    int best = 0, when = 0;
    for (int t = job.s+1; t <= end; ++t) {
        n = add(x, y, n, false);
        std::swap(x, y);
        int j = 0;
        while (j < n/2 && x[j] == x[n-j-1]) ++j;
        if (j == n/2) return {d, job.s, n, -1, t, {}};
        if (!when || best < j) best = j, when = t;
    }
    return {d, job.s, n, best, when, pack(x, n)};
}

void flush(std::vector<Job>& jobs, std::ostream& stream, int bonus, Add add) {
    if (jobs.empty()) return;
    std::vector<Row> rows(jobs.size());
    #pragma omp parallel for schedule(dynamic, 2)
    for (int i = 0; i < int(jobs.size()); ++i) rows[i] = scan(jobs[i], bonus, add);
    for (const auto& row : rows) {
        if (row.best < 0) throw std::logic_error("palindrome at D=" +
            std::to_string(row.d) + ", t=" + std::to_string(row.when));
        write(stream, row);
    }
    jobs.clear();
}

void solve(std::ostream& stream, int bonus, int cap, Add add) {
    std::vector<Job> jobs;
    Buffer a(cap+1), b(cap+1);
    auto u = a.start(), v = b.start();
    int g = 0;
    for (int s = 0; s <= cap; ++s) {
        if (s-2*g >= bonus) {
            flush(jobs, stream, bonus, add);
            write(stream, Row{g,s,g,0,0,pack(u, g)});
            std::cerr << "Cutoff s=" << s << ", g=" << g << "\n";
            return;
        }
        const int next = add(u, v, g, true);
        if (next > g && g >= 4) {
            jobs.push_back({g,s,Word(u,u+g)});
            if (jobs.size() == 512) flush(jobs, stream, bonus, add);
        }
        std::swap(u, v);
        g = next;
    }
    throw std::runtime_error("coefficient cap reached");
}
} // namespace

int main(int argc, char** argv) try {
    if ((argc != 4 && argc != 5) || (argc == 5 && std::string(argv[4]) != "--scalar"))
        throw std::invalid_argument("usage: nines BONUS CAP OUTPUT [--scalar]");
    Add add = scalar;
#ifdef NINES_AVX2
    if (argc == 4 && __builtin_cpu_supports("avx2")) add = blocks;
#endif
    int bonus = std::stoi(argv[1]), cap = std::stoi(argv[2]);
    if (bonus < 10 || cap < bonus || cap > std::numeric_limits<int>::max()/6)
        throw std::invalid_argument("need 10 <= BONUS <= CAP <= INT_MAX/6");
    std::ofstream stream;
    stream.exceptions(std::ios::failbit | std::ios::badbit);
    stream.open(argv[3], std::ios::binary);
    solve(stream, bonus, cap, add);
    stream.close();
} catch (const std::exception& err) {
    std::cerr << err.what() << '\n';
    return 1;
}
