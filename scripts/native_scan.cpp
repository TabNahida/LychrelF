// Ordinary reverse-and-add search. No symbolic conclusions are made here.
// Input per line: base start stop steps inspect period cycles start_bound width [from_step].
// Absolute times for stops, suffix-relative positions for pattern proposals.
// Output is ordered by job, then by first occurrence within a batch.
#include <algorithm>
#include <charconv>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <span>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace {
using Digit = unsigned long;
using Word = std::vector<Digit>;   // low digit first for addition
using View = std::span<const Digit>;
using Size = std::size_t;
using std::vector;

struct Job {
    Digit base;
    mpz_class first, stop;
    Size steps, inspect, periods, cycles, max_start, width, from_step;
};

template<class T> T natural(const std::string& s) {
    T n{};
    auto end = s.data()+s.size();
    auto [ptr, err] = std::from_chars(s.data(), end, n);
    if (s.empty() || ptr != end || err != std::errc{} || n < 0)
        throw std::invalid_argument("invalid nonnegative integer");
    return n;
}

Job parse(const std::string& line) {
    std::istringstream in(line);
    vector<std::string> parts;
    for (std::string s; in >> s;) parts.push_back(s);
    if (parts.size() != 9 && parts.size() != 10)
        throw std::invalid_argument("expected nine or ten fields");
    Job job{natural<Digit>(parts[0]), mpz_class(parts[1], 10), mpz_class(parts[2], 10),
            natural<Size>(parts[3]), natural<Size>(parts[4]), natural<Size>(parts[5]),
            natural<Size>(parts[6]), natural<Size>(parts[7]), natural<Size>(parts[8]),
            parts.size() == 10 ? natural<Size>(parts[9]) : 0};
    if (job.base < 2 || job.first < 0 || job.first >= job.stop || job.inspect > job.steps ||
        job.from_step > 1 || !job.periods || job.cycles < 4 || !job.width ||
        job.steps == std::numeric_limits<Size>::max())
        throw std::invalid_argument("bad search domain");
    return job;
}

Word digits(mpz_class n, Digit base) {
    Word w;
    do {
        w.push_back(mpz_tdiv_q_ui(n.get_mpz_t(), n.get_mpz_t(), base));
    } while (n != 0);
    return w;
}

void advance(Word& w, Word& next, Digit base) {
    next.resize(w.size());
    Digit carry = 0;
    for (Size i = 0; i < w.size(); ++i) {
        // Compare to the distance from overflow. Works even at ULONG_MAX.
        Digit gap = base - w[w.size()-1-i] - carry;
        carry = w[i] >= gap;
        next[i] = carry ? w[i]-gap : base-(gap-w[i]);
    }
    if (carry) next.push_back(1);
    w.swap(next);
}

struct Run {
    View word;
    Size count;
};

struct Encoding {
    View prefix, suffix;
    vector<Run> runs;
};

bool same(View a, View b) { return std::ranges::equal(a, b); }

struct Fit {
    Size width;
    const Encoding* encoding;
    vector<Size> delta;
};

class Search {
    const vector<Word>& words;   // most significant first, immutable during fitting
    const Job& job;
    std::map<std::tuple<Size, Size, Size>, Encoding> cache;

    const Encoding& encode(Size i, Size width, Size offset) {
        auto [it, fresh] = cache.try_emplace(std::make_tuple(i, width, offset));
        auto& out = it->second;
        if (!fresh) return out;
        View word(words[i]);
        if (offset > word.size() || word.size()-offset < width) return out;
        Size stop = word.size()-(word.size()-offset)%width;
        out.prefix = word.first(offset);
        out.suffix = word.subspan(stop);
        for (Size j = offset; j < stop; j += width) {
            auto chunk = word.subspan(j, width);
            if (out.runs.empty() || !same(out.runs.back().word, chunk))
                out.runs.push_back({chunk, 1});
            else ++out.runs.back().count;
        }
        return out;
    }

    std::optional<Fit> fit(Size start, Size period) {
        Size n = words[start].size();
        Size growth = words[start+period].size()-n;
        for (Size w = 1; w <= std::min(job.width, n); ++w) {
            if (growth % w) continue;
            for (Size off = 0; off < w && off <= n-w; ++off) {
                const auto& first = encode(start, w, off);
                Fit result{w, &first, {}};
                const Encoding* prev = &first;
                bool ok = true;
                for (Size k = start+period; k < words.size() && ok; k += period) {
                    const auto& cur = encode(k, w, off);
                    if (cur.runs.size() != first.runs.size() ||
                        !same(cur.prefix, first.prefix) || !same(cur.suffix, first.suffix)) {
                        ok = false;
                        break;
                    }
                    for (Size j = 0; j < cur.runs.size(); ++j) {
                        const auto& a = prev->runs[j];
                        const auto& b = cur.runs[j];
                        if (!same(a.word, b.word) || b.count < a.count) {
                            ok = false;
                            break;
                        }
                        if (prev == &first) result.delta.push_back(b.count-a.count);
                        else if (b.count-a.count != result.delta[j]) {
                            ok = false;
                            break;
                        }
                    }
                    prev = &cur;
                }
                if (ok) return result;
            }
        }
        return std::nullopt;
    }

    static std::string render(Size start, const vector<Fit>& phases) {
        std::ostringstream out;
        out << '[' << start << ",[";
        bool comma = false;
        for (const auto& p : phases) {
            if (comma) out << ',';
            comma = true;
            const auto& e = *p.encoding;
            out << '[' << p.width << ',' << e.prefix.size() << ",[";
            bool sep = false;
            auto segment = [&](View word, Size count, Size delta) {
                if (word.empty()) return;
                if (sep) out << ',';
                sep = true;
                out << "[[";
                for (Size i = 0; i < word.size(); ++i)
                    out << (i ? "," : "") << word[i];
                out << "]," << count << ',' << delta << ']';
            };
            segment(e.prefix, 1, 0);
            for (Size j = 0; j < e.runs.size(); ++j)
                segment(e.runs[j].word, e.runs[j].count, p.delta[j]);
            segment(e.suffix, 1, 0);
            out << "]]";
        }
        return out.str() + "]]";
    }

public:
    Search(const vector<Word>& states, const Job& opts) : words(states), job(opts) {}

    std::string find() {
        for (Size p = 1; p <= std::min(job.periods, words.size()/job.cycles); ++p) {
            Size last = std::min(job.max_start, words.size()-job.cycles*p);
            for (Size start = 0; start <= last; ++start) {
                vector<Fit> phases;
                bool grows = false;
                for (Size j = 0; j < p; ++j) {
                    auto phase = fit(start+j, p);
                    if (!phase) break;
                    for (Size d : phase->delta) grows |= d != 0;
                    phases.push_back(std::move(*phase));
                }
                if (phases.size() == p && grows) return render(start, phases);
            }
        }
        return "null";
    }
};

struct Result {
    bool palindrome;
    Size step, length;
    std::string proposal;
};

Result scan(const Job& job, const mpz_class& seed) {
    Word w = digits(seed, job.base), next;
    vector<Word> words;
    for (Size k = 0; ; ++k) {
        if (k >= job.from_step) {
            if (std::equal(w.begin(), w.begin()+w.size()/2, w.rbegin()))
                return {true, k, w.size(), {}};
            if (job.inspect && k <= job.inspect) words.emplace_back(w.rbegin(), w.rend());
        }
        if (k == job.steps) break;
        advance(w, next, job.base);
    }
    return {false, job.steps, w.size(), Search(words, job).find()};
}

void run(const Job& job, int workers) {
    std::cout << "J " << job.base << ' ' << job.first << ' ' << job.stop;
    if (job.from_step) std::cout << ' ' << job.from_step;
    std::cout << '\n';
    bool single = job.stop-job.first == 1;
    constexpr int batch = 4096;
    for (mpz_class lo = job.first; lo < job.stop; lo += batch) {
        mpz_class remaining = job.stop-lo;
        int n = remaining < batch ? remaining.get_si() : batch;
        vector<Result> results(n);
        vector<std::exception_ptr> errors(n);
        #pragma omp parallel for schedule(dynamic, 8) num_threads(std::min(workers,n)) if(n > 1)
        for (int i = 0; i < n; ++i) {
            try { results[i] = scan(job, lo+i); }
            catch (...) { errors[i] = std::current_exception(); }
        }
        std::map<Size, int> histogram;
        for (int i = 0; i < n; ++i) {
            if (errors[i]) std::rethrow_exception(errors[i]);
            if (results[i].palindrome) ++histogram[results[i].step];
        }
        for (int i = 0; i < n; ++i) {
            const auto& r = results[i];
            if (!r.palindrome)
                std::cout << "U " << lo+i << ' ' << r.length << ' ' << r.proposal << '\n';
            else if (single)
                std::cout << "P " << r.step << ' ' << r.length << '\n';
            else if (!histogram.empty()) {
                std::cout << 'H';
                for (auto [k, count] : histogram) std::cout << ' ' << k << ' ' << count;
                std::cout << '\n';
                histogram.clear();
            }
        }
    }
    std::cout << "E\n";
}

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::invalid_argument("usage: native_scan workers < jobs");
        int workers = natural<int>(argv[1]);
        if (!workers) throw std::invalid_argument("positive worker count required");
        std::ios::sync_with_stdio(false);
        for (std::string line; std::getline(std::cin, line); ) run(parse(line), workers);
        if (!std::cout) throw std::runtime_error("output error");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
