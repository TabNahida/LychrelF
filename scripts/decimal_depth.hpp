#pragma once
// Count all paths, including repeated visits. No cache and no symmetry
// quotient on interior cuts. See docs/decimal-depth.md.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace depth_test {
using U = std::uint64_t;
using std::string;
using std::vector;

inline string word(U mask, int p) {
    string s;
    for (int i = 0; i < p; ++i)
        s += char('0' + ((mask >> i) & 1));
    return s;
}

// The two programs use different temporal origins. Report one common
// rotation for the final unfiltered rows, preserving their multiplicity.
template <class Key> string labels(string s, Key x) {
    string z;
    for (char c : s) {
        int n = c == '1' ? 5 : 2;
        int a = x & ((1 << n) - 1);
        if (a >= (n == 5 ? 22 : 4))
            throw std::logic_error("bad label");
        z += char('a' + a);
        x >>= n;
    }
    if (x)
        throw std::logic_error("extra bits");
    string best = s + " " + z;
    for (size_t i = 1; i < s.size(); ++i)
        best = std::min(best, s.substr(i) + s.substr(0, i) + " " + z.substr(i) + z.substr(0, i));
    return best;
}

struct Job {
    int steps, gain, limit, threads;
    string omit;
    U schedules = 0, skipped = 0, roots = 0, work = 0, widest = 0;
    int height = 0;
    vector<string> ends;

    bool read(int capacity) {
        if (!(std::cin >> steps)) {
            if (std::cin.eof())
                return false;
            throw std::invalid_argument("bad period");
        }
        if (!(std::cin >> gain >> limit >> threads >> omit) || steps < 2 || steps > 48 ||
            gain < 1 || gain > steps / 2 || steps > 4 * gain || 2 * steps + 3 * gain > capacity ||
            limit < 2 || limit > 100000 || threads < 1 || threads > 64)
            throw std::invalid_argument("range");
        if (omit != "-") {
            if (int(omit.size()) != steps || std::count(omit.begin(), omit.end(), '1') != gain ||
                omit.find_first_not_of("01") != string::npos)
                throw std::invalid_argument("excluded schedule");
            omit += omit;
        }
        return true;
    }

    template <class Key, class Next> void scan(const string &bits, vector<Key> &row, Next next) {
        ++schedules;
        if (row.empty())
            throw std::logic_error("empty root");
        roots += row.size();
        if (omit != "-" && omit.find(bits) != string::npos) {
            ++skipped;
            return;
        }
        vector<Key> buffer;
        vector<vector<Key>> batches;
        for (int d = 1; !row.empty(); d++) {
            U n = row.size();
            if (n > 20000000 || work + n > 150000000000ULL)
                throw std::runtime_error("work limit, undecided");
            work += n;
            widest = std::max(widest, n);
            height = std::max(height, d);
            if (d == limit) {
                if (ends.size() + n > 20000)
                    throw std::runtime_error("too many terminal rows");
                for (Key x : row)
                    ends.push_back(labels(bits, x));
                break;
            }
            // A true D-pair match has at least D-1 retained rows.
            // Never require a lookahead from the D-th one.
            bool raw = (d + 1 == limit);
            if (n < 30000 || threads == 1) {
                buffer.clear();
                next(row, 0, n, buffer, raw);
                row.swap(buffer);
            } else {
                batches.resize(threads);
                {
                    vector<std::jthread> active;
                    for (int k = 0; k < threads; k++) {
                        batches[k].clear();
                        active.emplace_back([&, k] {
                            next(row, k * n / threads, (k + 1) * n / threads, batches[k], raw);
                        });
                    }
                }
                row.clear();
                for (auto &out : batches)
                    row.insert(row.end(), out.begin(), out.end());
            }
            if (d % 1000 == 0)
                std::cerr << bits << " " << d << " " << n << " " << work << std::endl;
        }
    }

    void finish() {
        if (skipped != U(omit != "-"))
            throw std::runtime_error("missing omitted schedule");
        std::sort(ends.begin(), ends.end());
        for (const auto &x : ends)
            std::cout << "F " << x << '\n';
        std::cout << "D " << steps << " " << gain << " " << schedules << " " << skipped << " "
                  << roots << " " << height << " " << work << " " << widest << " " << ends.size()
                  << std::endl;
    }
};
} // namespace depth_test
