// Exact sufficient-window cover of a finite necessary modulus superset.
// No raw pulse graph, factorization, order, or qualifying-root test is used.
// Compile: g++ -O3 -std=c++17 scripts/odd-pulse-finite-cover-scan.cpp -o /tmp/odd-pulse-finite-cover-scan
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
struct Failure { U n, last_phase, next_phase, next_memory; bool size_guard; };
struct Witness { U n, phase, memory, coordinate, region; };
constexpr U MAX_N_EXCLUSIVE = U{1} << 28;
constexpr U MAX_PHASE = 3998;
constexpr std::array<const char*,4> NAMES{{"C", "A", "-C", "-A"}};

U memory(U phase) { return 2*phase-3+4*((phase-2)/3); }

// Positive-coordinate test, with all real endpoints multiplied by 128.
int positive_region(U n, U s, U w) {
    const U coordinate = 128*w;
    if (14*n+8*s+82 <= coordinate && coordinate <= 23*n-4*s+1) return 0;
    if (78*n+8*s+18 <= coordinate && coordinate <= 87*n-4*s-63) return 1;
    return -1;
}

int region(U n, U s, U w) {
    int value = positive_region(n, s, w);
    if (value >= 0) return value;
    // The zero coordinate is its own antipode; using n would be incorrect.
    const U opposite = w == 0 ? 0 : n-w;
    value = positive_region(n, s, opposite);
    return value < 0 ? -1 : value+2;
}

// A deterministic, explicitly little-endian 64-bit FNV-1a evidence digest.
// Unsigned wraparound is used only here, never in the mathematical tests.
void hash_word(U& hash, U value) {
    for (unsigned byte = 0; byte < 8; ++byte) {
        hash ^= (value >> (8*byte)) & U{255};
        hash *= U{1099511628211};
    }
}

void write_witness(const Witness& value) {
    std::cout << "{\"N\":" << value.n << ",\"phase\":" << value.phase
              << ",\"memory\":" << value.memory << ",\"coordinate\":" << value.coordinate
              << ",\"region\":\"" << NAMES[value.region] << "\",\"extinction_by\":"
              << value.phase+4 << "}";
}

int main(int argc, char** argv) {
    U lower = 24037, upper = MAX_N_EXCLUSIVE, max_phase = MAX_PHASE;
    std::string phase_output;
    try {
        for (int i = 1; i < argc; i += 2) {
            if (i+1 >= argc) throw std::runtime_error("missing argument value");
            const std::string option = argv[i];
            if (option == "--phase-output") { phase_output = argv[i+1]; continue; }
            const U value = std::stoull(argv[i+1]);
            if (option == "--lower") lower = value;
            else if (option == "--upper-exclusive") upper = value;
            else if (option == "--max-phase") max_phase = value;
            else throw std::runtime_error("unknown argument");
        }
        if (lower < 24037 || lower % 16 != 5 || upper <= lower || upper > MAX_N_EXCLUSIVE)
            throw std::runtime_error("invalid modulus range");
        if (max_phase < 2 || max_phase > MAX_PHASE || max_phase % 2)
            throw std::runtime_error("invalid even phase cap");
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
    std::ofstream phase_stream;
    if (!phase_output.empty()) {
        phase_stream.open(phase_output, std::ios::binary);
        if (!phase_stream) { std::cerr << "cannot open phase output\n"; return 2; }
    }
    const U expected = (upper-1-lower)/16+1;
    U tested = 0, covered = 0, tested_phases = 0, max_hit = 0;
    U size_failures = 0, horizon_failures = 0;
    U hash = U{14695981039346656037ULL};
    std::map<U,U> phase_histogram, failure_last_phase_histogram;
    std::array<U,4> interval_counts{};
    std::vector<Failure> failures;
    std::vector<Witness> delay_records;
    for (U n = lower; n < upper; n += 16) {
        ++tested;
        U w = n-3, phase = 2, last_phase = 0;
        bool hit = false;
        for (; phase <= max_phase; phase += 2) {
            const U s = memory(phase);
            // S is increasing, so no later phase can pass this local-size guard.
            if (n < 36*s+105) break;
            ++tested_phases;
            last_phase = phase;
            const int found = region(n, s, w);
            if (found >= 0) {
                hit = true;
                ++covered;
                ++phase_histogram[phase];
                ++interval_counts[found];
                for (U value : {n, phase, s, w, U(found)}) hash_word(hash, value);
                if (phase > max_hit) {
                    max_hit = phase;
                    delay_records.push_back({n, phase, s, w, U(found)});
                }
                break;
            }
            w = (4*w) % n;
        }
        if (phase_stream.is_open()) {
            const U recorded_phase = hit ? phase : 0;
            const char bytes[2] = {static_cast<char>(recorded_phase & 255),
                                   static_cast<char>((recorded_phase >> 8) & 255)};
            phase_stream.write(bytes, 2);
        }
        if (!hit) {
            const bool size_guard = phase <= max_phase;
            size_failures += size_guard;
            horizon_failures += !size_guard;
            ++failure_last_phase_histogram[last_phase];
            failures.push_back({n, last_phase, phase, memory(phase), size_guard});
            // A zero phase distinguishes the failure stream from successful witnesses.
            for (U value : {n, U{0}, last_phase, phase, U(size_guard)}) hash_word(hash, value);
        }
    }
    if (tested != expected || covered+failures.size() != tested) return 3;
    if (phase_stream.is_open()) {
        phase_stream.flush();
        if (!phase_stream) { std::cerr << "phase output write failed\n"; return 4; }
    }
    std::cout << "{\n  \"schema\":\"odd-pulse-finite-cover-scan-v1\",\n"
              << "  \"status\":\"finite_sufficient_window_scan_completed\",\n"
              << "  \"lower_inclusive\":" << lower << ",\n  \"upper_exclusive\":" << upper
              << ",\n  \"modulus_stride\":16,\n  \"modulus_residue\":5,\n"
              << "  \"even_phase_lower\":2,\n  \"even_phase_upper\":" << max_phase
              << ",\n  \"moduli_tested\":" << tested << ",\n  \"covered_moduli\":" << covered
              << ",\n  \"cover_failures\":" << failures.size()
              << ",\n  \"tested_even_phase_points\":" << tested_phases
              << ",\n  \"maximum_first_hit_phase\":" << max_hit
              << ",\n  \"maximum_certified_extinction_phase\":" << max_hit+4
              << ",\n  \"size_guard_failures\":" << size_failures
              << ",\n  \"phase_horizon_failures\":" << horizon_failures
              << ",\n  \"witness_stream_fnv1a64_decimal\":\"" << hash << "\",\n";
    std::cout << "  \"first_hit_phase_histogram\":{";
    bool comma = false;
    for (auto [phase,count] : phase_histogram) {
        if (comma) std::cout << ',';
        comma = true;
        std::cout << '"' << phase << "\":" << count;
    }
    std::cout << "},\n  \"interval_counts\":{";
    for (unsigned i=0; i<4; ++i) {
        if (i) std::cout << ',';
        std::cout << '"' << NAMES[i] << "\":" << interval_counts[i];
    }
    std::cout << "},\n  \"failure_last_tested_phase_histogram\":{";
    comma = false;
    for (auto [phase,count] : failure_last_phase_histogram) {
        if (comma) std::cout << ',';
        comma = true;
        std::cout << '"' << phase << "\":" << count;
    }
    std::cout << "},\n  \"successive_delay_records\":[";
    comma = false;
    for (const auto& value : delay_records) {
        if (comma) std::cout << ',';
        comma = true;
        write_witness(value);
    }
    std::cout << "],\n  \"failures\":[";
    comma = false;
    for (const auto& value : failures) {
        if (comma) std::cout << ',';
        comma = true;
        std::cout << "{\"N\":" << value.n << ",\"last_tested_phase\":" << value.last_phase
                  << ",\"first_untested_phase\":" << value.next_phase
                  << ",\"memory_at_first_untested_phase\":" << value.next_memory
                  << ",\"reason\":\"" << (value.size_guard ? "local_size_guard_exhausted" : "phase_horizon_exhausted")
                  << "\"}";
    }
    std::cout << "],\n  \"raw_pulse_replay_performed\":false,\n"
              << "  \"order_or_qualifying_root_classification_performed\":false,\n"
              << "  \"cover_failure_interpreted_as_survival\":false,\n"
              << "  \"floating_point_arithmetic_used\":false,\n"
              << "  \"ordinary_lychrel_existence_asserted\":false\n}\n";
}
