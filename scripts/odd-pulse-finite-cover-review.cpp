// Independent finite cover from the frozen radial integer intervals.
// No producer code, modular endpoint expansion, or raw frontier is used.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

using I = std::int64_t;
constexpr I first_modulus = 24037;
constexpr I upper_exclusive = I{1} << 28;
constexpr I final_phase = 3998;

static bool radial_hit(I N, I w, I t) {
    const I m = (N - 9) / 4;
    const I memory = 2 * t - 3 + 4 * ((t - 2) / 3);
    if (m < 9 * memory + 24) return false;
    // All numerators below are positive. Integer division is therefore
    // floor; adding 15 implements the exact ceiling with denominator 16.
    const I lower = (7 * m + memory - 6 + 15) / 16;
    const I upper = (23 * m - memory - 12) / 32;
    const std::array<I, 4> radial_values = {
        w - 2, w - (2 * m + 6),
        (N - w) - 2, (N - w) - (2 * m + 6)
    };
    for (I r : radial_values) {
        if (lower <= r && r <= upper) return true;
    }
    return false;
}

static I first_hit(I N) {
    I w = N - 3;
    const I m = (N - 9) / 4;
    for (I t = 2; t <= final_phase; t += 2) {
        const I memory = 2 * t - 3 + 4 * ((t - 2) / 3);
        // This budget increases with t. Once the local-size condition
        // fails, every later phase is ineligible as well.
        if (m < 9 * memory + 24) break;
        if (radial_hit(N, w, t)) return t;
        w = (4 * w) % N;
    }
    return 0;
}

int main(int argc, char** argv) {
    try {
        if (argc != 4) throw std::runtime_error("Expected hit binary, failure list, and summary paths");
        std::ofstream hits(argv[1], std::ios::binary | std::ios::trunc);
        std::ofstream failures(argv[2], std::ios::trunc);
        std::ofstream summary(argv[3], std::ios::trunc);
        if (!hits || !failures || !summary) throw std::runtime_error("Cannot open output files");
        std::array<std::uint64_t, final_phase + 1> histogram{};
        std::uint64_t examined = 0, failed = 0, sum_phase = 0;
        I largest_phase = 0, last_modulus = 0;
        for (I N = first_modulus; N < upper_exclusive; N += 16) {
            const I phase = first_hit(N);
            const std::array<unsigned char, 2> encoded = {
                static_cast<unsigned char>(phase & 255),
                static_cast<unsigned char>((phase >> 8) & 255)
            };
            hits.write(reinterpret_cast<const char*>(encoded.data()), encoded.size());
            ++examined;
            ++histogram[phase];
            sum_phase += static_cast<std::uint64_t>(phase);
            if (phase == 0) {
                ++failed;
                failures << N << '\n';
            }
            if (phase > largest_phase) largest_phase = phase;
            last_modulus = N;
        }
        hits.close();
        failures.close();
        if (!hits || !failures) throw std::runtime_error("Incomplete output write");
        const std::uint64_t expected = (upper_exclusive - 1 - first_modulus) / 16 + 1;
        if (examined != expected || examined != 16775714) throw std::runtime_error("Incomplete modulus range");
        summary << "{\n  \"status\": \"independent_radial_cover_scan_complete\",\n"
                << "  \"first_modulus\": " << first_modulus << ",\n"
                << "  \"upper_exclusive\": " << upper_exclusive << ",\n"
                << "  \"last_modulus\": " << last_modulus << ",\n"
                << "  \"modulus_step\": 16,\n  \"last_even_phase\": " << final_phase << ",\n"
                << "  \"moduli_examined\": " << examined << ",\n"
                << "  \"no_sufficient_window\": " << failed << ",\n"
                << "  \"maximum_first_hit_phase\": " << largest_phase << ",\n"
                << "  \"sum_first_hit_phases\": " << sum_phase << ",\n"
                << "  \"hit_encoding\": \"little-endian unsigned 16-bit phase; zero means no eligible hit\",\n"
                << "  \"histogram\": {";
        bool first = true;
        for (I phase = 0; phase <= final_phase; ++phase) {
            if (histogram[phase]) {
                if (!first) summary << ',';
                summary << "\n    \"" << phase << "\": " << histogram[phase];
                first = false;
            }
        }
        summary << "\n  }\n}\n";
        summary.close();
        if (!summary) throw std::runtime_error("Incomplete summary write");
        std::cout << "examined=" << examined << " failed=" << failed
                  << " maximum_first_hit_phase=" << largest_phase
                  << " last_modulus=" << last_modulus << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
