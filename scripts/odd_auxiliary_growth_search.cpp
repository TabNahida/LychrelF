// Complete base-five radial census through width twelve, using literal digits.
// Every opposite split has the same first sum and hence the same Q future.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    const std::vector<int> pattern = {3, 2, 3, 6, 5, 6, 5, 2};
    for (int width = 0; width <= 12; ++width) {
        uint64_t count = 1;
        for (int i = 0; i < width/2; ++i) count *= 9;
        if (width % 2) count *= 5;
        uint64_t survivors16 = 0, survivors32 = 0, returns = 0;
        std::vector<uint64_t> failures(32);
        for (uint64_t code = 0; code < count; ++code) {
            uint64_t residual = code;
            std::vector<int> digits(width), first, output;
            for (int i = 0; i < width/2; ++i) {
                int sum = residual % 9;
                residual /= 9;
                digits[i] = std::min(sum, 4);
                digits[width-1-i] = sum-digits[i];
            }
            if (width % 2) digits[width/2] = residual;
            for (int elapsed = 0; elapsed < 32; ++elapsed) {
                int n = digits.size(), carry = 0;
                first.resize(n);
                for (int i = 0; i < n; ++i) {
                    int sum = digits[i]+digits[n-1-i]+carry;
                    first[i] = sum % 5;
                    carry = sum/5;
                }
                if (carry) {
                    ++failures[elapsed];
                    break;
                }
                output.resize(n+1);
                carry = 1;
                for (int i = 0; i < n; ++i) {
                    int sum = first[i]+first[n-1-i]+carry;
                    output[i] = sum % 5;
                    carry = sum/5;
                }
                output[n] = carry;
                digits = output;
                if (elapsed == 15) {
                    ++survivors16;
                    bool matches = true;
                    for (int i = 0; i < 8; ++i)
                        if (digits[i]+digits[digits.size()-1-i] != pattern[i])
                            matches = false;
                    if (matches) ++returns;
                }
                if (elapsed == 31) ++survivors32;
            }
        }
        std::cout << "{\"width\":" << width << ",\"radial_sources\":" << count
                  << ",\"survivors_16\":" << survivors16
                  << ",\"survivors_32\":" << survivors32
                  << ",\"sixteen_map_S_returns\":" << returns
                  << ",\"failures_by_attempt\":[";
        for (int i = 0; i < 32; ++i) {
            if (i) std::cout << ',';
            std::cout << failures[i];
        }
        std::cout << "]}\n";
    }
}
