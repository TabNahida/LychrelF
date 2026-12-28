#pragma once
#include <iostream>
#include <stdexcept>
#include <string>

// '-' reads one full decimal integer, so an endpoint can be resumed even
// after the word has outgrown the operating system's argument limit.
namespace orbit_digits {
inline std::string read_seed(const char *argument) {
    if (std::string(argument) != "-")
        return argument;
    std::string s;
    std::cin.width(100000001);
    if (!(std::cin >> s))
        throw std::invalid_argument("missing decimal seed");
    std::cin >> std::ws;
    if (!std::cin.eof() || std::cin.bad())
        throw std::invalid_argument("expected one decimal seed");
    return s;
}
} // namespace orbit_digits
