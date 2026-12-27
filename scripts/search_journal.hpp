#pragma once
// Optional private restart files for long deterministic graph searches.
// The caller supplies a local scratch directory. Formats are specific to
// one executable and input. No restart files are needed to replay a result.
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <cstring>
#include <type_traits>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __unix__
#include <fcntl.h>
#include <unistd.h>
#endif

namespace lychrel::resume {
using U = std::uint64_t;
namespace fs = std::filesystem;

struct Check {
    U sum = 0x9e3779b97f4a7c15ULL;
    void add(const void *p, std::size_t size) {
        auto bytes = static_cast<const unsigned char *>(p);
        while (size >= 8) {
            U v;
            std::memcpy(&v, bytes, 8);
            sum = (sum ^ v) * 0xbf58476d1ce4e5b9ULL;
            bytes += 8;
            size -= 8;
        }
        while (size--)
            sum = (sum ^ *bytes++) * 0x100000001b3ULL;
    }
};

inline fs::path folder;
inline void configure(const char *binary) {
    auto root = std::getenv("LYCHRELF_CHECKPOINTS");
    if (!root || !*root)
        return;
    std::ifstream src(binary, std::ios::binary);
    if (!src)
        throw std::runtime_error("pass a path to the executable for restart support");
    Check id;
    char page[16384];
    while (src.read(page, sizeof page) || src.gcount())
        id.add(page, src.gcount());
    if (!src.eof())
        throw std::runtime_error("cannot identify restart binary");
    folder = fs::path(root) / std::to_string(id.sum);
    fs::create_directories(folder);
}

class Write {
    fs::path path, temp;
    std::ofstream out;
    Check check;

  public:
    explicit Write(const fs::path &dest) : path(dest), temp(path.string() + ".partial") {
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out.open(temp, std::ios::binary | std::ios::trunc);
    }
    template <class T> void block(const T *p, std::size_t n) {
        static_assert(std::is_trivially_copyable_v<T>);
        if (!n)
            return;
        check.add(p, n * sizeof(T));
        out.write(reinterpret_cast<const char *>(p), n * sizeof(T));
    }
    void put(U x) { block(&x, 1); }
    void commit() {
        out.write(reinterpret_cast<const char *>(&check.sum), sizeof check.sum);
        out.close();
#ifdef __unix__
        int fd = ::open(temp.c_str(), O_RDONLY);
        if (fd < 0)
            throw std::runtime_error("cannot sync restart file");
        int err = ::fsync(fd);
        ::close(fd);
        if (err)
            throw std::runtime_error("restart file sync failed");
#endif
        fs::rename(temp, path);
    }
};

class Read {
    std::ifstream in;
    Check check;

  public:
    explicit Read(const fs::path &p) {
        in.exceptions(std::ios::badbit | std::ios::failbit);
        in.open(p, std::ios::binary);
    }
    template <class T> void block(T *p, std::size_t n) {
        static_assert(std::is_trivially_copyable_v<T>);
        if (!n)
            return;
        in.read(reinterpret_cast<char *>(p), n * sizeof(T));
        check.add(p, n * sizeof(T));
    }
    U get(U bound = ~U(0)) {
        U a;
        block(&a, 1);
        if (a > bound)
            throw std::runtime_error("restart field out of range");
        return a;
    }
    void expect(U want) {
        if (get() != want)
            throw std::runtime_error("restart input mismatch");
    }
    void finish() {
        U sum;
        in.read(reinterpret_cast<char *>(&sum), sizeof sum);
        if (sum != check.sum || in.peek() != std::char_traits<char>::eof())
            throw std::runtime_error("invalid restart checksum or size");
    }
};
} // namespace lychrel::resume
