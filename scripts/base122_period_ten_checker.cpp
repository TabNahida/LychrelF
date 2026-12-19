// Independent Boolean raw-column reconstruction of normalized temporal graphs.
// Stack graph traversal and iterative depth-first ranks differ from the
// producer.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <vector>

using Wide = unsigned __int128;
using Index = uint32_t;
constexpr Index LIVE = UINT32_MAX;
struct WideHash {
  size_t operator()(Wide q) const {
    return uint64_t(q) * 0x9e3779b185ebca87ULL ^ uint64_t(q >> 64);
  }
};
struct Column {
  Index target, output;
};
struct Edge {
  Index source, target;
  Wide word;
  Index rotation;
};
void write_integer(std::ostream &output, Wide value, unsigned bytes) {
  for (unsigned j = 0; j < bytes; ++j) {
    output.put(static_cast<char>(value % 256));
    value /= 256;
  }
}
Index normalize(Index raw) {
  int a = raw & 1, d = (raw >> 1) & 1, e = (raw >> 2) & 1, f = (raw >> 3) & 1;
  return a + 2 * d + 4 * e + 8 * (int(raw >> 4) + e - f + 1);
}
std::vector<std::vector<Column>> complete_columns() {
  std::vector<std::vector<Column>> table(992 * 243);
  size_t raw_count = 0, reduced_count = 0;
  for (int k = 121; k >= 0; --k)
    for (int outer = 15; outer >= 0; --outer) {
      int a = outer & 1, d = outer >> 1 & 1, e = outer >> 2 & 1,
          f = outer >> 3 & 1;
      Index q = normalize(16 * k + outer);
      for (int inner = 15; inner >= 0; --inner) {
        int A = inner & 1, D = inner >> 1 & 1, E = inner >> 2 & 1,
            F = inner >> 3 & 1;
        for (int x = 242; x >= 0; --x) {
          int u = x + a - 122 * A, v = x + D - 122 * d;
          if (u < 0 || u > 121 || v < 0 || v > 121)
            continue;
          int low = u + v + e - 122 * E, high = u + v + F - 122 * f;
          if (low < 0 || low > 121 || high < 0 || high > 121)
            continue;
          ++raw_count;
          table[243 * q + x].push_back(
              {normalize(16 * high + inner), Index(242 - low - k)});
        }
      }
    }
  for (auto &row : table) {
    std::sort(row.begin(), row.end(), [](Column a, Column b) {
      return std::tie(a.output, a.target) > std::tie(b.output, b.target);
    });
    row.erase(std::unique(row.begin(), row.end(),
                          [](Column a, Column b) {
                            return a.output == b.output && a.target == b.target;
                          }),
              row.end());
    reduced_count += row.size();
  }
  if (raw_count != 474336 || reduced_count != 238632)
    throw "Incorrect local relation";
  return table;
}
int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  unsigned period = std::stoul(argv[1]);
  Index cap = std::stoul(argv[2]);
  if (period < 1 || period > 12)
    return 2;
  auto table = complete_columns();
  auto canonical = [period](Wide value) {
    Index parts[12];
    for (unsigned j = 0; j < period; ++j)
      parts[j] = Index((value >> (10 * j)) & 1023);
    Wide best = value;
    Index rotation = 0;
    for (unsigned shift = 1; shift < period; ++shift) {
      Wide candidate = 0;
      for (unsigned j = 0; j < period; ++j)
        candidate |= Wide(parts[(j + shift) % period]) << (10 * j);
      if (candidate < best) {
        best = candidate;
        rotation = shift;
      }
    }
    return std::make_pair(best, rotation);
  };
  Wide root = 0;
  for (unsigned j = 0; j < period; ++j)
    root |= Wide(83) << (10 * j);
  std::vector<Wide> vertices{root};
  std::unordered_map<Wide, Index, WideHash> number{{root, 0}};
  std::vector<Index> pending{0};
  std::vector<Edge> edges;
  struct Partial {
    Index symbol;
    Wide target, word;
  };
  while (!pending.empty()) {
    Index source = pending.back();
    pending.pop_back();
    Wide row = vertices[source];
    for (int first = 242; first >= 0; --first) {
      std::vector<Partial> frontier{{Index(first), 0, 0}};
      for (unsigned phase = 0; phase < period && !frontier.empty(); ++phase) {
        Index q = Index((row >> (10 * phase)) & 1023);
        std::vector<Partial> following;
        for (const auto &path : frontier)
          for (auto column : table[243 * q + path.symbol])
            following.push_back(
                {column.output,
                 path.target | Wide(column.target) << (10 * phase),
                 path.word | Wide(path.symbol) << (8 * phase)});
        frontier.swap(following);
      }
      for (auto path : frontier)
        if (path.symbol == Index(first)) {
          auto normalized = canonical(path.target);
          auto inserted = number.emplace(normalized.first, vertices.size());
          if (inserted.second) {
            vertices.push_back(normalized.first);
            pending.push_back(inserted.first->second);
          }
          edges.push_back(
              {source, inserted.first->second, path.word, normalized.second});
        }
    }
    if (vertices.size() > cap) {
      std::cout << "status=cap\n";
      return 3;
    }
  }
  Index n = vertices.size(), m = edges.size();
  std::vector<Index> offsets(n + 1);
  for (auto edge : edges)
    ++offsets[edge.source + 1];
  for (Index i = 1; i <= n; ++i)
    offsets[i] += offsets[i - 1];
  auto cursor = offsets;
  std::vector<Index> targets(m), rank(n);
  for (auto edge : edges)
    targets[cursor[edge.source]++] = edge.target;
  std::vector<unsigned char> color(n);
  struct Frame {
    Index vertex, next, maximum;
    bool infinite;
  };
  std::vector<Frame> stack;
  for (Index seed = n; seed-- > 0;)
    if (!color[seed]) {
      color[seed] = 1;
      stack.push_back({seed, offsets[seed], 0, false});
      while (!stack.empty()) {
        Frame &top = stack.back();
        Index u = top.vertex;
        if (top.next == offsets[u + 1]) {
          rank[u] = top.infinite                   ? LIVE
                    : offsets[u] == offsets[u + 1] ? 0
                                                   : top.maximum + 1;
          color[u] = 2;
          stack.pop_back();
          if (!stack.empty()) {
            if (rank[u] == LIVE)
              stack.back().infinite = true;
            else
              stack.back().maximum = std::max(stack.back().maximum, rank[u]);
          }
          continue;
        }
        Index v = targets[top.next++];
        if (!color[v]) {
          color[v] = 1;
          stack.push_back({v, offsets[v], 0, false});
        } else if (color[v] == 1 || rank[v] == LIVE)
          top.infinite = true;
        else
          top.maximum = std::max(top.maximum, rank[v]);
      }
    }
  std::vector<Index> order(n), rename(n);
  std::iota(order.begin(), order.end(), 0);
  std::sort(order.begin(), order.end(),
            [&](Index a, Index b) { return vertices[a] < vertices[b]; });
  for (Index i = 0; i < n; ++i)
    rename[order[i]] = i;
  for (auto &edge : edges) {
    edge.source = rename[edge.source];
    edge.target = rename[edge.target];
  }
  std::sort(edges.begin(), edges.end(), [](const Edge &a, const Edge &b) {
    return std::tie(a.source, a.target, a.word, a.rotation) <
           std::tie(b.source, b.target, b.word, b.rotation);
  });
  std::ofstream output(argv[3], std::ios::binary);
  output.write("B122NT1\0", 8);
  for (Index field : {Index(period), n, m, rename[0]})
    write_integer(output, field, 4);
  for (Index index : order) {
    write_integer(output, vertices[index], 16);
    write_integer(output, rank[index], 4);
  }
  for (auto edge : edges) {
    write_integer(output, edge.source, 4);
    write_integer(output, edge.target, 4);
    write_integer(output, edge.word, 16);
    write_integer(output, edge.rotation, 4);
  }
  if (!output)
    return 4;
  std::cout << "status=complete period=" << period << " vertices=" << n
            << " edges=" << m << "\n";
}
