// Stationary word counts and spectra of the finite overlap matrices for
// actual input digits. All entropy calculations here are diagnostics.
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using Index = std::vector<int>;
using Supports = std::vector<Index>;
using Graph = std::vector<std::vector<std::pair<int,int>>>;
using Values = std::vector<double>;
using Matrix = std::vector<Values>;

void require(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

Supports read(int n, int size) {
    require(size > 0, "empty support collection");
    Supports data(size);
    for (auto& s : data) {
        int k;
        require(bool(std::cin >> k) && k > 0 && k <= n, "support size");
        s.resize(k);
        for (int& i : s) require(bool(std::cin >> i) && 0 <= i && i < n, "support entry");
    }
    return data;
}

Supports transitions(const Graph& g, const Supports& sets) {
    std::map<Index, int> lookup;
    for (const auto& s : sets)
        require(lookup.emplace(s, lookup.size()).second, "repeated support");
    Supports out;
    for (const auto& s : sets) {
        std::map<int, Index> dest;
        for (int i : s) for (auto [j, label] : g[i]) dest[label].push_back(j);
        out.emplace_back();
        for (auto& [label, targets] : dest) {
            std::sort(targets.begin(), targets.end());
            out.back().push_back(lookup.at(targets));
        }
    }
    return out;
}

Values frequencies(const Supports& graph) {
    Values x(graph.size(), 1), y(graph.size());
    for (int step = 0; step < 50000; ++step) {
        std::fill(y.begin(), y.end(), 0);
        for (size_t i = 0; i < x.size(); ++i)
            for (int j : graph[i]) y[j] += x[i];
        if (step%25 == 24) {
            double low = 1.e12, high = 0;
            for (size_t i = 0; i < x.size(); ++i) {
                double r = y[i]/x[i];
                low = std::min(low, r);
                high = std::max(high, r);
            }
            if (low > 0 && high-low < 1.e-12*high) return x;
        }
        double top = *std::max_element(y.begin(), y.end());
        for (double& v : y) v /= top;
        x.swap(y);
    }
    throw std::runtime_error("nonconvergent support iteration");
}

double dot(const Values& a, const Values& b) {
    return std::inner_product(a.begin(), a.end(), b.begin(), 0.0);
}

// Cyclic Jacobi rotations on a single connected component, with a
// normalized Gram matrix. Small components often consist of just one star.
Values spectrum(const Matrix& a) {
    const int n = int(a.size());
    if (n == 1) return {1};
    Matrix gram(n, Values(n));
    for (int i = 0; i < n; ++i) for (int j = 0; j <= i; ++j)
        gram[i][j] = gram[j][i] = dot(a[i], a[j]);
    for (int sweep = 0; sweep < 100; ++sweep) {
        double maximum = 0;
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
            double b = gram[i][j];
            maximum = std::max(maximum, std::abs(b));
            if (std::abs(b) < 1.e-17) continue;
            double t = (gram[j][j]-gram[i][i])/(2*b);
            t = std::copysign(1.0/(std::abs(t)+std::hypot(1.0, t)), t);
            double c = 1/std::sqrt(1+t*t), s = c*t;
            for (int k = 0; k < n; ++k) if (k != i && k != j) {
                double x = gram[k][i], y = gram[k][j];
                gram[k][i] = gram[i][k] = c*x-s*y;
                gram[k][j] = gram[j][k] = s*x+c*y;
            }
            gram[i][i] -= t*b;
            gram[j][j] += t*b;
            gram[i][j] = gram[j][i] = 0;
        }
        if (maximum < 1.e-15) {
            Values x;
            for (int i = 0; i < n; ++i) {
                require(gram[i][i] >= -1.e-13, "negative eigenvalue");
                x.push_back(std::max(0., gram[i][i]));
            }
            std::sort(x.rbegin(), x.rend());
            return x;
        }
    }
    throw std::runtime_error("Jacobi iteration");
}

void print(char key, const Values& v) {
    std::cout << key;
    for (double x : v) std::cout << ' ' << x;
    std::cout << '\n';
}

void run() {
    int n, e;
    require(bool(std::cin >> n >> e) && n > 0 && e >= n, "graph header");
    Graph g(n), reverse(n);
    for (int t = 0; t < e; ++t) {
        int i, j, a;
        require(bool(std::cin >> i >> j >> a) && 0 <= i && i < n && 0 <= j && j < n, "arc");
        g[i].emplace_back(j,a);
        reverse[j].emplace_back(i,a);
    }
    int h, w;
    require(bool(std::cin >> h >> w), "dimensions");
    auto left = read(n, h), right = read(n, w);
    std::string extra;
    require(!(std::cin >> extra), "trailing data");
    Values a = frequencies(transitions(g, left));
    Values b = frequencies(transitions(reverse, right));
    print('L', a);
    print('R', b);
    Supports incidence(n), adj(h), back(w);
    for (int j = 0; j < w; ++j) for (int v : right[j]) incidence[v].push_back(j);
    for (int i = 0; i < h; ++i) for (int v : left[i]) for (int j : incidence[v]) {
        adj[i].push_back(j);
        back[j].push_back(i);
    }
    Index seen(h), index(w, -1);
    for (int start = 0; start < h; ++start) if (!seen[start]) {
        Index rows{start}, cols;
        seen[start] = 1;
        double mass = 0;
        for (size_t t = 0; t < rows.size(); ++t) {
            int i = rows[t];
            for (int j : adj[i]) {
                mass += a[i]*b[j];
                if (index[j] >= 0) continue;
                index[j] = int(cols.size());
                cols.push_back(j);
                for (int k : back[j]) if (!seen[k]) {
                    seen[k] = 1;
                    rows.push_back(k);
                }
            }
        }
        require(!cols.empty() && mass > 0, "empty component");
        bool flip = rows.size() > cols.size();
        Matrix p(std::min(rows.size(), cols.size()), Values(std::max(rows.size(), cols.size())));
        for (size_t u = 0; u < rows.size(); ++u) {
            int i = rows[u];
            for (int j : adj[i]) {
                int v = index[j];
                double& entry = flip ? p[v][u] : p[u][v];
                require(entry == 0, "multiple intersections");
                entry = std::sqrt(a[i]*b[j]/mass);
            }
        }
        print('S', spectrum(p));
    }
    require(std::count(index.begin(), index.end(), -1) == 0, "zero column");
}
} // namespace

int main() {
    try {
        std::ios::sync_with_stdio(false);
        std::cout << std::setprecision(17);
        run();
    } catch (const std::exception& ex) {
        std::cerr << ex.what() << '\n';
        return 1;
    }
}
