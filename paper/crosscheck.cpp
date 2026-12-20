// Independent check via prefix LCS ranks. Compare the actual trace by state,
// not just total cost. No calls to check.cpp or to the Lean development.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error This verifier requires assertions
#endif

namespace {
constexpr int cap = 10;
using Word = std::string;
struct Trace {
    int length = 0;
    std::array<int, 2*cap+1> row{};
    // A successful (x,y) belongs to layer x+y-2*H[x][y]. Pack the row x
    // by diagonal and layer in a bitset, preserving individual cells.
    std::array<std::array<unsigned, 2*cap+1>, 2*cap+1> cells{};
    void record(int d, int k, int x) {
        assert(0 < x && x <= cap && 0 <= d && d <= 2*cap && -cap <= k && k <= cap);
        unsigned &mask = cells[d][k+cap];
        assert((mask & (1u << x)) == 0);
        mask |= 1u << x;
        ++row[d];
    }
};

Trace prefix(const Word &a, const Word &b) {
    const int n = a.size(), m = b.size();
    int h[cap+1][cap+1]{};
    for (int x = 1; x <= n; ++x)
        for (int y = 1; y <= m; ++y)
            h[x][y] = std::max({h[x-1][y], h[x][y-1],
                               h[x-1][y-1] + (a[x-1] == b[y-1])});
    Trace out;
    out.length = n+m-2*h[n][m];
    for (int x = 1; x <= n; ++x)
        for (int y = 1; y <= m; ++y) {
            if (h[x][y] <= std::max(h[x-1][y],h[x][y-1])) continue;
            int layer = x+y-2*h[x][y], k = x-y;
            if (layer < out.length || (layer == out.length && k <= n-m))
                out.record(layer,k,x);
        }
    return out;
}

Trace diagonal(const Word &a, const Word &b) {
    const int n = a.size(), m = b.size();
    Trace out;
    int v[4*cap+5]{};
    auto *p = v+2*cap+2;
    for (int d = 0; d <= n+m; ++d) {
        for (int k = -d; k <= d; k += 2) {
            int x = k == -d || (k != d && p[k-1] < p[k+1]) ? p[k+1] : p[k-1]+1;
            int y = x-k;
            while (x < n && y < m && a[x] == b[y]) {
                ++x;
                ++y;
                out.record(d,k,x);
            }
            p[k] = x;
            if (x >= n && y >= m) {
                out.length = d;
                return out;
            }
        }
    }
    std::abort();
}
} // namespace

int main() {
    std::vector<Word> words{""};
    for (std::size_t i = 0; words[i].size() < cap; ++i) {
        const auto w = words[i];
        words.push_back(w+'0');
        words.push_back(w+'1');
    }
    std::uint64_t samples = 0, successes = 0;
    for (const auto &a : words) for (const auto &b : words) {
        auto reference = prefix(a,b);
        auto measured = diagonal(a,b);
        assert(measured.length == reference.length);
        assert(measured.cells == reference.cells);
        for (int count : reference.row) successes += count;
        ++samples;
    }
    std::cout << samples << " ordered binary pairs, lengths 0 through " << cap << "\n"
              << successes << " successful comparisons agreed by layer, diagonal and cell.\n";
}
