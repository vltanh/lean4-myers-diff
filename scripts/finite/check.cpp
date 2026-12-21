// C++17. Exhaustive checks for the analysis of Myers's Figure 2.
// Compile without NDEBUG. No external dependencies.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int MAXL = 14;
struct Word {
  string s;
  int H[4 * MAXL + 2]{};
  explicit Word(string z) : s(z) {
    int g[MAXL + 1][MAXL + 1] = {};
    for (int start = 0; start < (int)s.size(); ++start) {
      for (int w = 1; w + start <= (int)s.size(); ++w) {
        int x = start + w - 1;
        for (int i = 1; i <= w; i++) {
          int y = start + i - 1;
          int v = max(g[w - 1][i], g[w][i - 1]);
          if (i != w && s[x] == s[y])
            v = max(v, 1 + g[w - 1][i - 1]);
          g[w][i] = g[i][w] = v;
        }
        H[w - g[w][w]] = max(H[w - g[w][w]], w);
      }
    }
    for (int i = 1; i <= 4 * MAXL; i++)
      H[i] = max(H[i], H[i - 1]);
  }
};
struct Counts {
  long long matches, states;
  int d;
};
Counts figure2(const string &a, const string &b) {
  int n = a.size(), m = b.size();
  vector<int> space(2 * (n + m) + 5);
  int *v = space.data() + n + m + 2;
  long long states = 0, succ = 0;
  for (int d = 0; d <= n + m; d++)
    for (int k = -d; k <= d; k += 2) {
      ++states;
      int x = k == -d || (k != d && v[k - 1] < v[k + 1]) ? v[k + 1] : v[k - 1] + 1;
      int y = x - k;
      while (x < n && y < m && a[x] == b[y]) {
        ++x;
        ++y;
        ++succ;
      }
      v[k] = x;
      if (x >= n && y >= m)
        return {succ, states, d};
    }
  abort();
}
int check(const Word &A, const Word &B) {
  const auto &a = A.s, &b = B.s;
  int n = a.size(), m = b.size(), g[MAXL + 1][MAXL + 1];
  for (int x = n; x >= 0; x--)
    for (int y = m; y >= 0; y--)
      g[x][y] = (x == n || y == m)
                    ? 0
                    : (a[x] == b[y] ? 1 + g[x + 1][y + 1] : max(g[x + 1][y], g[x][y + 1]));
  int L = g[0][0], D = n + m - 2 * L, H = min(A.H[2 * D], B.H[2 * D]);
  auto result = figure2(a, b);
  assert(result.d == D);
  assert(L <= result.matches && result.matches <= L + D * H);
  assert(result.states == 1LL * D * (D + 1) / 2 + n - L + 1);
  // Independent suffix DP gives an optimal script, postponing matches
  // in ties to test that the proof does not need the greedy traceback.
  int ai[2 * MAXL + 1]{}, bj[2 * MAXL + 1]{}, l[2 * MAXL + 1]{};
  int x = 0, y = 0, t = 0;
  while (x < n || y < m) {
    if (x < n && g[x + 1][y] == g[x][y])
      ++x;
    else if (y < m && g[x][y + 1] == g[x][y])
      ++y;
    else {
      assert(a[x] == b[y]);
      ++x;
      ++y;
      ++l[t];
      continue;
    }
    ++t;
    l[t] = l[t - 1];
    ai[t] = x - l[t];
    bj[t] = y - l[t];
  }
  assert(t == D && l[t] == L);
  int F[2 * MAXL + 1][2 * MAXL + 1], ray[2 * MAXL + 1]{};
  int all = 0, spine = 0;
  for (int d = 0; d <= D; d++)
    for (int i = 0; i <= d; i++) {
      int j = d - i;
      int start = max(i ? F[i - 1][j] : 0, j ? F[i][j - 1] : 0), f = start;
      while (i + f < n && j + f < m && a[i + f] == b[j + f])
        ++f;
      F[i][j] = f;
      all += f - start;
      int p = d;
      while (ai[p] > i || bj[p] > j)
        --p;
      assert(f >= l[p]);
      if (p == d) {
        spine += f - start;
        continue;
      }
      assert(f - l[p] <= H);
      if (ai[p + 1] > ai[p])
        assert(i == ai[p] && j > bj[p]);
      else
        assert(j == bj[p] && i > ai[p]);
      ray[p] += f - start;
      assert(ray[p] <= H);
    }
  assert(spine <= L && result.matches <= all && all <= L + D * H);
  return all - L;
}
int main(int argc, char **argv) {
#ifdef NDEBUG
#error Assertions must be enabled
#endif
  int K = argc < 2 ? 9 : atoi(argv[1]);
  assert(0 <= K && K <= MAXL);
  vector<Word> w;
  for (int n = 0; n <= K; n++)
    for (int mask = 0; mask < (1 << n); mask++) {
      string s;
      for (int i = 0; i < n; i++)
        s += char('0' + ((mask >> i) & 1));
      w.emplace_back(s);
    }
  int maxextra = 0;
  for (const auto &a : w)
    for (const auto &b : w)
      maxextra = max(maxextra, check(a, b));
  cout << "Ordered binary pairs, lengths 0 through " << K << ": " << w.size() * w.size()
       << "\nMaximum excess, completed triangle: " << maxextra << "\n";
  int examples = 0;
  for (int d = 1; d <= 120; d++)
    for (int h : {d + 1, 2 * d + 3, 5 * d + 7}) {
      string b;
      for (int i = 0; i < h; i++)
        b += "01";
      string a = string(d, '0') + b;
      auto u = figure2(a, b);
      assert(u.d == d && u.matches == 1LL * (d + 1) * (2 * h - d));
      for (auto prefix : {"", "1001"})
        for (auto suffix : {"", "001101", "10101010"}) {
          auto v = figure2(prefix + a + suffix, prefix + b + suffix);
          assert(v.d == d &&
                 v.matches >= int((prefix + b + suffix).size()) + d * (2 * h - d - 1));
          ++examples;
        }
      auto unary = figure2(string(d, '0'), string(2 * d, '0'));
      assert(unary.states == 1LL * d * (d + 1) / 2 + 1 && unary.matches == d);
    }
  cout << "Embedded periodic examples: " << examples << "\nAll assertions passed.\n";
}
