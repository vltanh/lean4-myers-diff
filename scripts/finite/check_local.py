"""Exact finite checks of the layer-two law and the worked example. Python 3."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


def extension(a, b):
    # Direct diagonal scans. Match counts include no edits.
    def scan(x, y):
        start = x
        while x < len(a) and y < len(b) and a[x] == b[y]:
            x += 1
            y += 1
        return x - start

    h = scan(0, 0)
    r = scan(h + 1, h)
    left = scan(h, h + 1)
    c = h + 1 + max(r, left)
    return scan(c, c)


def probability(s, n, t):
    # Tail for n+3 and n independent uniform letters.
    p = Q(1, s)
    ans = Q(0)
    for h in range(n - t):
        z = p ** (n - h - t)
        ans += p**h * (1 - p) * p**t * ((1 - z) ** 2 - (1 - z * z) / Q(s * s - 1))
    return ans


total = 0
for s, k in [(2, 8), (3, 5), (4, 3), (5, 3)]:
    trials = 0
    for n in range(k + 1):
        m = n + 3
        sample = s ** (n + m)
        freq = Counter(extension(x[:m], x[m:]) for x in product(range(s), repeat=m + n))
        assert sum(freq.values()) == sample
        for t in range(1, n + 2):
            measured = Q(sum(v for x, v in freq.items() if x >= t), sample)
            assert measured == probability(s, n, t)
        trials += sample
    total += trials
    print("alphabet", s, "length parameter 0 through", k, "pairs", trials)
print("Total pairs checked for the uniform tail:", total)

# Count the example using a complete triangle. Test the partition and the labels.
a, b = "100100100100", "10100011010"
F = {}
S = {}
stop = None
for t in range(6):
    for i in range(t + 1):
        j = t - i
        u = max(F.get((i - 1, j), 0), F.get((i, j - 1), 0))
        f = u
        while f + i < len(a) and f + j < len(b) and a[f + i] == b[f + j]:
            f += 1
        F[i, j] = f
        S[i, j] = f - u
        if stop is None and f + i >= len(a) and f + j >= len(b):
            stop = (i, j, sum(S.values()))
assert stop == (3, 2, 17)
path = [(0, 0), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)]
assert [F[c] for c in path] == [2, 5, 6, 7, 9, 9]
assert sum(S[c] for c in path) == 9
assert sum(S.values()) == 17
print("Worked example, (i,j,successes) at stop:", stop)
for t, (i, j) in enumerate(path[:-1]):
    row = path[t + 1][0] > i
    cells = [(i, j + k) if row else (i + k, j) for k in range(1, 6 - t)]
    v = sum(S[c] for c in cells)
    w = F[cells[-1]] - F[i, j]
    assert (v, w) == [(4, 4), (2, 2), (1, 2), (1, 1), (0, 0)][t]
    print("list", t, "states", cells, "sum", v, "bound", w)
for i in range(6):
    print(" ".join(str(F[i, j]) + "/" + str(S[i, j]) for j in range(6 - i)))
print("All checks passed.")
