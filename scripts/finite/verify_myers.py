"""Exact finite lower bound in Example 4.2, plus small exhaustive checks."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def m(t):
    return F(3, 4) ** t + F(1, 4) ** t


bound = F(comb(237, 2), comb(256, 2)) * (1 - m(12)) * sum(m(t + 1) for t in range(1, 9))
assert bound > F(17489, 10000) > F(5, 3)
print("Finite lower bound", bound, float(bound))

for n in range(3, 11):
    trials = 0
    for i, j in combinations(range(n), 2):
        pairs = [h for h in range(n) if h != i and h != j]
        for a in product(range(2), repeat=n):
            b = [a[h] for h in pairs]
            h = 0
            while h < len(b) and a[h] == b[h]:
                h += 1
            x, y = h + 1, h
            off = 0
            while x < n and y < len(b) and a[x] == b[y]:
                off += pairs[y] != x
                x += 1
                y += 1
            if len(set(a[i:j])) > 1:
                assert h < j - 1
                run = 0
                while j + run + 1 < n and a[j + run] == a[j + run + 1]:
                    run += 1
                assert run == off
            trials += 1
    print(n, trials, "word/deletion pairs verified")
