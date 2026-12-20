# On the expected running time of Myers's difference algorithm

[Read the manuscript](paper/myers_ams.pdf) · [LaTeX source](paper/myers_ams.tex) · [Build and verification guide](paper/README.md)

Myers's 1986 analysis of the difference algorithm assigns a geometric distribution to the number of matches outside a planted alignment in one extension. The manuscript gives counterexamples in both directions. For biased binary letters the limiting mean can be 7/3 instead of 5/3. For fair bits it can be 2/3 instead of 1.

The overall expected-time bound survives. The paper proves it by partitioning the search along an optimal edit script. With high probability over the first input, the bound holds simultaneously for every second input, even one chosen after seeing the first.

The analysis concerns the unpruned search in Figure 2 of [Myers (1986)](https://doi.org/10.1007/BF01840446), with unit-cost insertions and deletions. The exact averaged bound on the number of matches outside the planted alignment remains open.

## Reproduce the results

From the repository root, run the finite checks with Python 3.8 or later, a C++17 compiler, Make and `diff`.

```sh
make -C paper verify
```

To rebuild the included PDF from source with TeX Live, run

```sh
make -C paper -B all
```

The [verification guide](paper/README.md) describes each program and its reference output. The manuscript contains the mathematical proofs. The code checks finite examples and enumerations. This revision contains no Lean formalization.
