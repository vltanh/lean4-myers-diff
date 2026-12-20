# On the expected running time of Myers's difference algorithm

[Read the manuscript](paper/myers_ams.pdf) · [LaTeX source](paper/myers_ams.tex) · [Lean proof guide](VERIFICATION.md) · [Paper and finite checks](paper/README.md)

Myers's 1986 analysis of the difference algorithm assigns a geometric distribution to the number of matches outside a planted alignment in one extension. The manuscript gives counterexamples in both directions. For biased binary letters the limiting mean can be 7/3 instead of 5/3. For fair bits it can be 2/3 instead of 1.

The overall expected-time bound survives. The paper proves it by partitioning the search along an optimal edit script. With high probability over the first input, the bound holds simultaneously for every second input, even one chosen after seeing the first.

The analysis concerns the unpruned search in Figure 2 of [Myers (1986)](https://doi.org/10.1007/BF01840446), with unit-cost insertions and deletions. The exact averaged bound on the number of matches outside the planted alignment remains open.

## Lean 4 proofs

The formalization proves the expected work bound for fixed lengths and an arbitrary second word on the same probability space. The first word has a uniform upper bound below one on each conditional letter probability given its past. Write $D$ for the actual insertion-deletion distance. The expected work is

$$
\Theta(1+N+M+\mathbb E[D^2]).
$$

Lean verifies both discrepancies on explicit finite product distributions. With two uniform deletions from $n$ biased bits, the mean exceeds $1.7489$ for every $n\ge256$. For independent fair words of lengths $n+3,n$, the mean of the central extension is at most $7/8$ for every $n\ge2$. The exact limits above remain handwritten.

The [proof guide](VERIFICATION.md) maps the results to Lean declarations, explains the independent derivation and records the scope of verification. It also covers the distinction between the two distance moments and the separate counterexample for words conditioned on an exact LCS length.

With Elan installed, use the pinned Lean and Mathlib releases. The first command downloads precompiled dependencies. The second builds the proofs, checks their axioms and runs all four finite verification programs.

```sh
lake exe cache get
./verify.sh
```

To check only the Lean development, run `lake build` followed by `lake env lean Audit.lean`.

## Paper and finite checks

From the repository root, run the finite checks with Python 3.8 or later, a C++17 compiler, Make and `diff`.

```sh
make -C paper verify
```

To rebuild the included PDF from source with TeX Live, run

```sh
make -C paper -B all
```

The [verification guide](paper/README.md) describes each program and its reference output. The Lean proofs do not depend on the Python or C++ results.
