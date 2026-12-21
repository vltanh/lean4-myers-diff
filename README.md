# The expected running time of Myers's difference algorithm in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-myers-diff/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-myers-diff/actions/workflows/lean.yml?query=branch%3Amain)

How many matches does Myers's search examine on paths it discards? Suppose each next letter of the first word has conditional probability at most $\alpha<1$ given its prefix. The second word can depend on the entire first word. For fixed lengths $N,M$ and actual insertion-deletion distance $D$, the expected work is

$$
\mathbb E[W]=\Theta_\alpha\!\left(1+N+M+\mathbb E[D^2]\right).
$$

The geometric prediction in [Myers's 1986 analysis, p. 260](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2013summer/818myers-1986-difference-algorithm.pdf#page=10) can overestimate or underestimate the mean for an individual scan. The bound on total work follows by comparing the search with an optimal alignment.

[Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source](docs/paper/) · [Result map](docs/results.md) · [Prior work](docs/prior-work.md)

![Triangle of scan lengths for the worked example, with an optimal path in dark teal and the other rows and columns outlined.](docs/figures/triangle.svg)

*In [Example 5.2](docs/paper/sections/deterministic.tex), the words `100100100100` and `10100011010` have a longest common subsequence of length 9. The search makes 17 successful comparisons. Each cell gives the length of one scan.*

## Definitions

The [unpruned loop in Figure 2](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2013summer/818myers-1986-difference-algorithm.pdf#page=7) visits states $(i,j)$ in increasing order of $i+j$, then of $i$. The budgets are $i$ deletions and $j$ insertions. The state extends the better predecessor by matching consecutive equal letters. This run is a *snake*.

Write $L$ for the longest common subsequence length, $D=N+M-2L$ and $S$ for the sum of the snake lengths through the stopping state. Work charges one unit per state and one per successful comparison. Thus

$$
W=\frac{D(D+1)}2+N-L+1+S.
$$

An [ordered self-matching](Myers/Defs.lean) pairs equal letters in an interval using increasing lists of positions. A position may appear in both lists but cannot pair with itself. Write $H_A(h)$ for the greatest interval width in $A$ allowing at most $h$ omissions from each list.

## Results

The [Challenge](Palomar/Challenge.lean) states the results below in the namespace `MyersChallenge`. The [Solution](Palomar/Solution.lean) proves them from the [library](Myers.lean).

| Declaration | Statement |
| --- | --- |
| `greedy`, `stopping` | Each scan is maximal. The stopping state is $(N-L,M-L)$ and the state count includes the visited prefix of the last layer. |
| `uniqueComparison` | A successful pair of positions determines its state and match rank uniquely. |
| `unaryWork` | For unary words only the initial run succeeds. Lengths $n,2n$ give $n(n+1)/2+1$ visited states. |
| `triangle` | Completing the last layer gives $L\le S\le S^+\le L+D\min\{H_A(2D),H_B(2D)\}$. |
| `simultaneous`, `highProbability` | With probability at least $1-(N+2)^{-k}$ over $A$, every finite $B$ satisfies $S-L\le C_{\alpha,k}(D^2+D\log(N+2))$. The exponential tail is explicit. |
| `expectedWork`, `productWork` | Two-sided expected work bounds hold for a discrete joint law with a conditional atom cap, and in particular for independent letters in $A$ and a fixed-length function $B(A)$. |
| `moments` | At $N=M=m^2$ a mixture gives $\mathbb E[D]=2m$, $\mathbb E[D^2]=4m^3$ and $\mathbb E[W]\ge m^3$. |
| `visited` | Both counterexample scans precede the stopping layer for every possible input in their experiments. |
| `biasedExcess` | After uniform deletion of two sites from bits of bias $3/4$, the mean off-alignment count at $(1,0)$ exceeds $1.7489$ for $n\ge256$. The prediction is $5/3$. |
| `fairDeficit` | For independent fair words of lengths $n+3,n$ with $n\ge2$, the mean at $(1,1)$ is at most $7/8$. The prediction is $1$. |
| `conditionedRatio` | For independent words conditioned on $L=n$ at lengths $n+1,n$, the ratio of mean excess to $3p/(1-p)$ is unbounded as the letter law varies. |

The [result map](docs/results.md) covers every numbered result. The manuscript gives exact limiting means of $7/3$ and $2/3$, the sparse planting extension, a moment comparison for planted edits, a runtime theorem conditional on exact LCS length, and sharpness results. These claims are outside the Lean proofs.

## Proof outline

At a corner of the search triangle, an optimal alignment determines which row or column to remove. Its scan lengths telescope. If the total is large, comparing the last state with the optimum produces a long ordered self-matching. Revealing the later endpoint of each pair bounds the probability of a fixed matching. Summing over possible matches gives a single exceptional event depending only on $A$.

| Step | Lean |
| --- | --- |
| Derive greedy scans and compare paths | [Basic](Myers/Basic.lean), [Matching](Myers/Matching.lean), [Search](Myers/Search.lean) |
| Bound the exceptional probability and expected work | [Probability](Myers/Probability.lean), [Theorem](Myers/Theorem.lean), [Results](Myers/Results.lean) |
| Construct the product experiments | [Examples](Myers/Examples.lean), [Biased](Myers/Biased.lean), [Fair](Myers/Fair.lean), [Uniform](Myers/Uniform.lean), [Product](Myers/Product.lean) |
| Separate the moments and analyze conditioning | [Mixture](Myers/Mixture.lean), [Columns](Myers/Columns.lean), [Deletion](Myers/Deletion.lean), [Conditional](Myers/Conditional.lean) |

The Lean proofs use recursive removal of rows and columns, weighted subset sums and an explicit exceptional threshold. [Comparison with the manuscript's arguments](docs/results.md#proofs-and-representations)

## Prior work

[Miller and Myers (1985)](https://doi.org/10.1002/spe.4380151102) stated the expected order. [Myers (1986)](https://doi.org/10.1007/BF01840446) gave the geometric calculation. [Landau, Myers and Schmidt (1998), p. 563](https://doi.org/10.1137/S0097539794264810) explicitly allowed an adversarial second string. The simultaneous probability bound here covers all finite second words under a conditional bound on the first word's letters. [Literature and formal precedents](docs/prior-work.md)

## Verification

Lean and Mathlib are pinned to `v4.37.1`. Run from the repository root on Linux with Elan and bubblewrap. [Verification guide](docs/verification.md)

```sh
lake exe cache get
lake build
bash scripts/check.sh
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
Myers/    search, self-matchings, probability estimates and counterexamples
Palomar/  Challenge, Solution, Comparator configuration and metadata
docs/     manuscript, figure, results, prior work and verification guide
scripts/  axiom audit, consistency checks and finite experiments
```

[Library entry point](Myers.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
