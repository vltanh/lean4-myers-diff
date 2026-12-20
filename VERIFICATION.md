# Proof review and Lean coverage

The object of study is the basic, unpruned insertion-deletion search in Figure 2 of [Myers (1986)](https://doi.org/10.1007/BF01840446). The [manuscript](paper/myers_ams.pdf) supplies the numbering below. The formal development uses Lean 4.24.0 and the corresponding Mathlib tag, with the dependency commits pinned in [lake-manifest.json](lake-manifest.json).

## Main result

Let $A$ and $B$ have fixed lengths $N$ and $M$. Write $L$ for the maximum number of matched pairs, $D=N+M-2L$ and $S$ for the total number of successful comparisons up to the actual stopping state. The unit cost $W$ counts one unit per visited state and one per success. Each state has at most one failing comparison. This accounts for the running time up to constant factors under unit-cost letter comparison.

In [Theorem.lean](Myers/Theorem.lean), **Myers.strengthened** proves the following inequalities, where $H=1+N+M+\mathbb E[D^2]$.

$$
\frac H4 \le \mathbb E[W]\le (K+1)H.
$$

The constant depends only on a bound $\alpha<1$ for each conditional letter probability in the first word. Put $a=\sqrt\alpha$, $b=(1-a)/2$, $c=-\log(a+b)$ and $r=-\log b$. One valid value is $K=6+(130+4r)/c$. The variable called `p` in the source-condition theorems denotes $\alpha$. The collision probability in the examples is a different parameter.

The probability space is an arbitrary discrete law with nonnegative mass summing to one. The condition `AtomCap` states the prefix inequalities after multiplying through by the prefix probability. This also covers zero-mass prefixes. Both words are functions of the same outcome. Only the first word has a distributional restriction. The proof never conditions on the observed $D$.

[Results.lean](Myers/Results.lean) proves **Myers.high_probability**. Outside an event of probability at most $(N+2)^{-k}$, the following bound holds at once for **every** finite second word, with arbitrary length. Here $k$ can be any nonnegative real number.

$$
S\le L+D\,\frac{(k+2)\log(N+2)+4rD}{c}.
$$

The general threshold theorem `one_random_input` accepts every nonnegative real threshold. The lower bound $L\le S$ holds deterministically by `trace_lower`. [Product.lean](Myers/Product.lean) constructs independent finite-alphabet inputs and proves `product_bound` for any second-word function of the first.

## What the kernel checks

All identifiers in the table live under `Myers`. [Audit.lean](Audit.lean) prints the axiom dependencies of the main statements. [verify.sh](verify.sh) checks those reports against `propext`, `Classical.choice` and `Quot.sound`, then runs the separate executable checks.

| Paper | Lean declarations | Scope |
|---|---|---|
| Lemma 3.1 | [greedy_hit, greedy_end, stop](Myers/Basic.lean), [state_count](Myers/Results.lean) | Exact start, consecutive matches, termination and number of visited states |
| Remark 3.2 | [unary_count](Myers/Examples.lean), [unary_quadratic](Myers/Results.lean) | For lengths $n,2n$, the loop visits $n(n+1)/2+1$ states and $2W\ge n^2$ |
| Theorem 4.1 and Example 4.2 | [two_deletions](Myers/Examples.lean), [biased_counterexample](Myers/Biased.lean), [actual_biased](Myers/Product.lean), [excess_over_geometric](Myers/Results.lean) | For every $n\ge256$, the calculation averages over all pairs of deletion sites for $n$ independent bits of bias $3/4$. The mean exceeds $1.7489>5/3$ |
| Theorem 4.3 | [tie](Myers/Examples.lean), [win_step](Myers/Fair.lean), [fair_counterexample](Myers/Uniform.lean), [actual_fair](Myers/Product.lean), [deficit_from_geometric](Myers/Results.lean) | For independent fair words of lengths $n+3,n$ with $n\ge2$, the mean of the central extension is at most $7/8<1$. This suffices even as $n$ grows |
| Theorem 5.1 | [shared, compare_paths](Myers/Matching.lean), [triangle_bound, search_bound, trace_lower](Myers/Search.lean) | The one-sided deterministic inequality using the first word, including the comparison with the completed triangle |
| Lemma 6.1 and Theorem 1.1 | [AtomCap.source, pair_bound, Rate.tail](Myers/Probability.lean), [strengthened](Myers/Theorem.lean), [high_probability](Myers/Results.lean) | Conditional source, simultaneous upper tail and two-sided expected work in terms of $\mathbb E[D^2]$ |
| Section 6.1, opening example | [Mixture.separation](Myers/Mixture.lean) | With $N=M=m^2$, a random choice between an exact copy and a disjoint word gives $\mathbb E[D]=2m$, $\mathbb E[D^2]=4m^3$ and $\mathbb E[W]\ge m^3$ |
| Proposition 7.2 | [independent](Myers/Columns.lean), [extra, full_upper, event_prob](Myers/Deletion.lean), [Conditioned.unbounded](Myers/Conditional.lean) | For $m=k+2\ge4$, the ratio to $3p/(1-p)$ is at least $m/324$ uniformly for $n\ge3$. Here the two input words are independent **before** conditioning on $L=n$ |

The final row uses the additional namespace `Columns` for `independent` and `Conditioned` for the remaining results. The conditioned example concerns the alternative experiment in the paper. The exact unconditional coefficient for off-alignment matches in the original model remains open.

## Independent derivations

### From common subsequences to the search

A word carries a length and a total coordinate function. Only in-bounds coordinates may match. A path is a pair of strictly increasing index maps on the zero-based match ranks. The budget constraints at rank $t$ are $x_t\le t+i$ and $y_t\le t+j$. This representation permits unused edits to be spent at the end, as in the printed loop.

Lean defines $F(i,j)$ by maximizing the length of a feasible path. It then proves the greedy characterization. At any rank at least the larger predecessor count $U$, slack in either budget would give a path of greater length at that predecessor. Thus every rank from $U$ to $F-1$ matches on the current diagonal. A match at rank $F$ would extend the maximum. The stopping condition is equivalent to $i\ge N-L$ and $j\ge M-L$. Within each layer the deletion count increases, so the last layer includes exactly $N-L+1$ states.

The Lean development proves results for this mathematical specification. It does not verify a compiler, array indexing in C++, or the heuristics in a production diff tool.

### Removing a row or column

The formal proof of the deterministic upper bound starts at a corner $(i,j)$ of a remaining triangle. Set $q=F(i,j)$. If $q<L$, some coordinate of the rank-$q$ pair in an optimal alignment exceeds its budget at the corner. Otherwise a prefix of length $q+1$ would fit. Freeze the exceeded budget and follow the corresponding side. The sum of new comparisons on this side telescopes against the last state's progress.

Beyond rank $q$ no match of that optimal path can be shared with the path at the far endpoint of the side. At a shared pair the smaller budget would imply a larger match rank. Splicing would improve the optimum. Intersecting the sets of second-word positions therefore gives an ordered, fixed-point-free self-matching of the first word. At most $2D$ positions are lost. Induction on the remaining depth removes the side and repeats. This derives the bound without fixing an optimal traceback for the search in advance.

### Probability and expectation

For fixed index sets, erase their two maxima. The greater of those indices is a fresh reveal. The other comparisons are measurable from earlier coordinates. This proves a probability bound of $\alpha^s$ for $s$ ordered pairs, even when indices recur in different pairs.

Instead of estimating two binomial coefficients separately, give a retained position weight $a$ and a missing position weight $b$. The weights of all subsets of a width-$w$ interval sum to $(a+b)^w$. Summing over two subsets bounds the probability of a dense witness on the interval. There are at most $(N+1)^2$ choices of interval parameters. Taking the threshold $4\log(N+2)$ makes the exceptional probability times $N^2$ at most one. A deterministic bound on that event and the inequality $\log^2 x\le4x$ for $x\ge1$ yield the claimed expectation. All infinite sums used in the proof have summability arguments.

### Checking the distributions

The product space sums the product of coordinate weights over all assignments. Splitting out one coordinate proves the resampling identity used to derive the fresh-letter laws. For the biased example, a nonconstant block of length 12 before the second deletion and a constant block after it give a lower bound on eight tails. For $n\ge256$, at least $\binom{n-19}{2}$ site pairs support all eight tails. The remaining site pairs contribute a nonnegative amount. Clearing the denominator gives a quadratic inequality valid for all $n\ge256$. This extends the explicit length in Example 4.2.

For the uniform example, a tie between the shifted scans forces a failed central comparison on binary inputs. An initial mismatch and two immediate shifted failures already have probability $1/8$. In a strict ordering one side of the next comparison is fresh. A finite tail sum gives the uniform gap. The conditional example uses only one orientation of the two distinguished letters. Probabilities are computed by successively exposing disjoint pairs of coordinates. The formal proof also establishes that the conditioning event has positive probability.

## Hand review of the remaining claims

The following arguments were checked separately against the manuscript. They remain outside the Lean development.

- **Section 4.** For two deletions, a run of $t$ shifted successes after the second gap requires $t+1$ equal letters, giving $\sum_x q_x^{t+1}$. On the exceptional first gap the first comparison may have both letters exposed. Subsequent comparisons use fresh letters, giving a uniform summable bound. For independent uniform words the joint survival of the two shifted runs for $j$ steps is $p^{2j}$. The tie mass at $j$ is $p^{2j}(1-p)^2$. Conditional on the tie, the next equality probability is $(s-2)/(s-1)^2$ for alphabet size $s$. Restricting to $j<n-h-t$ gives the finite boundary term in (4.3). These calculations give the stated $7/3$ and $2/3$ limits. The formal counterexamples only require strict inequalities. The sparse planted extension of Corollary 4.4 uses sampling without replacement and the tail bound on the first long scan.
- **Proposition 6.2.** For a small planted fraction, a deletion pattern fixes every surviving independent pair, giving the exponential union bound. For a large fraction, two urns started one draw apart differ on the next draw with probability equal to their half-distance divided by the total weight. The resulting product telescopes to $(m+1+s)/(m+1+t)$. This bounds the oscillation of the conditional mean, even though individual completions need not be close. The bounded differences then give the stated variance bound. This replacement of $\mathbb E[D^2]$ by $(\mathbb E D)^2$ at the scale of total time uses the planted model.
- **Lemma 7.1 and Theorem 1.2.** Between shared pairs a rival that saves edits somewhere must have one differing piece of no greater cost. The neighbor constraints forbid shifting a single omission. With $k\ge2$ edits the potential losses in a block of common ranks are $k+k+4k+4k=10k$. Only free ranks enter the self-matching test. The first-failure recurrence uses independence of disjoint blocks after the neighboring letters have been fixed. It never assumes independence of overlapping bad intervals. The lower bound on the exact LCS event cancels the principal alignment-count factor in the numerator.
- **Section 8.** Before layer $d$ only the first state of each layer adds a match on the periodic inputs. The final layer sums to $(d+1)(2h-d)-d$. A common suffix leaves earlier comparisons unchanged. The disjoint test blocks have length $3h-1$ and probability $2^{-(3h-1)}$, giving the stated exceptional scale.

These checks are an internal proof review. External peer review and priority assessment are separate questions.

## Independent executable check

[paper/crosscheck.cpp](paper/crosscheck.cpp) reconstructs the trace from ordinary prefix LCS lengths $H_{xy}$. A cell contributes exactly when its rank exceeds the two adjacent shorter prefix ranks and its state is visited. Indeed, if a shorter prefix attains that rank, a predecessor can already supply it. Conversely the two strict inequalities force a match at the end of a longest subsequence in the rectangle and prevent either predecessor from supplying its rank. The layer is $x+y-2H_{xy}$ and the diagonal is $x-y$.

The verifier compares bit sets of actual matched cells at each layer and diagonal against a direct search. On all 4,190,209 ordered binary pairs through length ten, 45,232,844 successful comparisons agree. This uses the same sample space as the original C++ enumeration. The uniform-tail Python test checks a separate, partly overlapping sample of 4,806,774 pairs. No enumeration result is used as a Lean premise.
