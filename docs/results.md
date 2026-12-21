# Results and proof coverage

[Manuscript](paper/main.pdf) · [Definitions](../Myers/Defs.lean) · [Challenge](../Palomar/Challenge.lean) · [Solution](../Palomar/Solution.lean)

Names in the comparison tables belong to `MyersChallenge`. The proof library uses `Myers`. **Lean** denotes a kernel-checked statement. **Finite check** denotes an exhaustive computation in the stated range. **Manuscript** denotes a mathematical argument outside the Lean development.

## Search and total work

A word has a length and a total coordinate function. Only coordinates below the length can match. Let $L$ be the longest common subsequence length, $D=N+M-2L$, $S$ the successful comparisons through termination and $S^+$ the successes through the end of layer $D$. Work $W$ charges a unit for each visited state and each success. Under unit-cost letter comparison, at most one failure occurs per state. This justifies using $W$ for the order of running time of the basic search.

| Manuscript | Coverage | Result and proof |
| --- | --- | --- |
| [Lemma 3.1](paper/sections/search.tex) | Lean, `greedy`, `stopping` | [Greedy extension and stopping](../Myers/Basic.lean) give $(N-L,M-L)$ as the first stop. [Layer accounting](../Myers/Results.lean) gives $D(D+1)/2+N-L+1$ states. [Trace lower bound](../Myers/Search.lean) gives $S\ge L$. |
| [Remark 3.2](paper/sections/search.tex) | Lean, `unaryWork` | On [constant false words](../Myers/Examples.lean) of lengths $n,m$, $D=\lvert n-m\rvert$, $S=\min(n,m)$ and $W=D(D+1)/2+\max(n-m,0)+1+S$. The result includes empty inputs. |
| [Theorem 5.1](paper/sections/deterministic.tex) | Lean, `triangle` | [Path comparison](../Myers/Matching.lean) and [triangle symmetry](../Myers/Search.lean) give $L\le S\le S^+\le L+D\min\{H_A(2D),H_B(2D)\}$. Here $H_A(h)$ is the least upper bound on widths of intervals admitting an ordered self-matching with at most $h$ omissions per copy. |
| [Example 5.2 and Figure 1](paper/sections/deterministic.tex) | Finite check | [The trace](../scripts/finite/uniform_checks.txt) stops at $(3,2)$, with $L=9$, $D=5$ and $S=S^+=17$. The list at $(1,1)$ gains one success although the final rank rises by two. |
| [Lemma 6.1](paper/sections/random-input.tex) | Lean variant | [`pair_bound` and `Rate.tail`](../Myers/Probability.lean) bound the probability of a dense self-matching. Lean uses the weighted estimate below. The manuscript uses binary entropy. |
| [Theorem 1.1, (1.4)](paper/sections/introduction.tex) | Lean, `simultaneous`, `highProbability` | [Exponential tail](../Myers/Theorem.lean) and [polynomial confidence](../Myers/Results.lean) hold simultaneously for every finite second word, including a length chosen after seeing the first word. |
| [Theorem 1.1, (1.5)](paper/sections/introduction.tex) | Lean, `expectedWork`, `productWork` | [`strengthened`](../Myers/Theorem.lean) covers fixed lengths and a discrete joint law. [`product_bound`](../Myers/Product.lean) constructs a finite product source with any fixed-length opponent function. |
| [Section 6.1, mixture](paper/sections/random-input.tex) | Lean, `moments` | For $m>0$ and $N=M=m^2$, [`Mixture.separation`](../Myers/Mixture.lean) gives a source capped at $1/2$ with $\mathbb E[D]=2m$, $\mathbb E[D^2]=4m^3$ and $\mathbb E[W]\ge m^3$. The second word is a copy except with probability $1/m$, when it uses a disjoint letter. |
| [Proposition 6.2 and the last assertion of Theorem 1.1](paper/sections/random-input.tex) | Manuscript | In the planted model, with collision probability bounded away from one, the terms $1+N+M+\mathbb E[D^2]$ and $1+N+M+(\mathbb E D)^2$ have the same order. A union bound treats short planted subsequences. A coupling of urn draws bounds the variance for long ones. |

### Explicit constants

The first word $A$ satisfies the prefix condition $\Pr(A_i=x\mid A_{<i}=a)\le\alpha<1$ at positive-mass prefixes. [`AtomCap`](../Myers/Defs.lean) multiplies through by the prefix probability, so zero-mass prefixes impose no restriction. Both words may depend on the same outcome. A law assigns nonnegative masses with sum one. No independence between the words is required.

Put $a=\sqrt\alpha$, $b=(1-a)/2$, $c=-\log(a+b)$ and $r=-\log b$. For $t\ge0$ the probability that **some** second word violates

$$
S\le L+D\frac{t+4rD}{c}
$$

is at most $(N+1)^2 e^{-t}$. Choosing $t=(k+2)\log(N+2)$ gives failure probability at most $(N+2)^{-k}$ for real $k\ge0$. At fixed lengths set $J=1+N+M+\mathbb E[D^2]$. Then

$$
\frac{J}{4}\le\mathbb E[W]\le\left(7+\frac{130+4r}{c}\right)J.
$$

## Local comparisons

A generator deletes and inserts letters. The surviving pairs form the planted alignment, which need not be longest. Write $X_{ij}$ for the number of matches outside that alignment in scan $(i,j)$ and $p=\sum_x q_x^2$ for the collision probability of the letter law $q$. In the Lean source hypothesis the variable named `p` instead represents the atom cap $\alpha$.

| Manuscript | Coverage | Result and proof |
| --- | --- | --- |
| [Section 4, reachability](paper/sections/counterexamples.tex) | Lean, `visited` | [`example_layers`](../Myers/Results.lean) uses the length difference to place the test scans strictly before the stopping layer. Neither experiment selects inputs by whether the scan occurs. |
| [Theorem 4.1](paper/sections/counterexamples.tex) | Manuscript | With uniform deletion of two sites, $\Pr(X_{10}\ge t)$ tends to $\sum_x q_x^{t+1}$ for $t\ge1$. The mean tends to $\sum_x q_x^2/(1-q_x)\ge p/(1-p)$, with equality precisely for uniform support weights. |
| [Example 4.2](paper/sections/counterexamples.tex) | Lean, `biasedExcess` | At bias $3/4$, [the averaged lower bound](../Myers/Biased.lean) on the [product law](../Myers/Product.lean) exceeds $17489/10000$ for every $n\ge256$. The prediction is $5/3$. The limiting value $7/3$ follows from Theorem 4.1 in the manuscript. |
| [Theorem 4.3](paper/sections/counterexamples.tex) | Lean finite inequality, `fairDeficit` | Independent fair inputs of lengths $n+3,n$ and empty planting satisfy $\mathbb E[X_{11}]\le7/8$ for every $n\ge2$, below the prediction $1$. [Ties](../Myers/Examples.lean), [fresh comparisons](../Myers/Fair.lean) and [a tail sum](../Myers/Uniform.lean) give the inequality. |
| [Theorem 4.3, (4.3) and (4.4)](paper/sections/counterexamples.tex) | Manuscript and finite check | For uniform alphabet size $\sigma$, the limiting mean is $(1-1/(\sigma^2-1))/(\sigma-1)$, equal to $2/3$ for fair bits. [Enumeration](../scripts/finite/check_local.py) checks the finite tail formula over the [listed ranges](../scripts/finite/uniform_checks.txt). |
| [Corollary 4.4](paper/sections/counterexamples.tex) | Manuscript | The same limit holds at planted length $o(n)$. A strict deficit persists uniformly for sufficiently small planted fractions. |

## Exact conditioning and sharpness

The conditioning experiment starts with independent words under the same fixed letter law. The event $L=\ell$ may change the first word's distribution. The unconditional prefix hypothesis alone cannot justify applying the simultaneous theorem inside that event.

| Manuscript | Coverage | Result and proof |
| --- | --- | --- |
| [Theorem 1.2](paper/sections/conditioned.tex) | Manuscript | For $\Pr(L=\ell)>0$ and $d=N+M-2\ell$, the conditional mean time is $\Theta_q(1+N+M+d^2)$. A polynomial tail estimate holds for the conditioned pair. |
| [Lemma 7.1](paper/sections/conditioned.tex) | Manuscript | For $\ell\ge4Kd$ the exact probability lies between $C_\ell p^\ell e^{-Cd}$ and $C_\ell p^\ell$, where $C_\ell=\binom{N}{\ell}\binom{M}{\ell}$. The lower bound counts isolated edits giving a unique optimum. |
| [Proposition 7.2](paper/sections/conditioned.tex) | Lean, `conditionedRatio`, `uniqueComparison` | At lengths $n+1,n$, condition on $L=n$. For $m=k+2\ge4$ and $n\ge3$, the ratio of $\mathbb E[S-L\mid L=n]$ to $3p/(1-p)$ is at least $m/324$. [Column probabilities](../Myers/Columns.lean), [deletion events](../Myers/Deletion.lean) and [the ratio proof](../Myers/Conditional.lean) establish positive conditioning mass and the bound. [Uniqueness](../Myers/Basic.lean) limits the number of successes belonging to any designated alignment. |
| [Lemma 8.1](paper/sections/sharpness.tex) | Manuscript and finite check | For $1\le d<h$, comparing $0^d(01)^h$ with $(01)^h$ gives $D=d$, $L=2h$ and $S=(d+1)(2h-d)$. With a common prefix and suffix, $S-L\ge d(2h-d-1)$. [Periodic tests](../scripts/finite/check.cpp) exercise these embeddings. |
| [Corollary 8.2](paper/sections/sharpness.tex) | Manuscript | For fair bits, disjoint periodic blocks force excess at least $dh$ simultaneously for $1\le d<h=\lfloor\log_2(N)/6\rfloor$ with high probability, using a suitable opponent at each distance. For large fixed $C$ the probability that some opponent forces $S>C(1+N+M+D^2)$ is $\exp(-\Theta_C(\sqrt N))$. |

## Proofs and representations

| Step | Manuscript argument | Lean argument |
| --- | --- | --- |
| Greedy characterization | Split an edited path after its final edit. | Maximize the number of strictly increasing matched pairs fitting the budgets. Slack beyond the predecessor rank would contradict predecessor maximality. A match after the maximum would extend the path. |
| Whole search | Partition states into lists along a fixed optimal script. | At a triangle corner, the next rank of an optimum exceeds a budget. Remove the corresponding side and recurse. The completed layers are symmetric under transposition. The actual stopping prefixes can differ. |
| Self-matching | Intersect the second-word positions of two rank intervals and exclude common matched pairs by splicing. | [`compare_paths`](../Myers/Matching.lean) implements the intersection. A shared pair at an improved rank contradicts optimality. At most $2D$ omissions are needed per copy. |
| Probability | Count subsets of a fixed size using entropy. Integrate the tail. | Charge a retained coordinate weight $a$ and an omission weight $b$. Summing over subsets gives $(a+b)^w$ per copy at width $w$. A witness of size $s$ is dense when $2r(w-s)\le cw$. At threshold $4\log(N+2)$ the exceptional probability times $N^2$ is at most one, enough for the expectation. |
| Local laws | Sum all tails and pass to the limit. | A nonconstant block before the second deletion and a constant block after it supply the first eight tails on at least $\binom{n-19}{2}$ deletion pairs. In the fair case the immediate tie event alone has probability $1/8$. |
| Conditioned excess | Count both orientations of the distinguished letters. | The family gives two symbols mass $1/m$ each and $m(m-2)$ symbols mass $1/m^2$ each. Counting one orientation suffices. Both sample arrays have length $n+1$. The second word ignores its last coordinate. |

The [proof dependency table](paper_routes.tsv) and [differences](route_differences.tsv) describe the results used by each argument. The comparison covers a mathematical search specification. It does not certify executable array access, storage costs or the behavior of a production diff tool.

## Open questions

[Section 9](paper/sections/questions.tex) asks whether the primary model satisfies the proposed aggregate coefficient for off-alignment matches, whether the traversal of Wu et al. admits its stated $O(n+PD)$ expectation, and whether the conditional time bound can be uniform over laws with collision probability bounded away from one. A discrepancy for an individual scan leaves the first question open. [Prior work](prior-work.md) · [Verification](verification.md)
