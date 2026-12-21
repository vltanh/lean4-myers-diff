# Prior work on Myers's difference algorithm

The distinction between a **single scan** and **total work** matters for the history of this problem. The expected order of the total work appears in the 1980s literature. A later paper explicitly allows an adversarial second input. The [manuscript](paper/sections/prior-work.tex) examines the calculation for a single scan and proves a bound for the whole search under a conditional probability hypothesis.

## What was claimed about the scans?

| Source | Result or claim | Relation to the formal statements |
| --- | --- | --- |
| [Ukkonen (1985), Theorem 3 and pp. 112–113](https://www.cs.helsinki.fi/u/ukkonen/InfCont85.PDF#page=13) | A recurrence keeps the furthest point on each diagonal. Direct extension can take as little as $O(s^2+\min(N,M))$ work on favorable inputs. | The frequency of such behavior depends on a probability model. |
| [Miller and Myers (1985), time analysis](https://cs.oberlin.edu/~mbarsky/classes/cs-381/lectures/materials/MillerMyers.pdf#page=10) | Their file comparison program has a stated expected estimate of order $\min(m,n)+d^2$ under distributional assumptions. They cite Myers's Arizona report 85-6. | Since $\lvert m-n\rvert\le d$, adding the longer length does not change the order once constant overhead is included. |
| [Myers (1986), Figure 2](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2013summer/818myers-1986-difference-algorithm.pdf#page=7) and [§4.1, pp. 259–260](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2013summer/818myers-1986-difference-algorithm.pdf#page=9) | For a planted common subsequence, each unplanted pair matches marginally with probability $p=\sum_x q_x^2$. Myers assigns a geometric law with mean $p/(1-p)$ to the off-alignment matches of an extension. | The [finite counterexamples](results.md#local-comparisons) show why a marginal match probability cannot justify that step. The one-letter linear-time assertion also fails for unequal lengths under the printed loop. |
| [Wu, Manber, Myers and Miller (1990), §3](https://publications.mpi-cbg.de/Wu_1990_6334.pdf) | For shorter length $m$, longer length $n$ and $P=m-L$, they state expected time $O(n+PD)$ and refer to Myers for the matched-edge estimate. | The traversal is organized by $P$. The triangle analyzed here has $D=2P+n-m$ and can visit quadratically many states even when $P=0$. |
| [Landau, Myers and Schmidt (1998), §2.2, p. 563 and footnote 2](https://par.cse.nsysu.edu.tw/resource/paper/2020/200527/Incremental%20string%20comparison.pdf#page=7) | They state $O(m+k^2)$ expected time for their greedy search with direct comparisons when the first string of length $m$ has independent letters from a finite distribution, even when the other maximizes the work of `Slide`. Here $k$ is the edit threshold. They attribute this estimate to Myers. | Their recurrence in §2 allows substitutions. [Section 3.2](https://doi.org/10.1137/S0097539794264810) treats LCS. The adversarial formulation has a clear precedent. The [simultaneous bound](../Myers/Results.lean) quantifies over all finite opponents in a single event, for insertion and deletion costs and a conditional atom cap. |
| [Powell, Allison and Dix (1999), §4.2](https://allisons.org/ll/Publications/1999IPL/paper.pdf#page=10) | Their checkpointing analysis estimates a mean of $1/(\sigma-1)$ for a chance run outside an optimal alignment in Ukkonen's algorithm. | A planted alignment can be shorter than an optimum. The counterexamples concern the planted convention in Myers's model. |

For the primary experiment, an edit generator chooses deletion sites and insertion sites, and the survivors define the planted pairs. The alternative experiment on [page 260](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2013summer/818myers-1986-difference-algorithm.pdf#page=10) fixes an LCS length. The manuscript interprets the latter by conditioning independent words. At distance zero a matched symbol then has mass $q_x^2/p$. This tilt explains why transferring a numerical coefficient between experiments requires care. [Proposition 7.2](paper/sections/conditioned.tex) concerns a coefficient in the conditioned experiment. The primary model's aggregate off-alignment inequality remains an [open question](paper/sections/questions.tex).

## Which algorithm and which parameter?

| Work | Parameter or operation | What it measures |
| --- | --- | --- |
| [Wagner and Fischer (1974)](https://doi.org/10.1145/321796.321811) and [Hirschberg (1975)](https://ics.uci.edu/~dhirschb/pubs/p341-hirschberg.pdf) | Prefix distances and linear-space LCS recovery | With insertions and deletions, an optimum retains $L$ letters, so $D=N+M-2L$. Linear-space recovery concerns storage for a witness. |
| [Hunt and Szymanski (1977)](https://doi.org/10.1145/359581.359603) | $R$ equal-letter position pairs | Their equal-length bound is $O((R+n)\log n)$. Identical unary words have $R=n^2$ and $D=0$. |
| [Nakatsu, Kambayashi and Yajima (1982)](https://doi.org/10.1007/BF00264437) | Deficit $P$ in the shorter word | The $O(nP)$ bound for positive $P$ separates missing matches from length imbalance. |
| [Myers (1986), §§4.2–4.3](https://doi.org/10.1007/BF01840446) | Recursive recovery and indexed extensions | A suffix tree permits a whole extension to be answered by a query. The quantity $S$ here charges individual successes. |
| [Marco-Sola et al. (2021)](https://doi.org/10.1093/bioinformatics/btaa777) | Wavefront alignment with affine gaps | Separate gap states affect which predecessors can extend. The proof of [the triangle bound](../Myers/Search.lean) uses unit insertion and deletion budgets. |
| [Elder's diagonal analysis](https://blog.robertelder.org/diff-algorithm) and [jsdiff's implementation notes](https://github.com/kpdecker/jsdiff#deviations-from-the-published-myers-diff-algorithm) | Pruning off-grid states | Trimming the diagonal range can make pure appends linear. The unary calculation in [Remark 3.2](paper/sections/search.tex) uses the unpruned loop. |

The estimate also figures in discussions of diagonal transitions by [Groot Koerkamp and Ivanov (2024), §1.1.6](https://doi.org/10.1093/bioinformatics/btae032) and [Groot Koerkamp (2025), p. 37 of the PDF](https://www.research-collection.ethz.ch/server/api/core/bitstreams/e90900db-2bf9-4003-b7e1-de56a69a91ea/content#page=37). [Myers, Durbin and Zhou (2025), §3.2](https://doi.org/10.1093/bioadv/vbaf238) use the expected cost of recomputing an alignment from endpoints in FastGA. [Gibson and Yu (2026)](https://doi.org/10.1093/bioinformatics/btag312) give it as background to their analysis of seed-chain-extend. The distinction between a random distance and a prescribed distance determines which expectation is relevant.

## Random words and self-matchings

| Work | Relation to the argument |
| --- | --- |
| [Chvátal and Sankoff (1975)](https://doi.org/10.2307/3212444) and [Bukh and Hogenson](https://arxiv.org/abs/1803.03238) | The first paper studies expected LCS length for independent random words. The second studies length and tails with a shared overlap. The search cost also counts matches on discarded paths. |
| [Haeupler and Shahrasbi, §6](https://arxiv.org/pdf/1704.00807) | Their counting argument chooses increasing index sets for a self-matching. In [the probability proof](../Myers/Probability.lean), revealing the greater endpoint of each pair gives a factor at most $\alpha$ even if positions recur across the lists. |
| [Kuszmaul (2019)](https://arxiv.org/abs/1811.04300) | An approximation algorithm assumes separation of disjoint blocks in one input and allows an adversarial other input. Here the index sets can overlap and the search computes exact insertion-deletion distance. |
| [Ganesh and Sy (2020)](https://doi.org/10.4230/LIPIcs.WABI.2020.17) | A low-mutation channel on uniform bits permits $O(n\log n)$ exact Levenshtein distance, including substitutions, with high probability. Their algorithm estimates an alignment and restricts dynamic programming. The simultaneous theorem places no channel assumption on $B$. |
| [Kociumaka, Porat and Starikovskaya](https://arxiv.org/abs/2106.06037) and [Cassis, Kociumaka and Wellnitz, Lemmas 4.3 and 4.4](https://arxiv.org/pdf/2305.06659#page=19) | Disjoint alignments constrain compressibility. Composing alignments without shared diagonal edges gives a self-edit bound. In [the path comparison](../Myers/Matching.lean) the shared coordinates of $B$ yield increasing lists in $A$. A telescoping sum charges the entire search to such comparisons. |
| [Bar-Lev, Etzion and Yaakobi](https://arxiv.org/abs/2206.07995) and [Wang and Wang](https://arxiv.org/abs/2204.02201) | These works analyze radius-one fixed-length Levenshtein balls. At equal lengths, radius $r$ corresponds to $D\le 2r$. [Lemma 7.1](paper/sections/conditioned.tex) needs mass at an exact distance and allows unequal lengths and nonuniform letters. |
| [Bhattacharya et al. (2026)](https://doi.org/10.4230/LIPIcs.ICALP.2026.32), [full version, §5](https://arxiv.org/pdf/2504.03605#page=19) | Their locally self-matching strings bound the proportion of positions matched without fixed points on every substring. The random-input analysis permits short intervals with almost complete matches. It controls how long those intervals can be. |

## Formal precedents

| Development | Verified object |
| --- | --- |
| [Wimmer, Hu and Nipkow, Isabelle/HOL](https://isa-afp.org/entries/Monad_Memo_DP.html) | Memoized dynamic programming, including LCS and minimum edit distance. |
| [CSLib Frontier, Lean](https://github.com/cslib-community/cslib-frontier/blob/38f6db19417bb301e2020d4866c952d1f4b8fde5/CslibFrontier/Algorithms/Lean/EditDistance/LCS.lean) | `isGreatest_lcsLength`, `editDist_indel_add_two_mul` and `isLeast_editDist_indel` relate lists, common subsequences and optimal scripts. These results give the closest formal counterpart to the distance convention. |
| [PaperLib, Lean](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Combinatorics/Words/EditDistance.lean) | LCS witnesses and an edit distance that permits substitutions. |
| [The Fang Lab, Lean](https://github.com/TheFangLab/masek-paterson-edit-distance) | The Masek–Paterson block algorithm for unit-cost Levenshtein distance, with deterministic cost bounds. |
| [Ahmed, Lean](https://github.com/mustafa-sec/chvatal-sankoff-c31a/blob/main/Limit.lean) | An asymptotic lower bound for the normalized expected binary LCS length. |

These developments were consulted for comparison. [The library](../Myers.lean) imports Mathlib and derives the greedy scan, work and probability bounds from its own path definition.

## Search scope

The search on 21 December 2026 covered the original articles and their references, journal and arXiv records, GitHub, the Archive of Formal Proofs, the public Lean Zulip archive and indexed Palomar records. Search terms included *Myers difference algorithm*, *expected time*, *geometric*, *snake*, *Slide*, *random edits*, *self-matching*, *self-edit distance*, *LCS*, *indel* and *erratum*. The search located the adversarial formulation above. It did not locate a separate published correction of the page 260 calculation or a prior machine-checked proof of the simultaneous work estimate. This search cannot establish priority.
