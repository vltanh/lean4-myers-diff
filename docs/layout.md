# Repository layout

Use `import Myers` to load the [proof library](../Myers.lean). The [result map](results.md) follows the manuscript and records the scope of each proof.

| Path | Contents |
| --- | --- |
| [Myers/Defs.lean](../Myers/Defs.lean) | Words, paths, search work, self-matchings, discrete laws and experiments shared with the Challenge |
| [Basic](../Myers/Basic.lean), [Matching](../Myers/Matching.lean), [Search](../Myers/Search.lean) | Greedy extension, optimal paths and the completed triangle |
| [Probability](../Myers/Probability.lean), [Theorem](../Myers/Theorem.lean), [Results](../Myers/Results.lean) | Conditional probability estimates, expected work and polynomial confidence |
| [Examples](../Myers/Examples.lean), [Biased](../Myers/Biased.lean), [Fair](../Myers/Fair.lean), [Uniform](../Myers/Uniform.lean) | One-letter words, uniform deletion sites, ties and finite tail bounds |
| [Product](../Myers/Product.lean), [Mixture](../Myers/Mixture.lean) | Product distributions, resampling and separation of distance moments |
| [Columns](../Myers/Columns.lean), [Deletion](../Myers/Deletion.lean), [Conditional](../Myers/Conditional.lean) | Exact LCS conditioning at distance one |
| [Palomar/](../Palomar/) | Standalone comparison statements, proofs, configuration and metadata |
| [docs/paper/](paper/) | Manuscript, LaTeX sections, appendix and bibliography |
| [docs/figures/](figures/) | [Diagram](figures/triangle.svg) of the worked example |
| [docs/prior-work.md](prior-work.md) | Literature review and independent formalizations |
| [scripts/](../scripts/) | Axiom audit, proof dependency checks and figure generation |
| [scripts/finite/](../scripts/finite/) | Independent C++ and Python checks and reference outputs |

[Verification](verification.md) · [Credits](CREDITS.md)
