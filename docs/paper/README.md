# On the expected running time of Myers's difference algorithm

[Read the PDF](main.pdf) · [Result map](../results.md) · [Literature and formal precedents](../prior-work.md)

| Source | Contents |
| --- | --- |
| [Introduction](sections/introduction.tex) and [prior work](sections/prior-work.tex) | Models, main theorems and historical context |
| [Search](sections/search.tex) and [counterexamples](sections/counterexamples.tex) | State count, unary input and failures of the geometric law |
| [Deterministic bound](sections/deterministic.tex) | Partition along an optimal path, self-matchings and the worked example |
| [One random input](sections/random-input.tex) | Simultaneous bound, expectation and planted second moment |
| [Exact conditioning](sections/conditioned.tex) | Probability of a prescribed LCS length, conditional cost and coefficient |
| [Sharpness](sections/sharpness.tex) and [questions](sections/questions.tex) | Periodic witnesses, tail scale and open problems |
| [Appendix](appendices/checks.tex) and [references](references.tex) | Finite checks and bibliography |

## Build

[main.tex](main.tex) uses AMS article style, Latin Modern, TikZ, xcolor and hyperref. Run `make -C docs/paper -B` from the repository root with pdfLaTeX. The [Makefile](Makefile) resolves references in `build/` and installs the PDF as `main.pdf`. The bibliography is self-contained.

The [finite programs](../../scripts/finite/) run separately with `bash scripts/check.sh`. See the [verification guide](../verification.md) for inputs and reference outputs.
