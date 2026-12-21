# Verification

## Lean and finite checks

Run from the repository root. The [toolchain](../lean-toolchain) and [Lake manifest](../lake-manifest.json) pin Lean and Mathlib to `v4.37.1`. Use Elan, Python 3.8 or later, Make, a C++17 compiler and `diff`. Comparator uses bubblewrap on Linux.

| Command | Check |
| --- | --- |
| `lake exe cache get` | Fetch the Mathlib build cache matching the manifest. |
| `lake build` | Compile the library and the independent Palomar modules. |
| `bash scripts/check.sh` | Check for proof placeholders and run the finite programs against their committed outputs. |
| `lake env lean scripts/Audit.lean` | Inspect library and Solution declarations, including private and auxiliary declarations. Write the proof dependencies to `.lake/route_deps.tsv`. |
| `python3 scripts/check_sync.py` | Compare the shared definitions, statements, audited targets, metadata, paper labels, dependency tables, documentation links and diagram. Run directly after the audit. |
| `lake env lake comparator --config=Palomar/comparator.json` | Compare the declarations and replay the solution with Lean and NanoDa. |
| `make -C docs/paper -B` | Rebuild the [PDF](paper/main.pdf) with [pdfLaTeX](paper/README.md#build) and check for unresolved references and overfull boxes. |

The [Challenge](../Palomar/Challenge.lean) imports Mathlib and carries the definitions from [Myers/Defs.lean](../Myers/Defs.lean). Its `sorry` proofs are the comparison targets. The [Solution](../Palomar/Solution.lean) imports `Myers` and proves the same signatures. Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [audit](../scripts/Audit.lean) follows dependencies through helpers until it reaches a labeled result. The [paper table](paper_routes.tsv) records arguments by manuscript label. In [the differences table](route_differences.tsv), a plus identifies a dependency only in Lean and a minus identifies one only in the paper. The [sync check](../scripts/check_sync.py) ignores dependencies explained by a chain through another labeled result. The [result map](results.md#proofs-and-representations) describes differences in the mathematical arguments that a dependency graph cannot detect.

## Reproducible experiments

The [finite checks](../scripts/finite/Makefile) use assertions. Run Python without optimization. The programs write under `scripts/finite/build/`. No program output is a premise of a Lean theorem.

| Program | Check | Reference output |
| --- | --- | --- |
| [check.cpp](../scripts/finite/check.cpp) | Direct search, LCS dynamic program, self-matching statistic, path partition, unary and embedded periodic cases | [check.txt](../scripts/finite/check.txt) |
| [crosscheck.cpp](../scripts/finite/crosscheck.cpp) | Reconstruct every successful cell by layer and diagonal from prefix LCS ranks, including the partial stopping layer | [crosscheck.txt](../scripts/finite/crosscheck.txt) |
| [verify_myers.py](../scripts/finite/verify_myers.py) | Exact rational lower bound for Example 4.2 and deletion traces on short inputs | [local_checks.txt](../scripts/finite/local_checks.txt) |
| [check_local.py](../scripts/finite/check_local.py) | Exact uniform tails in (4.3) and the partition in Figure 1 | [uniform_checks.txt](../scripts/finite/uniform_checks.txt) |

The C++ programs examine the same ordered binary pairs through length ten. The prefix reconstruction counts a cell precisely when its rank exceeds both adjacent shorter prefix ranks and the corresponding state is visited. The strict increases force a corner match. An equal rank at a shorter prefix would let a predecessor supply it. The Python uniform-tail enumeration uses different, partly overlapping ranges.

[figure.py](../scripts/figure.py) reads the worked trace from the reference output and writes SVG to standard output. The [diagram](figures/triangle.svg) shows snake lengths and groups the nonpath states by the lists of Theorem 5.1.

## Palomar

| Field | Value |
| --- | --- |
| Repository | [vltanh/lean4-myers-diff](https://github.com/vltanh/lean4-myers-diff) |
| Project root | `.` |
| Configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Metadata | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
| Challenge | `Palomar.Challenge` |
| Solution | `Palomar.Solution` |

[Lean Action CI](../.github/workflows/lean.yml) builds the proofs and manuscript. The [manual mechanical preflight](../.github/workflows/palomar-preflight.yml) calls the [pinned verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/3b141ab0924673aa660985e7c1b3ac51442e5663) in full mode for the selected public commit. Its authorization field records the relationship selected by the operator. A passing report applies to that exact commit.
