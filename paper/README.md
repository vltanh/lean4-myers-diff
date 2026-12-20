# On the expected running time of Myers's difference algorithm

This is the editable source of the anonymous AMS-style manuscript dated December 19, 2026. The main file is myers_ams.tex. It uses amsart, an embedded TikZ figure and a self-contained bibliography. The PDF can be built without network access or a separate bibliography database. The title block intentionally omits author and affiliation details.

## Build

Run `make` in this directory, or run the following commands using a current TeX Live installation with amsart, amssymb, Latin Modern, TikZ, xcolor and hyperref.

```sh
pdflatex -interaction=nonstopmode -halt-on-error myers_ams.tex
pdflatex -interaction=nonstopmode -halt-on-error myers_ams.tex
pdflatex -interaction=nonstopmode -halt-on-error myers_ams.tex
```

## Check the examples

Run `make verify` with Python 3, a C++17 compiler and diff available. The supplied outputs are compared with the new results. The full proofs in the paper are independent of the checks.

| Program | Check | Reference output |
|---|---|---|
| check.cpp | Direct diagonal algorithm, completed triangle, independent LCS, self-matching statistic, path partition, periodic and unary inputs | check.txt |
| crosscheck.cpp | Independent prefix LCS reconstruction of each successful comparison, including the stopping layer | crosscheck.txt |
| verify_myers.py | Rational lower bound for the two-deletion example and direct identification of the initial run on short words | local_checks.txt |
| check_local.py | Exact finite tail for the central scan over four uniform alphabets and the worked example in Figure 1 | uniform_checks.txt |

The two C++ programs use the same ordered binary pairs. The uniform-tail enumeration uses a different sample space with some overlap. Keep the counts separate. Compile both C++ programs with assertions enabled. Run Python without optimization so that its assertions remain active.

## Scope

The manuscript treats the full unpruned search in Figure 2 of Myers (1986), with unit insertions and deletions. It corrects the single-extension argument and proves the overall estimate. It separates the primary random-edit model from sampling two independent strings subject to an exact LCS length. The finite checks are reproducibility aids. The [Lean proof guide](../VERIFICATION.md) records the results checked by the kernel and the limits of that verification. External peer review remains separate.

Section 2 and the linked bibliography document the principal antecedents. The earlier statement by Miller and Myers and the 1986 journal paper take priority for the aggregate asymptotic claim. No assertion of priority is made for the proof, the counterexamples or the extensions.
