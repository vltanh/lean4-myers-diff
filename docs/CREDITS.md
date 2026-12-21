# Credits

The-Anh Vu-Le maintains the repository. The manuscript is anonymous.

## Development and review

The manuscript and finite checks are recorded in commit `b474e60` of 19 December 2026. Commit `651bd32` records the Lean development and prefix-LCS cross-check.

The integration session on 21 December 2026 began at 09:08 Pacific time. OpenAI Codex CLI 0.178.0 with GPT-6 used the [formalize-math-paper workflow](https://github.com/vltanh/formalize-math-paper) version 4.8.1. The workflow covered the Lean 4.37.1 port, the search bounds, Palomar packaging, verification and literature review. [The audit](../scripts/Audit.lean) adapts the workflow's [Apache-2.0 template](https://github.com/vltanh/formalize-math-paper/blob/768ec76957ee8cfbec4ca0b2c12983c9b8889a9c/assets/Audit.lean).

Separate automated reviews compared the manuscript and Lean statements, checked the probability constants and consulted primary sources for the historical discussion. The review is automated. Timing across the original development, token use and expenditure were not tracked.
