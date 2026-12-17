# Changelog

## Unreleased

- Reader PDFs now set long proof calculations on separate lines, keep displayed conclusions with their introductions, and use natural word spacing in the appendix.
- Every generated LaTeX document is automatically indented and wrapped for editing. The abstract drafting script accepts the formatted source. Refreshed 17 editable source snapshots and the digest records for 15 full-file Mathlib examples.
- Added the optional reader edition with descriptive proof citations, grouped checked deductions, and a linked appendix for prerequisite and rewrite details.
- Kept the checked result of proof applications inside local functions when Lean has to unfold a defined predicate. All 111 ordered-composition proofs now render.
- Simplified verified equality transports in the partition and Dyck-word papers. Added conventional notation for shadows and fixed duplicate subscripts on reused binder names.
- Replaced fifteen full-file Mathlib LaTeX snapshots with their SHA-256 digests. The verifier still checks exact regeneration, and the PDFs remain available.
- Added reusable chapter layouts, checked proof dependency graphs, and explicit switches to enable or disable pruning from named or declared main results.
- Added an optional controlled-English proof dictionary and a reviewable abstract draft workflow for OpenAI, OpenRouter and Claude.
- Reduced peak memory in the C++ renderer with compact expression nodes and streamed JSON input. Added a large-file launcher that starts Lean after Lake exits.
- Completed all 21 proofs in the original directed-graph file. The last result distinguishes the complete and edgeless digraphs by their adjacency at a checked vertex.
- Made a mathematical article the default output. Anonymous examples use numbered statements, and matching and recurrence headings identify which argument changes. Source-documented names such as the degree-sum formula now accompany their prerequisite citations.
- Added narration for checked record equalities and recursive hypotheses used in the complete Mathlib files on refined Bell numbers and Dyck words. The Bell recurrence identifies the last binomial factor in the finite product.
- Compact papers can prove a repeated private argument as a numbered auxiliary lemma and link to it at each use. Conditional definitions wrap by branch, and an equivalence shows its forward and inverse maps separately.
- Compiled the 14-result Catalan-number file, including the checked polynomial calculation used in the central binomial formula. [Catalan paper](papers/mathlib-catalan.pdf)
- Compiled all 13 public proofs in the integer-partition file, including the proof that a partition of a fixed integer is determined by its multiset of parts. [Integer partitions](papers/mathlib-integer-partitions.pdf)
- Made entire result and prerequisite citations clickable in the PDF. Separated theorem headings from their statements and prevented long inline formulas from stretching the prose in proof paragraphs.
- Compiled all 46 results in the original Mathlib graph-matching file and distinguished all 22 headings in the double-counting paper.
- Compiled a complete 17-result article on Hamiltonian graphs. The path and cycle length proofs show the intermediate counts. The article also states the singleton convention and gives the walk used in the connectivity proof. [Generated paper](papers/mathlib-hamiltonian.pdf)
- Distinguished set families and scalar types in the LYM inequality, and made repeated addition explicit in the weighted pigeonhole exercise. [Reading and grading results](docs/evaluation.md)
- Added chapter and paper output for Lean proofs, with worked combinatorics examples.
- Improved the notation for rational reciprocals. Proofs that clear a denominator now show where its positivity was established.
- Added two independently checked solutions to the same weighted pigeonhole exercise. One cites the general theorem and the other derives the bound by comparing finite sums. [Grading examples](docs/examples.md)
- Added `lean-to-latex --help` and a documentation guide for running the compiler and reading its output. [Getting started](README.md)

## Git history

The entries below come from the checked-out history. Edit release notes above this section and run `python scripts/update_project_history.py` from the repository root to refresh both history files. Use `--check` to check them without writing.

<!-- BEGIN generated project history -->

### Tags

- v0.2.0 (`1f6c81b`)
- v0.1.0 (`b922ad1`)

### Commits

- 2026-12-17 — feat: update readme and deploy website release 0.2.0 (`0e776eb`)
- 2026-12-17 — Release Lean to LaTeX 0.2.0 with Codex and Claude Code skill 0.1.0 and VS Code support (`1f6c81b`)
- 2026-12-17 — feat: improve readability in both latex and pdf (`1253b32`)
- 2026-12-05 — fix: reword controlled english (`4e1617a`)
- 2026-12-05 — feat: controlled english general update (`62e695c`)
- 2026-12-05 — feat: improve controlled english dictionary (`b267342`)
- 2026-12-05 — Merge branch 'main' (`fb0c8d4`)
- 2026-12-05 — Distinguish definition symbols from bound variables (#5) (`5944d8b`)
- 2026-12-05 — Scope witness equation explanations to named definitions (#8) (`24ffec4`)
- 2026-12-05 — Explain definitions used in constructive witnesses (#8) (`bdf263b`)
- 2026-12-05 — Match alternate statements across renamed universes (#9) (`b9a1803`)
- 2026-12-05 — Accept Unicode compiler paths on Windows (#6) (`4ec844b`)
- 2026-12-05 — Group consecutive primes in LaTeX identifiers (#7) (`56e4742`)
- 2026-12-01 — Add Code of Conduct for Lean to LaTeX (`93be317`)
- 2026-12-01 — fix: adapter.lean error report correction (`3d02750`)
- 2026-11-30 — feat: add website support (`22142be`)
- 2026-11-30 — reorganize tests and src (`5953e5a`)
- 2026-11-30 — Package Lean to LaTeX 0.1.0 for Windows, Linux, and macOS (`b922ad1`)
- 2026-11-30 — Revise security policy and reporting guidelines (`ec48822`)
- 2026-11-30 — optimize engine and add controlled english support (`8eebc26`)
- 2026-11-25 — add additional coverage pending verification (`2ddd990`)
- 2026-11-24 — compiler optmizations (`52134d3`)
- 2026-11-24 — fix compiler formatting (`4a62569`)
- 2026-11-24 — fix compiler formatting (`ba58526`)
- 2026-11-24 — update readme and add example docs (`4aa7681`)
- 2026-11-24 — update readme and add example docs (`6e7093f`)
- 2026-11-24 — add more readability rules and fix bugs in exmp (`2696aef`)
- 2026-11-23 — add complete pilor chapter support (`e376d33`)
- 2026-11-22 — initial prototyping (`79567c2`)
- 2026-11-22 — initial prototyping (`04d0033`)
- 2026-11-22 — Initial commit (`3d331f6`)

<!-- END generated project history -->
