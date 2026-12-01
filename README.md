# Lean to LaTeX

Lean to LaTeX compiles checked Lean proofs into deterministic English and LaTeX so a reader can follow the argument and see which results it cites.

## Quickstart

Download and extract the package for your machine. It includes Lean 4.19.0, the compiler, Tectonic, and an example that produces a PDF of three divisibility proofs. [Download 0.1.0](https://github.com/kusicheng/readable-lean-project/releases/tag/v0.1.0) · [Installation and first run](docs/installation.md)

## Core usage

**Translate a proof.** The first quickstart lemma proves `2 ∣ n + n`. Its generated proof identifies the witness in the sentence “With witness $n$, $n + n = 2 \cdot n$ shows that $2 \mid n + n$.” [Lean input](proofs/Development.lean)

**Grade a solution.** Two Lean proofs establish the same weighted pigeonhole bound. One generated paper cites the result directly. The other shows how regrouping the total weight by fiber gives the strict comparison of sums. [Input](tests/fixtures/FiberSubmissions.lean) · [Citation proof](papers/gradeability-fiber-a.pdf) · [Sum-comparison proof](papers/gradeability-fiber-b.pdf)

Run `./bin/lean-to-latex --help` from the extracted package for CLI options. On Windows, use `.\bin\lean-to-latex.exe --help`.

Optional abstract drafting uses your OpenAI, OpenRouter or Claude API key. The compiler takes the text you approve as an input file. [Draft and include an abstract](docs/refinement.md)

## Documentation & architecture

- `Adapter.lean` checks the input in its Lean project and exports declarations and proof evidence.
- `src/main.cpp` is the CLI entry point. `src/document/` handles layout, headings, citations, and proof selection.
- `src/expressions/` reads and formats checked expressions. `src/proofs/` interprets and scores proof steps. `src/narration/` writes the English and LaTeX.
- `proofs/` holds sample Lean inputs, `papers/` holds generated articles, and `tests/` checks their reproduction.

[Examples](docs/examples.md) · [Configuration](docs/configuration.md) · [Create and import chapters](docs/chapter-imports.md) · [Pruning engine](docs/pruning-engine.md) · [Controlled English](docs/controlled-english.md) · [Coverage and grading](docs/evaluation.md) · [Changelog](CHANGELOG.md) · [Contributors](CONTRIBUTORS.md)
