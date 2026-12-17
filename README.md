# Lean to LaTeX

[![Latest GitHub release](https://img.shields.io/github/v/release/kusicheng/readable-lean-project?logo=github&label=Release)](https://kusicheng.github.io/readable-lean-project/releases/)

Lean to LaTeX compiles checked Lean proofs into deterministic English and LaTeX so a reader can follow the argument and see which results it cites.

## Quickstart

Extract the [latest package for your machine](https://github.com/kusicheng/readable-lean-project/releases/latest). Run this command in the extracted folder to build a PDF of three divisibility proofs.

```sh
./bin/lean-to-latex paper share/lean-to-latex/Development.lean
```

[Installation and first run](docs/installation.md) · [Codex and Claude Code skill 0.1.0](docs/installation.md#codex-and-claude-code) · [VS Code](docs/installation.md#vs-code) · [Try online](https://kevincheng.web.illinois.edu/lean-to-latex/)

## Core usage

**Translate a proof.** The first quickstart lemma proves `2 ∣ n + n`. Its generated proof identifies the witness in the sentence “With witness $n$, $n + n = 2 \cdot n$ shows that $2 \mid n + n$.” [Lean input](proofs/Development.lean)

**Grade a solution.** Two Lean proofs establish the same weighted pigeonhole bound. One generated paper cites the result directly. The other shows how regrouping the total weight by fiber gives the strict comparison of sums. [Input](tests/fixtures/FiberSubmissions.lean) · [Citation proof](papers/gradeability-fiber-a.pdf) · [Sum-comparison proof](papers/gradeability-fiber-b.pdf)

Run `./bin/lean-to-latex --help` from the extracted package for CLI options. On Windows, use `.\bin\lean-to-latex.exe --help`.

Optional abstract drafting uses your OpenAI, OpenRouter or Claude API key. The compiler takes the text you approve as an input file. [Draft and include an abstract](docs/refinement.md)

## Documentation & architecture

- `Adapter.lean` checks the input in its Lean project and exports declarations and proof evidence.
- `src/main.cpp` handles compiler flags. `src/cli/` runs the portable tools. `skills/` and `editors/vscode/` provide the client integrations.
- `src/expressions/` reads and formats checked expressions. `src/proofs/` interprets and scores proof steps. `src/narration/` writes the English and LaTeX.
- `src/document/` lays out the article. `proofs/` holds example inputs, `papers/` holds generated articles, and `tests/` checks their reproduction.

[Examples](docs/examples.md) · [Configuration](docs/configuration.md) · [Create and import chapters](docs/chapter-imports.md) · [Pruning engine](docs/pruning-engine.md) · [Controlled English](docs/controlled-english.md) · [Coverage and grading](docs/evaluation.md) · [Changelog](CHANGELOG.md) · [Contributors](CONTRIBUTORS.md)
