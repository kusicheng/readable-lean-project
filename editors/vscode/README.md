# Lean to LaTeX

Read a Lean argument as English and typeset mathematics, or generate a paper from the saved Lean file.

## Quickstart

Extract [Lean to LaTeX 0.2.0](https://github.com/kusicheng/readable-lean-project/releases/tag/v0.2.0). Set `leanToLatex.compilerPath` to the absolute path of the executable in `bin`, or put that folder on PATH. Only run Lean files and Lake projects you trust. Lean source can execute code.

## Usage

Open a saved `.lean` file and choose **Lean to LaTeX: Explain Proof** from the Command Palette. The editor opens the generated LaTeX. **Lean to LaTeX: Build Paper (PDF)** also opens the PDF. Each run creates a fresh directory beside the input with a dependency graph, checked evidence and logs. Review any partial narration before sharing.

For projects with imports, open the built Lake project root and enable `leanToLatex.useLake`. The first PDF build may download TeX resources. Enable `leanToLatex.offline` to use only cached resources.

[Compiler and skill documentation](https://github.com/kusicheng/readable-lean-project/blob/v0.2.0/docs/installation.md)
