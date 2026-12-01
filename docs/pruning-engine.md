# Proof pruning engine

Pruning makes a focused edition of an existing checked export. It keeps the chosen results and every exported result they depend on, directly or transitively. The default keeps the whole export.

## Choose what to keep

| Option | Behavior |
|---|---|
| `--focus NAME` | Choose an exported result by its qualified Lean name. Repeat for multiple roots. Focus enables pruning by default. |
| `--prune` | Enable pruning. If you supply no focus names, use all `main` results from the chapter layout and its imports. A run with no roots fails. |
| `--no-prune` | Keep every exported result, even with focus names present. The last pruning switch wins if both are present. |
| `--graph FILE` | Write the dependency graph to a separate JSON file in either mode. |

After generating the combined export in the custom chapter guide, use the same `$compiler` variable in PowerShell. [Custom chapter guide](chapter-imports.md#create-your-own-chapter)

```powershell
& $compiler build/cli/custom.json build/cli/full.tex --chapter chapter/my-paper.json --no-prune --graph build/cli/full-graph.json
& $compiler build/cli/custom.json build/cli/focused.tex --chapter chapter/my-paper.json --prune --graph build/cli/focused-graph.json
```

The full edition keeps all three proofs. The focused edition keeps the product divisibility theorem and the doubling lemma it uses. To focus on the independent evenness proof, add `--focus Examples.even_of_two_dvd` to the second command. Explicit focus names override the layout's main results.

## How the graph works

1. The C++ compiler scans the checked statement and selected proof body of every exported result. A directed edge goes from that result to each exported result it references. The scan follows private helpers and references through local defining equations. Mathlib results outside the export stay in the prerequisite catalog.
2. The compiler starts at the explicit focus names or the layout's main results and follows dependency edges until it has visited every reachable result. Multiple roots retain the union of their dependencies. An unknown root fails validation.
3. The compiler filters the proof records and layout before rendering. Empty sections drop out and result numbers can change. Cited library prerequisites still appear in the generated paper. This pass runs after Lean export and JSON parsing, so it can save rendering work for large inputs.

## Read the graph

For the focused example, `roots` lists the chosen Lean names, `proofs` maps each retained result to its immediate graph dependencies, and `removed` lists the discarded exports.

```json
{
  "roots": ["Examples.two_dvd_double_mul"],
  "proofs": {
    "Examples.two_dvd_double": [],
    "Examples.two_dvd_double_mul": ["Examples.two_dvd_double"]
  },
  "removed": ["Examples.even_of_two_dvd"]
}
```

The graph captures checked references even when a proof sentence compresses them. Result names, dependency lists and removed names appear in lexical order. With pruning disabled, `proofs` includes the whole export and `removed` is empty.

[C++ implementation](../src/document/proof_graph.cpp) · [Verification](../tests/document/verify_proof_graph.py) · [Measured graph cost](evaluation.md#memory-and-dependency-graph-cost)
