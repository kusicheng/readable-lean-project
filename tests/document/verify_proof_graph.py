"""Check proof selection from real Lean exports and the controlled English option."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from tests.verify import ROOT, check


DOUBLE = "Examples.two_dvd_double"
EVEN = "Examples.even_of_two_dvd"
PRODUCT = "Examples.two_dvd_double_mul"


def run(*command, expected=0):
    result = subprocess.run(command, cwd=ROOT, capture_output=True, encoding="utf-8")
    check(result.returncode == expected, f"Expected status {expected} from {command!r}\n{result.stderr}")
    return result


def write_layout(path, **layout):
    path.write_text(json.dumps(layout), encoding="utf-8")


def verify(compiler, lake, work):
    checked = work / "checked.json"
    run(lake, "env", "lean", "--run", "Adapter.lean", checked, "proofs/Development.lean")
    paper, graph = work / "proofs.tex", work / "graph.json"
    run(compiler, checked, paper, "--graph", graph)
    check(json.loads(graph.read_bytes()) == {
        "roots": [],
        "proofs": {DOUBLE: [], EVEN: [], PRODUCT: [DOUBLE]},
        "removed": [],
    }, "The graph must contain both the dependent result and the disconnected proof")
    full_paper = paper.read_bytes()
    check(full_paper.count(b"\\begin{proof}") == 3, "The default includes all three results")

    run(compiler, checked, paper, "--focus", PRODUCT, "--graph", graph)
    baseline = paper.read_bytes()
    check(json.loads(graph.read_bytes()) == {
        "roots": [PRODUCT],
        "proofs": {DOUBLE: [], PRODUCT: [DOUBLE]},
        "removed": [EVEN],
    }, "Reachability must keep the checked lemma and remove the unrelated proof")
    check(baseline.count(b"\\begin{proof}") == 2 and
          b"\\paperlink{theorem:1}{Lemma~\\ref{theorem:1}}" in baseline,
          "The focused proof still cites its earlier lemma")

    run(compiler, checked, paper, "--focus", PRODUCT, "--prune", "--no-prune", "--graph", graph)
    unpruned = json.loads(graph.read_bytes())
    check(paper.read_bytes() == full_paper and unpruned["roots"] == [PRODUCT] and
          len(unpruned["proofs"]) == 3 and not unpruned["removed"],
          "The final --no-prune must keep all results even with a focus")
    run(compiler, checked, paper, "--focus", PRODUCT, "--no-prune", "--prune")
    check(paper.read_bytes() == baseline, "The final --prune must restore focused selection")

    run(compiler, checked, paper, "--focus", PRODUCT, "--controlled-english")
    controlled = paper.read_bytes()
    preserved = rb"\\\(.*?\\\)|\\\[(.*?)\\\]|\\paperlink\{[^}]+\}\{[^}]+\}"
    check([match[0] for match in re.finditer(preserved, baseline, re.S)] ==
          [match[0] for match in re.finditer(preserved, controlled, re.S)],
          "The controlled vocabulary must preserve formulas and clickable references")

    imported, layout = work / "fragment.json", work / "layout.json"
    write_layout(imported, sections=[{"title": "Doubling", "theorems": [DOUBLE]}])
    write_layout(layout, title="Products", format="paper", imports=[imported.name], sections=[
        {"title": "Unrelated result", "theorems": [EVEN]},
        {"title": "Products", "theorems": [PRODUCT], "main": PRODUCT},
    ])
    run(compiler, checked, paper, "--chapter", layout, "--prune", "--graph", graph)
    authored = paper.read_bytes()
    check(b"\\section{Doubling}" in authored and b"\\section{Products}" in authored and
          b"\\section{Unrelated result}" not in authored,
          "Pruning must preserve the imported proof and discard its unrelated section")
    run(compiler, checked, paper, "--chapter", layout, "--prune", "--no-prune")
    check(b"\\section{Unrelated result}" in paper.read_bytes(), "Chapter pruning must turn off explicitly")
    run(compiler, checked, paper, "--focus", PRODUCT, "--focus", EVEN, "--graph", graph)
    check(json.loads(graph.read_bytes())["removed"] == [], "Explicit roots must be combined")
    run(compiler, checked, paper, "--prune", expected=2)
    run(compiler, checked, paper, "--focus", "Examples.unknown", expected=2)
    run(compiler, checked, paper, "--graph", checked, expected=2)

    private_source = work / "GraphHelper.lean"
    private_source.write_text(
        "import Lean\nnamespace GraphHelper\n"
        "theorem double (n : Nat) : 2 ∣ n + n := ⟨n, (Nat.two_mul n).symm⟩\n"
        "private theorem helper (n : Nat) : 2 ∣ n + n := double n\n"
        "theorem chosen (n : Nat) : 2 ∣ n + n := helper n\n"
        "theorem unrelated : 2 ∣ 0 := Nat.dvd_zero 2\n"
        "end GraphHelper\n", encoding="utf-8")
    run(lake, "env", "lean", "--run", "Adapter.lean", checked, private_source)
    run(compiler, checked, paper, "--focus", "GraphHelper.chosen", "--graph", graph)
    check(json.loads(graph.read_bytes())["proofs"] == {
        "GraphHelper.chosen": ["GraphHelper.double"], "GraphHelper.double": [],
    }, "A private helper must lead to the public lemma on which its proof depends")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="proof-graph-", dir=ROOT / "build") as temporary:
        verify(args.compiler.resolve(), args.lake, Path(temporary))
    print("Proof graph, chapter pruning, and controlled English checks passed.")
