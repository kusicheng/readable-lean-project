"""Verify narration of the checked proof that empty and complete digraphs differ."""

import argparse
import copy
import json
from pathlib import Path
import subprocess
import tempfile

from tests.tex_content import read_tex
from tests.verify import PENDING, ROOT, check


def application(tree, name):
    """Find a checked application by its constant, including inside proof annotations."""
    if isinstance(tree, list):
        if tree[:1] == ["a"] and tree[1][:2] == ["c", name]:
            return tree
        for child in tree:
            result = application(child, name)
            if result is not None:
                return result
    return None


def corrupt(target, case):
    comparison = application(target, "ne_of_apply_ne")
    truth = application(comparison, "of_eq_true")
    congruence = application(truth, "congr")
    if case == "vertex hypothesis":
        application(target, "Classical.arbitrary")[-1] = ["u", "missing nonempty witness"]
    elif case == "ordered endpoints":
        relation = application(comparison[4], "Digraph.Adj")
        relation[-1] = ["v", "out-of-scope-endpoint", "value", [], []]
    elif case == "projection field":
        comparison[-1][1][-1][1][2] = "1"
    elif case == "lattice instance":
        application(comparison[5], "Digraph.completeAtomicBooleanAlgebra")[1][1] = "Unrelated.algebra"
    elif case == "false proposition":
        congruence[-2][2][-1] = ["u", "missing evidence for false"]
    elif case == "true proposition":
        congruence[-1][2] = ["u", "missing evidence for true"]
    elif case == "truth values differ":
        truth[-1][2][-1] = ["u", "missing inequality proof"]


def verify(compiler, checked_export, folder):
    checked = json.loads(checked_export.read_bytes())
    target = next(record for record in checked[0] if record[0] == "Digraph.instNontrivialOfNonempty")
    expected_count = len(checked[0])
    output = folder / "digraph.tex"

    def compile_file(path, *flags):
        result = subprocess.run([compiler, path, output, *flags], cwd=ROOT, encoding="utf-8",
                                capture_output=True)
        return result, read_tex(output)

    result, article = compile_file(checked_export)
    check(result.returncode == 0 and f"{expected_count}/{expected_count} proofs complete" in result.stderr,
          result.stderr)
    statement = article.rsplit(r"\begin{theorem}", 1)[-1]
    expected = ["two distinct directed graphs", "edgeless\\,digraph", "complete\\,digraph",
                "(v,v)\\) is false", "(v,v)\\) is true", "Equal inputs give equal results under"]
    check(all(phrase in statement for phrase in expected), "The proof must show the two truth values at v")
    result, expanded = compile_file(checked_export, "--proof-budget", "10000")
    check(result.returncode == 0 and PENDING not in expanded and "mathrm{False}" in expanded, result.stderr)
    cases = ["vertex hypothesis", "ordered endpoints", "projection field", "lattice instance",
             "false proposition", "true proposition", "truth values differ"]
    for case in cases:
        damaged = copy.deepcopy(checked)
        corrupt(damaged[0][checked[0].index(target)][2], case)
        input_path = folder / "damaged.json"
        input_path.write_text(json.dumps(damaged, ensure_ascii=False), encoding="utf-8")
        result, article = compile_file(input_path)
        check(result.returncode == 1 and PENDING in article.rsplit(r"\begin{theorem}", 1)[-1]
              and f"{expected_count - 1}/{expected_count} proofs complete" in result.stderr,
              f"The compiler must reject damaged evidence for {case}.\n{result.stderr}")
    return len(cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("export", type=Path, help="Adapter output for Mathlib/Combinatorics/Digraph/Basic.lean")
    arguments = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="digraph-", dir=ROOT / "build") as workspace:
        count = verify(arguments.compiler.resolve(), arguments.export.resolve(), Path(workspace))
    print(f"Directed graph narration passed in two detail modes and rejected {count} damaged proofs.")
