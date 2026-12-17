"""Verify the compact rendering of checked equality transport."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

if __package__:
    from tests.tex_content import read_tex
else:
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from tex_content import read_tex


SUMMARY = "Applying the same function to both sides of "


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def render(compiler, checked, workspace, budget=None, expected=0):
    output = workspace / "equality-transport.tex"
    options = ["--proof-budget", str(budget)] if budget is not None else []
    process = subprocess.run([compiler, checked, output, *options], capture_output=True,
                             encoding="utf-8", cwd=workspace)
    check(process.returncode == expected, process.stderr)
    return re.findall(r"\\begin\{proof\}\s*(.*?)\\end\{proof\}", read_tex(output), re.S)


def verify_fixture(compiler, checked, workspace):
    result = render(compiler, checked, workspace, budget=0)
    check(len(result) == 3, "Expected three complete equality proofs")
    check(SUMMARY in result[0] and r"\operatorname{count}" in result[0],
          "Expected the projection to be applied to both sides")
    check(SUMMARY in result[1] and r"\mathit{transform}" in result[1],
          "Expected an arbitrary local function to work too")
    check(SUMMARY not in result[2] and r"\mathit{left} = \mathit{middle}" in result[2]
          and r"\mathit{right} = \mathit{middle}" in result[2],
          "A chain using two hypotheses must explain both premises")
    expanded = render(compiler, checked, workspace, budget=100000)
    check(all(SUMMARY not in proof for proof in expanded), "Expanded output must retain the transport")


def find_application(node, name):
    if not isinstance(node, list) or not node:
        return None
    if node[0] == "a" and node[1][:2] == ["c", name]:
        return node
    children = node[2:] if node[0] == "p" else node[1:]
    for child in children:
        result = find_application(child, name)
        if result is not None:
            return result
    return None


def verify_partitions(compiler, checked, workspace):
    result = render(compiler, checked, workspace)
    check(len(result) == 13, "Expected all thirteen partition proofs")
    proof = result[1]
    check(proof.index("Forward implication.") < proof.index(SUMMARY)
          < proof.index("Reverse implication.") < proof.index(r"\paperlink{theorem:1}"),
          "The proof must present the congruence before the cited reverse implication")
    check("agrees under transport" not in proof, "Kernel transport should stay out of this compact proof")

    source = checked.read_bytes()
    for rule, slot, label in (("Eq.casesOn", 6, "major equality"),
                              ("Eq.ndrec", 7, "symmetry proof"),
                              ("Eq.ndrec", 5, "reflexivity branch")):
        damaged = json.loads(source)
        record = next(row for row in damaged[0] if row[0] == "Nat.Partition.ext_iff")
        application = find_application(record[2], rule)
        check(application is not None, f"Expected {rule} in the checked proof")
        application[slot] = ["u", f"Missing {label}"]
        variant = workspace / "damaged-equality-transport.json"
        variant.write_text(json.dumps(damaged), encoding="utf-8")
        incomplete = render(compiler, variant, workspace, expected=1)[1]
        check(SUMMARY not in incomplete and "pending" in incomplete,
              f"Removing {label} must leave the argument pending")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("partitions", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="congruence-", dir=args.fixture.resolve().parent) as folder:
        workspace = Path(folder)
        verify_fixture(args.compiler.resolve(), args.fixture.resolve(), workspace)
        verify_partitions(args.compiler.resolve(), args.partitions.resolve(), workspace)
    print("Equality transport proof cases and three damaged controls passed")
