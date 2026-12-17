"""Verify the controlled proof wording through Lean and the compiler CLI."""

import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from tests.tex_content import tex_content
from tests.verify import ROOT, check


def proof_bodies(document):
    return re.findall(r"\\begin\{proof\}\s*(.*?)\\end\{proof\}", document, re.S)


def verify(compiler, lean, work):
    checked = work / "checked.json"
    fixture = ROOT / "tests" / "fixtures" / "ControlledEnglish.lean"
    subprocess.run([lean, "--run", ROOT / "Adapter.lean", checked, fixture], cwd=work, check=True)
    author_text = "Hence we obtain a proof. Consider the following case."
    abstract = work / "abstract.txt"
    abstract.write_text(author_text, encoding="utf-8")

    def render(source, name, *flags, expected=0):
        output = work / name
        result = subprocess.run([compiler, source, output, "--abstract-file", abstract, *flags],
                                cwd=work, capture_output=True, text=True, encoding="utf-8")
        check(result.returncode == expected, result.stderr)
        return output.read_bytes()

    baseline = tex_content(render(checked, "plain.tex").decode("utf-8"))
    flag = "--controlled-english"
    controlled = render(checked, "controlled.tex", flag)
    check(controlled == render(checked, "repeat.tex", flag), "Controlled English output changed between runs")
    paper = tex_content(controlled.decode("utf-8"))
    check(author_text in paper, "The dictionary rewrote the author's abstract")
    protected = r"\\\(.*?\\\)|\\\[.*?\\\]|\\paperlink\{[^}]+\}\{[^}]+\}"
    check(re.findall(protected, paper, re.S) == re.findall(protected, baseline, re.S),
          "The dictionary changed formulas or clickable citations")

    calculation, _, ordinary, strong, signs, cases = proof_bodies(paper)
    check("Notice that evaluating the two sides gives" in calculation,
          "The calculation did not use the new observation wording")
    for body, method, step in ((ordinary, "induction", r"\item[Induction step.]"),
                               (strong, "strong induction", r"\emph{Induction step.}")):
        check(f"We prove the claim by {method} on" in body and
              body.index("Base case.") < body.index(step) < body.index("For the induction hypothesis, assume"),
              f"The {method} labels or induction hypothesis are out of order")
    check(r"m_{1} \le m \implies m_{1} \le m_{1} + 1" in strong,
          "Strong induction lost the range of its hypothesis")
    wlog = "Without loss of generality, consider the nonnegative case."
    check(signs.index(r"\iff 0 \le -i \cdot -i") < signs.index(wlog) < signs.index(r"Fix \(n\)"),
          "WLOG must follow the symmetry argument and introduce the nonnegative case")
    check(wlog not in cases and "The two cases are exhaustive." in cases and "Thus" in cases,
          "An ordinary case split must retain its branches and conclusion")
    check(wlog not in baseline and "Notice that" not in baseline and r"\emph{Successor step.}" in baseline,
          "The optional vocabulary changed the default wording")

    records = json.loads(checked.read_bytes())
    square = next(row for row in records[0] if row[0] == "ControlledEnglish.squares_nonnegative")
    call = square[2][4][2]
    check(call[0] == "a" and call[1][:2] == ["c", "Int.wlog_sign"], "Unexpected shape for the checked sign proof")
    call[3] = ["u", "missing sign symmetry"]
    damaged = work / "missing-symmetry.json"
    damaged.write_text(json.dumps(records), encoding="utf-8")
    incomplete = render(damaged, "missing-symmetry.tex", flag, expected=1)
    check(wlog not in tex_content(incomplete.decode("utf-8")),
          "WLOG was emitted even though the symmetry proof was missing")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="controlled-english-") as directory:
        verify(args.compiler.resolve(), args.lean.resolve(), Path(directory))
    print("Controlled English, checked sign reduction, and induction passed.")


if __name__ == "__main__":
    main()
