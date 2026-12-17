"""Verify that formatting generated LaTeX preserves tokens and paragraph boundaries."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from tests.verify import ROOT, check


def verify(compiler, lean, work):
    checked = work / "checked.json"
    fixture = ROOT / "tests/fixtures/ReaderPaper.lean"
    subprocess.run([lean, "--run", ROOT / "Adapter.lean", checked, fixture], cwd=work, check=True)
    abstract = work / "abstract.txt"
    abstract.write_text("We counted 25% of the values. "
                        "A long sentence with many ordinary words demonstrates how the compiler "
                        "wraps text and keeps an escaped ampersand & and a pair of braces {}.",
                        encoding="utf-8")

    def render(name, *flags, include_abstract=True, source=checked):
        tex = work / name
        options = ["--abstract-file", abstract] if include_abstract else []
        subprocess.run([compiler, source, tex, *options, *flags],
                       check=True, cwd=work, capture_output=True)
        return tex.read_text(encoding="utf-8")

    formatted = render("formatted.tex")
    check(formatted == render("repeat.tex"), "Formatting must be deterministic")
    check(formatted == render("old-option.tex", "--format-tex"),
          "The previous formatting option must remain compatible")
    preamble, new_body = formatted.split("\\begin{document}\n")
    check(r"\newcommand{\paperanchor}" in preamble and r"\newcommand{\paperlink}" in preamble,
          "The formatted document lost its navigation macros")
    check("    We counted 25\\% of the values.\n    A long sentence" in new_body
          and r"\&" in new_body and r"\{\}" in new_body, "Escaped prose was formatted incorrectly")
    check("\n  \\begin{proof}\n    " in new_body and "\n  \\end{proof}\n" in new_body,
          "Proofs should have separate indented bodies")
    reader = render("reader.tex", "--reader")
    check(reader == render("reader-explicit.tex", "--reader", "--format-tex")
          and "\n  \\begin{proof}\n    " in reader, "The reader edition should format by default")
    outline_checked = work / "outline.json"
    subprocess.run([lean, "--run", ROOT / "Adapter.lean", outline_checked,
                    ROOT / "proofs/Development.lean"], cwd=work, check=True)
    outline = render("outline.tex", "--outline", include_abstract=False, source=outline_checked)
    check("\n  \\begin{proof}\n    " in outline and
          outline == render("outline-repeat.tex", "--outline", include_abstract=False,
                            source=outline_checked),
          "Outline output should format by default and remain deterministic")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="tex-source-") as directory:
        verify(args.compiler.resolve(), args.lean.resolve(), Path(directory))
    print("Source formatting, protected TeX tokens, and deterministic output passed.")
