"""Check reusable chapter headers through selection, Lean export, and rendering."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from tests.tex_content import read_tex
from tests.verify import ROOT, check


DOUBLE = "Examples.two_dvd_double"
EVEN = "Examples.even_of_two_dvd"
PRODUCT = "Examples.two_dvd_double_mul"


def write(path, data):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text(json.dumps(data) + "\n", encoding="utf-8")


def run(*command, expected=0):
    result = subprocess.run(command, cwd=ROOT, capture_output=True, encoding="utf-8")
    check(result.returncode == expected,
          f"Expected status {expected} from {command!r}:\n{result.stdout}\n{result.stderr}")
    return result


def verify_imported_chapter(compiler, lake, tmp):
    base = tmp / "headers" / "base.json"
    left = tmp / "headers" / "left" / "left.json"
    right = tmp / "more" / "right.json"
    main = tmp / "main.json"
    title = "Equality for multiplication by two"
    glossary = [{"term": "Factor witness", "definition": "A factor proves divisibility."}]
    write(base, {"title": "Standalone title", "format": "chapter",
                 "introduction": "Standalone introduction.",
                 "terminology": {"witness": "factor witness"},
                 "prerequisites": {"Nat.two_mul": title}, "glossary": glossary,
                 "sections": ["sections/base.json"]})
    write(base.parent / "sections" / "base.json",
          {"title": "Doubling", "theorems": [DOUBLE], "main": DOUBLE})
    write(left, {"imports": ["../base.json"],
                 "sections": [{"title": "Even numbers", "theorems": [EVEN]}]})
    repeated_imports = ["../headers/left/../base.json"]
    if base.with_name("BASE.JSON").exists():
        repeated_imports.append("../headers/BASE.JSON")
    write(right, {"imports": repeated_imports, "glossary": glossary})
    write(main, {"title": "A reusable paper", "format": "paper",
                 "introduction": "Introduction to the combined paper.",
                 "imports": ["headers/left/left.json", "more/right.json"],
                 "sections": [{"title": "Products", "theorems": [PRODUCT], "main": PRODUCT}]})
    selections = run(compiler, "--list-chapter", main).stdout.splitlines()
    check(selections == [DOUBLE, EVEN, PRODUCT], "Unexpected flattened selections")
    checked = tmp / "checked.json"
    run(lake, "env", "lean", "--run", "Adapter.lean", checked, "proofs/Development.lean", *selections)
    output = tmp / "paper.tex"
    run(compiler, checked, output, "--chapter", main)
    paper = read_tex(output)
    headings = [r"\section{" + item + "}" for item in ("Doubling", "Even numbers", "Products")]
    positions = [paper.index(heading) for heading in headings]
    check(positions == sorted(positions), "Imported sections are out of order")
    check(r"\title{A reusable paper}" in paper and "Introduction to the combined paper." in paper
          and "Standalone title" not in paper and "Standalone introduction." not in paper,
          "The combined paper must use the root layout's front matter")
    check(paper.count("A factor proves divisibility.") == 1 and title in paper and "With factor witness" in paper,
          "The imported shared glossary, prerequisite title, and controlled term must appear")
    check(paper.count(r"\begin{proof}") == 3
          and r"\paperlink{theorem:1}{Theorem~\ref{theorem:1}}" in paper,
          "The complete paper must retain the imported main and cite it from the later proof")

    def reject(change, message):
        write(tmp / "invalid.json", {"title": "Invalid combination",
                                     "imports": ["headers/base.json"], **change})
        result = run(compiler, "--list-chapter", tmp / "invalid.json", expected=2)
        check(message in result.stderr, f"Expected error {message!r}:\n{result.stderr}")

    write(tmp / "cycle.json", {"imports": ["invalid.json"]})
    reject({"imports": ["cycle.json"]}, "Cyclic chapter import")
    reject({"imports": ["absent.json"]}, "Cannot read chapter input")
    reject({"imports": "headers/base.json"}, "Expected an array of chapter imports")
    reject({"sections": [{"title": "Duplicate proof", "theorems": [DOUBLE]}]},
           f"Duplicate chapter theorem {DOUBLE}")
    reject({"glossary": [{"term": "Factor witness", "definition": "A different definition."}]},
           "Conflicting glossary term Factor witness")
    reject({"terminology": {"witness": "another witness"}}, "Conflicting terminology for witness")
    reject({"prerequisites": {"Nat.two_mul": "Another label"}}, "Conflicting prerequisite title for Nat.two_mul")
    write(tmp / "symbols.json", {"symbols": {"Presentation.operation": "F"}})
    import_symbols = {"imports": ["headers/base.json", "symbols.json"]}
    reject({**import_symbols, "symbols": {"Presentation.operation": "G"}},
           "Conflicting mathematical symbol for Presentation.operation")
    reject({**import_symbols, "symbols": {"Presentation.otherOperation": "F"}},
           "Duplicate mathematical symbol F")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--lake", default="lake")
    arguments = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="chapter-imports-", dir=ROOT / "build") as workspace:
        verify_imported_chapter(arguments.compiler.resolve(), arguments.lake, Path(workspace))
    print("Chapter imports rendered once, in order, and rejected invalid combinations.")
