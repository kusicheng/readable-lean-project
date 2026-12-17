"""Check reported compiler bugs with the Lean, renderer, and TeX executables."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from tests.tex_content import read_tex
else:
    from tex_content import read_tex


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests" / "fixtures"


def verify_primes(args, work):
    checked = work / "primes.json"
    document = work / "primes.tex"
    subprocess.run([args.lean, "--run", args.adapter, checked, FIXTURES / "PrimedIdentifiers.lean"],
                   cwd=work, check=True)
    subprocess.run([args.compiler, checked, document], cwd=work, check=True)
    latex = read_tex(document)
    for notation in (r"\operatorname{foo^{\prime\prime}}", r"\operatorname{bar^{\prime\prime\prime}}",
                     r"\operatorname{foo^{\prime}}"):
        if notation not in latex:
            raise AssertionError(f"Missing grouped notation {notation}")
    subprocess.run([args.tectonic, *(["--only-cached"] if args.only_cached else []), document.name],
                   cwd=work, check=True)
    if not document.with_suffix(".pdf").read_bytes().startswith(b"%PDF-"):
        raise AssertionError("Primed identifiers did not typeset to PDF")


def verify_unicode_paths(args, work):
    directory = work / "论文"
    directory.mkdir()
    checked = directory / "数学.json"
    output = directory / "🤪.tex"
    checked.write_bytes((work / "primes.json").read_bytes())
    subprocess.run([args.compiler, checked, output], cwd=work, check=True)
    if output.read_bytes() != (work / "primes.tex").read_bytes():
        raise AssertionError("Unicode paths changed the document")

    chapter = directory / "章节.json"
    theorems = [row[0] for row in json.loads(checked.read_bytes())[0]]
    chapter.write_text(json.dumps({"format": "paper", "title": "Test",
                                  "sections": [{"title": "Proofs", "theorems": theorems}]}),
                       encoding="utf-8")
    selected = subprocess.check_output([args.compiler, "--list-chapter", chapter], cwd=work, text=True)
    if selected.splitlines() != theorems:
        raise AssertionError("The compiler did not read the Unicode chapter path")
    abstract = directory / "摘要.txt"
    abstract.write_text("An abstract from a Unicode path.", encoding="utf-8")
    graph = directory / "关系.json"
    subprocess.run([args.compiler, checked, output, "--chapter", chapter,
                    "--graph", graph, "--abstract-file", abstract], cwd=work, check=True)
    if not graph.is_file() or abstract.read_text(encoding="utf-8") not in read_tex(output):
        raise AssertionError("The graph or abstract option lost its Unicode path")


def verify_alternate_universes(args, work):
    module = "AlternateUniverses"
    source = work / f"{module}.lean"
    source.write_bytes((FIXTURES / source.name).read_bytes())
    selections = [(f"{module}.original", f"{module}.renamed"), (f"{module}.pair", f"{module}.reversed")]
    requests = [f"{original}={alternate}" for original, alternate in selections]
    adapter = [args.lean, "--run", args.adapter]
    checked = work / "universes.json"
    env = os.environ.copy()
    env["LEAN_PATH"] = str(work) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")

    subprocess.run([args.lean, "-o", f"{module}.olean", source.name], cwd=work, check=True)
    for input_name in (source.name, module):
        subprocess.run([*adapter, checked, input_name, *requests], cwd=work, env=env, check=True)
        proofs = json.loads(checked.read_bytes())[0]
        if [(proof[0], proof[3]) for proof in proofs] != selections:
            raise AssertionError("The alternate proof source was lost")
    result = subprocess.run([*adapter, checked, module, f"{module}.pair={module}.shared"],
                            cwd=work, env=env, capture_output=True, text=True, encoding="utf-8")
    if result.returncode != 1 or "has a different statement" not in result.stderr:
        raise AssertionError(f"A shared level must not match two independent levels: {result.stderr}")


def verify_public_witness(args, work):
    checked = work / "witness.json"
    output = work / "witness.tex"
    source = FIXTURES / "PublicWitness.lean"
    subprocess.run([args.lean, "--run", args.adapter, checked, source], cwd=work, check=True)
    layout = work / "witness-layout.json"
    theorems = [row[0] for row in json.loads(checked.read_bytes())[0]]
    layout.write_text(json.dumps({"format": "paper", "title": "Test",
                                 "sections": [{"title": "Proofs", "theorems": theorems}]}),
                      encoding="utf-8")
    for flags in ([], ["--chapter", layout]):
        subprocess.run([args.compiler, checked, output, *flags], cwd=work, check=True)
        latex = read_tex(output).replace(r"\left(", "(").replace(r"\right)", ")")
        definitions = latex.split(r"\begin{theorem}", 1)[0]
        equality = r"\operatorname{twice}(n) = n + n"
        if equality not in definitions or r"\operatorname{offset}(n) = n + 7" not in definitions:
            raise AssertionError("A public definition used only in a witness was omitted")
        proofs = [block.split(r"\end{proof}", 1)[0] for block in latex.split(r"\begin{proof}")[1:]]
        if (len(proofs) != 3 or equality not in proofs[0] or
                r"n + n = \operatorname{twice}(n)" not in proofs[1]):
            raise AssertionError("The proof must establish the declared predicate at the witness")
        if any(r"\operatorname{twice}(n) = \operatorname{twice}(n)" in proof for proof in proofs[:2]):
            raise AssertionError("The witness proof narrated a reflexive equation instead of the required equation")


def verify_definition_names(args, work):
    checked = work / "definition-names.json"
    output = work / "definition-names.tex"
    subprocess.run([args.lean, "--run", args.adapter, checked, FIXTURES / "DefinitionNames.lean"],
                   cwd=work, check=True)
    layout = work / "symbols.json"
    selected = [row[0] for row in json.loads(checked.read_bytes())[0]]
    config = {"format": "paper", "title": "Test",
              "sections": [{"title": "Proofs", "theorems": selected}]}
    for symbols, mode in ((None, "automatic"), ({}, "unaliased"),
                          ({"DefinitionNames.x": "x", "DefinitionNames.scale": "s", "y": "y"}, "aliased")):
        flags = []
        if symbols is not None:
            layout.write_text(json.dumps({**config, "symbols": symbols}), encoding="utf-8")
            flags = ["--chapter", layout]
        subprocess.run([args.compiler, checked, output, *flags], cwd=work, check=True)
        latex = read_tex(output)
        style = r"\operatorname" if mode == "unaliased" else r"\mathrm"
        for symbol, value in (("x", 1), ("y", 2)):
            term = f"{style}{{{symbol}}}"
            if f"{term} = {value}" not in latex or f"{symbol} + {term} = {symbol} + {value}" not in latex:
                raise AssertionError(f"The {mode} paper confused the variable {symbol} with its definition")
        if mode == "aliased" and r"s + \mathrm{s}" not in latex:
            raise AssertionError("The explicit function alias still looks like the bound variable")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--tectonic", type=Path, required=True)
    parser.add_argument("--adapter", type=Path, default=ROOT / "Adapter.lean")
    parser.add_argument("--only-cached", action="store_true")
    args = parser.parse_args()
    for name in ("compiler", "lean", "tectonic", "adapter"):
        setattr(args, name, getattr(args, name).resolve())
    with TemporaryDirectory(prefix="lean-to-latex-regressions-") as directory:
        verify_primes(args, Path(directory))
        verify_unicode_paths(args, Path(directory))
        verify_alternate_universes(args, Path(directory))
        verify_public_witness(args, Path(directory))
        verify_definition_names(args, Path(directory))
    print("Compiler issue regressions passed.")


if __name__ == "__main__":
    main()
