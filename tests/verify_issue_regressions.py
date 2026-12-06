"""Check reported compiler bugs with the Lean, renderer, and TeX executables."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests" / "fixtures"


def verify_primes(args, work):
    checked = work / "primes.json"
    document = work / "primes.tex"
    subprocess.run([args.lean, "--run", args.adapter, checked, FIXTURES / "PrimedIdentifiers.lean"],
                   cwd=work, check=True)
    subprocess.run([args.compiler, checked, document], cwd=work, check=True)
    latex = document.read_text(encoding="utf-8")
    for notation in (r"\operatorname{foo^{\prime\prime}}", r"\operatorname{bar^{\prime\prime\prime}}",
                     r"\operatorname{foo^{\prime}}"):
        if notation not in latex:
            raise AssertionError(f"Missing grouped notation {notation}")
    subprocess.run([args.tectonic, *(["--only-cached"] if args.only_cached else []), document.name],
                   cwd=work, check=True)
    if not document.with_suffix(".pdf").read_bytes().startswith(b"%PDF-"):
        raise AssertionError("Primed identifiers did not typeset to PDF")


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
    print("Compiler issue regressions passed.")


if __name__ == "__main__":
    main()
