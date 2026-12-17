"""Verify the contradiction in a checked export of Mathlib's ordered compositions."""

import argparse
import copy
import json
from pathlib import Path
import re
import subprocess
import tempfile

from tests.tex_content import read_tex
from tests.verify import PENDING, ROOT, check


TARGET = "Composition.disjoint_range"
NEEDED_TYPES = {"lt_irrefl", "List.monotone_sum_take"}


def typed_applications(tree):
    if not isinstance(tree, list):
        return
    if tree[:1] == ["a"] and tree[1][:1] == ["c"]:
        head = tree[1]
        if head[1] in NEEDED_TYPES and len(head) > 5 and head[5][:1] == ["resultType"]:
            yield tree
    for child in tree:
        yield from typed_applications(child)


def verify(compiler, export, workspace):
    checked = json.loads(export.read_bytes())
    index = next(i for i, record in enumerate(checked[0]) if record[0] == TARGET)
    number_of_proofs = len(checked[0])
    output = workspace / "composition.tex"

    def render(path, status):
        result = subprocess.run([compiler, path, output], cwd=ROOT, encoding="utf-8", capture_output=True)
        check(result.returncode == status, f"Unexpected status from the Composition renderer\n{result.stderr}")
        return read_tex(output), result.stderr

    article, log = render(export, 0)
    check(PENDING not in article and f"{number_of_proofs}/{number_of_proofs} proofs complete" in log,
          "All selected composition proofs must render")
    check(not re.search(r"\b[A-Za-z]_\{\d+\}_\{\d+\}", article),
          "Repeated indexed binder names must not produce double subscripts")
    sites = list(typed_applications(checked[0][index][2]))
    check({site[1][1] for site in sites} == NEEDED_TYPES,
          "Both applications inside the anonymous function need their checked result types")

    missing_type = copy.deepcopy(checked)
    for site in typed_applications(missing_type[0][index][2]):
        site[1].pop(5)
    damaged = workspace / "missing-type.json"
    damaged.write_text(json.dumps(missing_type), encoding="utf-8")
    article, log = render(damaged, 1)
    check(PENDING in article and "unrendered conclusion of lt_irrefl" in log,
          "Removing the inferred type must leave a visible gap")

    for site in sites:
        if site[1][1] == "List.monotone_sum_take":
            site[-1] = ["u", "missing comparison of the two indices"]
    damaged = workspace / "missing-comparison.json"
    damaged.write_text(json.dumps(checked), encoding="utf-8")
    article, log = render(damaged, 1)
    check(PENDING in article and f"{number_of_proofs}/{number_of_proofs} proofs complete" not in log,
          "Types alone must not replace the missing inequality proof")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("export", type=Path, help="Checked export of Enumerative/Composition.lean")
    arguments = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="composition-", dir=ROOT / "build") as temporary:
        verify(arguments.compiler.resolve(), arguments.export.resolve(), Path(temporary))
    print("Ordered composition narration passed and rejected both damaged exports.")
