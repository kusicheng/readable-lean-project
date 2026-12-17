"""Check descriptive citations and verified grouping through the paper CLI."""

import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from tests.verify import PENDING, ROOT, check


DOUBLE = "ReaderPaper.double_even"
EQUAL_SUMMANDS = "ReaderPaper.equal_summands_even"
LOGIC = "ReaderPaper.logic_reduction"
HAMILTONIAN_MAP = "SimpleGraph.Walk.IsHamiltonian.map"
DOUBLE_TITLE = "Evenness of a doubled sum"
PRODUCT_TITLE = "Two copies form a product"
APPENDIX = r"\section*{Prerequisite details}"
REWRITE_APPENDIX = r"\subsection*{Rewrite details}"
LEGACY_PREREQUISITES = r"\subsection*{Prerequisites}"
LOGIC_NOTE = "The logical rewrites here use"
PROOF = re.compile(r"\\begin\{proof\}(.*?)\\end\{proof\}", re.S)
LINK = re.compile(r"\\paperlink\{([^{}]+)\}\{")
TARGET = re.compile(r"\\(?:label|paperlineanchor)\{([^{}]+)\}")
REWRITE_LINK = re.compile(r"\\paperlink\{(rewrite:[^{}]+)\}\{rewrite details\}")
REWRITE_TARGET = re.compile(r"\\paperlineanchor\{(rewrite:[^{}]+)\}")


def prerequisite(name):
    return "premise:" + name.encode().hex()


def proof_source(contents):
    """Compare proof content independently of indentation and line wrapping."""
    text = contents.decode("utf-8")
    text = re.sub(r"(?<!\\)%\r?\n[ \t]*", "", text)
    return " ".join(text.split())


def render(compiler, checked, output, *flags, expected=0):
    result = subprocess.run([compiler, checked, output, *flags], cwd=ROOT, capture_output=True,
                            text=True, encoding="utf-8")
    check(result.returncode == expected,
          f"{output.name} returned {result.returncode} instead of {expected}\n{result.stderr}")
    return output.read_bytes(), result.stderr


def validate_reader_paper(text, total):
    proofs = PROOF.findall(text)
    check(len(proofs) == total and PENDING not in text, f"Expected {total} complete proofs")
    check(text.rindex(r"\end{proof}") < text.index(APPENDIX), "Prerequisite details must follow the proofs")
    check(LEGACY_PREREQUISITES not in text, "The reader edition repeated its details before the proofs")
    linked = set(LINK.findall(text))
    missing = linked - set(TARGET.findall(text))
    check(linked and not missing, f"Reader edition lost PDF link targets: {sorted(missing)}")
    check(all(r"Prerequisite~P\ref" not in proof for proof in proofs),
          "A proof asks the reader to identify a prerequisite by number")
    return proofs


def validate_rewrite_details(text, proofs):
    body = "\n".join(proofs)
    references = set(REWRITE_LINK.findall(body))
    check(LOGIC_NOTE not in body, "The proof body should point to its rewrite details")
    if not references:
        check(REWRITE_APPENDIX not in text and not REWRITE_TARGET.search(text),
              "The paper has an appendix entry without a corresponding proof")
        return {}
    check(REWRITE_APPENDIX in text and text.rindex(r"\end{proof}") < text.index(APPENDIX)
          < text.index(REWRITE_APPENDIX), "Rewrite details should follow the proofs and their prerequisites")
    parts = REWRITE_TARGET.split(text.split(REWRITE_APPENDIX, 1)[1])[1:]
    notes = dict(zip(parts[::2], parts[1::2]))
    check(set(notes) == references and len(notes) * 2 == len(parts),
          "Every rewrite link should open exactly one appendix entry")
    check(all(LOGIC_NOTE in note for note in notes.values()),
          "Each rewrite entry should explain which logical rules were used")
    return notes


def omit_logic_evidence(proof):
    if proof[:1] == ["a"] and isinstance(proof[1], list) and proof[1][:2] == ["c", "implies_true"]:
        proof[:] = ["u", "missing logical equality evidence"]
        return True
    return any(omit_logic_evidence(child) for child in proof if isinstance(child, list))


def is_application(proof, constant):
    return (len(proof) >= 2 and proof[0] == "a" and isinstance(proof[1], list)
            and proof[1][:2] == ["c", constant])


def omit_reflexive_tail(proof):
    if (len(proof) == 8 and is_application(proof, "Eq.trans")
            and is_application(proof[3], "Eq") and proof[5][:2] == ["c", "True"]):
        congruence, tail = proof[6:]
        if (congruence[:1] == ["p"] and is_application(congruence[2], "congrArg")
                and tail[:1] == ["p"] and is_application(tail[2], "eq_self")):
            proof[7] = ["u", "missing reflexive tail"]
            return True
    return any(omit_reflexive_tail(child) for child in proof if isinstance(child, list))


def verify_fixture(compiler, lean, work):
    checked = work / "checked.json"
    fixture = ROOT / "tests" / "fixtures" / "ReaderPaper.lean"
    subprocess.run([lean, "--run", ROOT / "Adapter.lean", checked, fixture], cwd=work, check=True)
    layout = work / "chapter.json"
    layout.write_text(json.dumps({
        "format": "paper",
        "title": "Reading deductions in order",
        "prerequisites": {"Nat.two_mul": PRODUCT_TITLE},
        "sections": [{"title": "Checked examples", "theorems": [
            {"theorem": DOUBLE, "title": DOUBLE_TITLE, "role": "lemma"}, EQUAL_SUMMANDS, LOGIC,
        ]}],
    }), encoding="utf-8")
    chapter = ["--chapter", layout]

    old_bytes, _ = render(compiler, checked, work / "numbered.tex", *chapter)
    old = proof_source(old_bytes)
    old_proofs = PROOF.findall(old)
    check(len(old_proofs) == 3 and old.index(LEGACY_PREREQUISITES) < old.index(r"\begin{proof}"),
          "The ordinary edition must keep its prerequisite list before the proofs")
    check(REWRITE_APPENDIX not in old, "The ordinary edition should retain its original rewrite layout")
    check(r"\paperlink{theorem:1}{Lemma~\ref{theorem:1}}" in old_proofs[1],
          "The ordinary edition must keep its numbered lemma link")

    output, diagnostics = render(compiler, checked, work / "reader.tex", *chapter, "--reader")
    duplicate, _ = render(compiler, checked, work / "duplicate.tex", *chapter, "--reader")
    check(output == duplicate, "Reader builds are not byte-identical")
    check(diagnostics.count("(compact)") == 3, "The reader edition must use compact steps by default")
    paper = proof_source(output)
    doubling, equal_summands, logic = validate_reader_paper(paper, 3)
    check(re.search(r"\\paperlink\{" + prerequisite("Nat.two_mul") + r"\}\{(?:\\emph\{)?" + PRODUCT_TITLE,
                    doubling, re.I), "The proof should link the chapter's descriptive prerequisite title")
    check(re.search(r"\\paperlink\{theorem:1\}\{(?:\\emph\{)?" + DOUBLE_TITLE, equal_summands, re.I),
          "The later proof should link the titled earlier lemma by name")
    check(all(term in equal_summands for term in (r"2 \mid n + n", r"n = m", r"2 \mid n + m")),
          "The cited local result, the equality licensing substitution, and the conclusion must remain visible")

    references = REWRITE_LINK.findall(logic)
    notes = validate_rewrite_details(paper, [doubling, equal_summands, logic])
    check(len(references) == 1, "A verified logical rewrite should have a grouped justification")
    rule = prerequisite("implies_true")
    conclusion = r"p \implies q \implies \mathrm{True}"
    check(conclusion in logic and logic.index(conclusion) < REWRITE_LINK.search(logic).start()
          and rule not in logic,
          "The shared conclusion should be visible before the grouped rewrite references")
    check(LINK.findall(notes[references[0]]).count(rule) == 1,
          "Repeated applications of the same logical rewrite should share one linked justification")
    check(logic.count(".") < old_proofs[2].count("."),
          "The reader edition should need fewer sentences for the checked logical argument")

    expanded, expanded_diagnostics = render(compiler, checked, work / "expanded.tex", *chapter,
                                            "--reader", "--proof-budget", "9999")
    expanded_text = proof_source(expanded)
    validate_rewrite_details(expanded_text, validate_reader_paper(expanded_text, 3))
    check(expanded_diagnostics.count("(expanded)") == 3, "An explicit proof budget must override the default")

    graph = work / "focused.json"
    focused, _ = render(compiler, checked, work / "focused.tex", *chapter, "--reader", "--focus",
                        EQUAL_SUMMANDS, "--graph", graph)
    check(json.loads(graph.read_bytes()) == {
        "roots": [EQUAL_SUMMANDS], "proofs": {DOUBLE: [], EQUAL_SUMMANDS: [DOUBLE]}, "removed": [LOGIC],
    }, "Reader focus must retain the checked dependency and remove the unrelated result")
    focused_text = proof_source(focused)
    focused_proofs = validate_reader_paper(focused_text, 2)
    validate_rewrite_details(focused_text, focused_proofs)
    check(r"n = m" in focused_proofs[1], "Focus concealed the local condition used by the proof")

    records = json.loads(checked.read_bytes())
    damaged_proof = next(row for row in records[0] if row[0] == LOGIC)[2]
    check(omit_logic_evidence(damaged_proof), "The fixture did not contain its expected logical equality evidence")
    damaged = work / "missing-evidence.json"
    damaged.write_text(json.dumps(records), encoding="utf-8")
    incomplete, _ = render(compiler, damaged, work / "missing-evidence.tex", *chapter, "--reader", expected=1)
    incomplete_text = proof_source(incomplete)
    validate_rewrite_details(incomplete_text, PROOF.findall(incomplete_text))
    check(LOGIC_NOTE not in incomplete_text and PENDING in incomplete_text,
          "Reader grouping concealed a missing proof argument")


def verify_hamiltonian(compiler, checked, work):
    export = json.loads(checked.read_bytes())
    records = export[0]
    check(len(records) == 17 and records[0][0] == HAMILTONIAN_MAP,
          "Expected the full Hamiltonian export")
    legacy, _ = render(compiler, checked, work / "hamiltonian-numbered.tex")
    reader, _ = render(compiler, checked, work / "hamiltonian-reader.tex", "--reader")
    reader_text = proof_source(reader)
    proofs = validate_reader_paper(reader_text, len(records))
    validate_rewrite_details(reader_text, proofs)
    displays = re.compile(r"\\begin\{readerformula\}(.*?)\\end\{readerformula\}", re.S)
    check(any(r"\sum_" in formula for formula in displays.findall(proofs[6])),
          "The length calculation in Lemma 7 should display its sum")
    check(any(r"\iff" in formula for formula in displays.findall(proofs[10])),
          "The long equivalence in Theorem 11 should have its own display")
    proof = proofs[0]
    baseline = PROOF.findall(proof_source(legacy))[0]
    numbered = r"Prerequisite~P\ref"
    check(numbered in baseline, "The corpus sample should show the original numbered prerequisite problem")
    check("bijective" in proof and "Hamiltonian path" in proof,
          "The map proof lost the governing hypothesis or conclusion")
    count_link = prerequisite("List.count_map_of_injective")
    check(count_link in LINK.findall(proof),
          "The count-preservation argument must retain its source link")
    count_sentence = proof.split(count_link, 1)[1].split(".", 1)[0]
    check(r"\operatorname{vertex\,sequence}(p)" in count_sentence and r"f(x)" in count_sentence
          and " in place of its parameter " not in count_sentence,
          "The count formula should carry the visible specialization")
    surjectivity = (r"\paperlink{" + prerequisite("Function.Surjective.forall")
                    + r"}{\emph{checking every value via a surjective map}}")
    check(surjectivity + " (for each target value, choose a preimage under " in proof,
          "The named surjectivity link should explain the reduction to preimages")
    check("= (1 = 1)" in baseline and "= (1 = 1)" not in proof
          and prerequisite("eq_self") not in LINK.findall(proof),
          "The grouped calculation should fold the reflexive comparison with True")
    check(re.search(r"\\operatorname\{count\}\(f\(x\),[^.]*?\) = 1", proof),
          "The count equal to one must remain visible after folding the comparison")

    check(omit_reflexive_tail(records[0][2]), "The map proof did not contain its expected reflexive equality")
    damaged = work / "hamiltonian-no-tail.json"
    damaged.write_text(json.dumps(export), encoding="utf-8")
    incomplete, _ = render(compiler, damaged, work / "hamiltonian-no-tail.tex",
                           "--reader", "--focus", HAMILTONIAN_MAP, expected=1)
    incomplete_text = proof_source(incomplete)
    validate_rewrite_details(incomplete_text, PROOF.findall(incomplete_text))
    check(PENDING in incomplete_text, "The calculation concealed missing evidence for the reflexive comparison")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--hamiltonian-checked", type=Path, help="Run the corpus assertions on a full checked export.")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="reader-paper-") as temporary:
        work = Path(temporary)
        verify_fixture(args.compiler.resolve(), args.lean.resolve(), work)
        if args.hamiltonian_checked:
            verify_hamiltonian(args.compiler.resolve(), args.hamiltonian_checked.resolve(), work)
    print("Reader citations, checked grouping, and focused proof coverage passed.")


if __name__ == "__main__":
    main()
