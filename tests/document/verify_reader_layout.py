"""Verify pagination and appendix word spacing in a generated Hamiltonian reader PDF."""

import argparse
from contextlib import closing
from pathlib import Path
import re

import pypdfium2 as pdf
import pypdfium2.raw as raw

from tests.document.verify_pdf_navigation import WORD_PAIR, indexed_text


def verify(path):
    pages = []
    gaps = {"P44": 0.0, "P48": 0.0}
    entry = None
    with closing(pdf.PdfDocument(path)) as document:
        for page_number in range(len(document)):
            with closing(document[page_number]) as page, closing(page.get_textpage()) as text_page:
                page_text = indexed_text(text_page)
                pages.append(page_text)
                for line in re.finditer(r"[^\r\n]+", page_text):
                    heading = re.match(r"(P\d+)\.", line[0])
                    if heading:
                        entry = heading[1]
                    if entry not in gaps:
                        continue
                    for pair in WORD_PAIR.finditer(line[0]):
                        left = line.start() + pair.end(1) - 1
                        right = line.start() + pair.start(2)
                        em = raw.FPDFText_GetFontSize(text_page, left)
                        gap = text_page.get_charbox(right)[0] - text_page.get_charbox(left)[2]
                        gaps[entry] = max(gaps[entry], gap / em)

    problems = []
    for label, gap in gaps.items():
        if not 0 < gap <= 1.5:
            problems.append(f"{label} measured {gap:.2f} em between prose words (limit 1.5 em)")

    # The conclusion can share a page with the proof or end the preceding page.
    # Follow the printed statement across real page boundaries in either case.
    text = "\f".join(pages)
    statement = re.search(r"(?m)^Theorem 11\b(.*?)^Proof\.", text, re.S)
    conclusion = re.search(r"\bThen\b(.*?=\s*1\s*\)\s*\.)", statement[1], re.S) if statement else None
    if not conclusion or "is a Hamiltonian cycle" not in " ".join(conclusion[1].split()):
        problems.append("The displayed Hamiltonian-cycle conclusion of Theorem 11 was not found")
    elif "\f" in conclusion[0]:
        problems.append("Theorem 11 separates its conclusion from its introductory 'Then' at a page break")
    if problems:
        raise ValueError("\n".join(problems))
    return gaps


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    gaps = verify(parser.parse_args().pdf)
    print("Theorem 11 keeps its conclusion together. Maximum appendix word gaps: " +
          ", ".join(f"{label} {gap:.2f} em" for label, gap in gaps.items()))
