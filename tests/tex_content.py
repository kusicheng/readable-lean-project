"""Read generated TeX for assertions that are independent of source wrapping."""

import re


def tex_content(text):
    preamble, marker, body = text.partition("\\begin{document}\n")
    if not marker:
        return text
    body = re.sub(r"(?<!\\)%\r?\n[ \t]*", "", body)
    return preamble + marker + "\n\n".join(
        " ".join(paragraph.split()) for paragraph in re.split(r"\n[ \t]*\n", body)
    )


def read_tex(path, encoding="utf-8"):
    return tex_content(path.read_text(encoding=encoding))
