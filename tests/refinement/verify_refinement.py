"""Exercise the abstract generator without API credentials or network access."""

from contextlib import redirect_stderr, redirect_stdout
from io import BytesIO, StringIO
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
from urllib.error import HTTPError


from tests.verify import ROOT
sys.path.insert(0, str(ROOT / "scripts"))
import refine_abstract as refinement


PAPER = r"""\title{Divisibility}
\maketitle
\begin{abstract}
Earlier editorial material.
\end{abstract}
\section*{Prerequisites}
Unrelated prerequisite text.
\begin{lemma}[{A doubled natural number}]\label{theorem:1}
Let \(n\) be a natural number. Then \(2\) divides \(n+n\).
\end{lemma}

\begin{proof}
Private proof text with a witness.
\end{proof}

\begin{theorem}\label{theorem:2}
This unfinished statement should stay local.
\end{theorem}

\begin{proof}
An explanation of this step is pending.
\end{proof}

\begin{corollary}\label{theorem:3}
Zero is divisible by two.
\end{corollary}

\begin{proof}
Apply Lemma 1 to zero.
\end{proof}
\end{document}
"""
DRAFT = "The paper shows that the sum of a natural number with itself is divisible by two."
RESPONSES = {
    "openai": {
        "status": "completed",
        "output": [{"type": "reasoning"}, {
            "type": "message", "role": "assistant",
            "content": [{"type": "output_text", "text": DRAFT}],
        }],
    },
    "openrouter": {"choices": [{"finish_reason": "stop", "message": {"content": DRAFT}}]},
    "anthropic": {"stop_reason": "end_turn", "content": [{"type": "text", "text": DRAFT}]},
}


class RefineAbstractTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.paper = Path(self.directory.name) / "compiler.tex"
        self.output = self.paper.with_name("abstract.txt")
        self.original = PAPER.replace("\n", "\r\n").encode()
        self.paper.write_bytes(self.original)

    def arguments(self, provider):
        return [str(self.paper), str(self.output), "--provider", provider, "--model", "fixture-model"]

    def test_preview_uses_only_title_and_complete_statements(self):
        preview = StringIO()
        with redirect_stdout(preview), patch.object(refinement, "request_json") as send:
            self.assertEqual(refinement.main([str(self.paper), "--preview"]), 0)
            send.assert_not_called()
        data = json.loads(preview.getvalue())
        self.assertEqual(data["prompt"], refinement.PROMPT)
        self.assertEqual(data["context"]["title_latex"], "Divisibility")
        self.assertEqual([entry["result"] for entry in data["context"]["results"]], ["Lemma 1", "Corollary 3"])
        first = data["context"]["results"][0]
        self.assertEqual(first["caption_latex"], "A doubled natural number")
        self.assertIn("divides", first["statement_latex"])
        for private in ("Private proof text", "unfinished statement", "Earlier editorial", "prerequisite text"):
            self.assertNotIn(private, preview.getvalue())

    def test_formatted_paper(self):
        formatted = PAPER.replace(
            r"\begin{lemma}[{A doubled natural number}]\label{theorem:1}",
            "\\begin{lemma}[{A doubled natural\n  number}]%\n  \\label{theorem:1}",
        ).replace("An explanation of this step is pending.",
                  "An explanation of this\n  step is pending.")
        formatted = "\n".join("  " + line if line else "" for line in formatted.split("\n"))
        self.assertEqual(refinement.extract_context(formatted), refinement.extract_context(PAPER))

    def test_three_provider_contracts(self):
        for provider, response in RESPONSES.items():
            with self.subTest(provider=provider):
                url, key_name = refinement.PROVIDERS[provider]
                environment = {key_name: "fixture-secret", "ANTHROPIC_WORKSPACE_ID": "wrkspc_fixture"}
                with patch.dict(refinement.os.environ, environment, clear=True), \
                        patch.object(refinement.request, "build_opener") as build_opener:
                    opener = build_opener.return_value
                    opener.open.return_value = BytesIO(json.dumps(response).encode())
                    self.assertEqual(refinement.main(self.arguments(provider)), 0)
                    api_request = opener.open.call_args.args[0]
                    self.assertEqual(api_request.full_url, url)
                    self.assertEqual(api_request.method, "POST")
                    self.assertEqual(api_request.get_header("Authorization"), "Bearer fixture-secret")
                    self.assertIsInstance(build_opener.call_args.args[0], refinement.NoRedirect)
                    self.assertNotIn(b"fixture-secret", api_request.data)
                    payload = json.loads(api_request.data)
                    self.assertEqual(payload["model"], "fixture-model")
                    if provider == "openai":
                        self.assertFalse(payload["store"])
                        self.assertEqual(payload["instructions"], refinement.PROMPT)
                        context = payload["input"]
                    else:
                        context = payload["messages"][-1]["content"]
                        if provider == "anthropic":
                            self.assertEqual(payload["system"], refinement.PROMPT)
                            self.assertEqual(api_request.get_header("Anthropic-version"), "2026-10-21")
                            self.assertEqual(api_request.get_header("Anthropic-workspace-id"), "wrkspc_fixture")
                        else:
                            self.assertEqual(payload["messages"][0]["content"], refinement.PROMPT)
                    self.assertEqual(json.loads(context), refinement.extract_context(PAPER))
                self.assertEqual(self.output.read_bytes(), (DRAFT + "\n").encode("utf-8"))
                self.assertEqual(self.paper.read_bytes(), self.original)

    def test_provider_error_preserves_earlier_draft(self):
        self.output.write_bytes(b"An approved abstract.\n")
        problem = HTTPError("https://api.openai.com/v1/responses", 401, "fixture-secret", {}, BytesIO())
        errors = StringIO()
        with patch.dict(refinement.os.environ, {"OPENAI_API_KEY": "fixture-secret"}, clear=True), \
                patch.object(refinement.request, "build_opener") as build_opener, redirect_stderr(errors):
            build_opener.return_value.open.side_effect = problem
            self.assertEqual(refinement.main(self.arguments("openai")), 1)
        self.assertIn("HTTP 401", errors.getvalue())
        self.assertNotIn("fixture-secret", errors.getvalue())
        self.assertEqual(self.output.read_bytes(), b"An approved abstract.\n")
        self.assertEqual(self.paper.read_bytes(), self.original)

    def test_reject_incomplete_or_marked_up_response(self):
        responses = [
            {"choices": [{"finish_reason": "length", "message": {"content": DRAFT}}]},
            {"choices": [{"finish_reason": "stop", "message": {"content": r"\input{draft.tex}"}}]},
            {"choices": [{"finish_reason": "stop", "message": {"content": "Abstract\n" + DRAFT}}]},
            {"choices": [{"finish_reason": "stop", "message": {"content": f"**{DRAFT}**"}}]},
        ]
        for response in responses:
            with self.subTest(response=response):
                with patch.dict(refinement.os.environ, {"OPENROUTER_API_KEY": "fixture-secret"}, clear=True), \
                        patch.object(refinement, "request_json", return_value=response), redirect_stderr(StringIO()):
                    self.assertEqual(refinement.main(self.arguments("openrouter")), 1)
                self.assertFalse(self.output.exists())

    def test_reject_missing_key_and_overwrite_of_input_paper(self):
        with patch.dict(refinement.os.environ, {}, clear=True), \
                patch.object(refinement, "request_json") as send, redirect_stderr(StringIO()):
            self.assertEqual(refinement.main(self.arguments("openai")), 1)
            self.output = self.paper
            self.assertEqual(refinement.main(self.arguments("openai")), 1)
            send.assert_not_called()
        self.assertEqual(self.paper.read_bytes(), self.original)


if __name__ == "__main__":
    unittest.main()
