"""Exercise the extracted native package without installing into the real home."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from xml.etree import ElementTree
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]


def verify(package, workspace, offline):
    compiler = package / "bin" / ("lean-to-latex.exe" if os.name == "nt" else "lean-to-latex")
    source = package / "share/lean-to-latex/Development.lean"

    def run(*argv, status=0, env=None):
        proc = subprocess.run([compiler, *argv], cwd=workspace, capture_output=True, env=env)
        if proc.returncode != status:
            raise AssertionError((argv, proc.returncode, proc.stdout, proc.stderr))
        return proc.stdout

    def request(*argv, status=0):
        reply = json.loads(run(*argv, "--json", status=status))
        assert reply["status"] == ["complete", "partial", "error"][status], reply
        return reply

    assert run("--version").strip() == b"lean-to-latex 0.2.0"
    project = workspace / "trusted project"
    project.mkdir()
    run("install-skill", "both", "--project", project)
    codex = project / ".agents/skills/lean-to-latex"
    claude = project / ".claude/skills/lean-to-latex"
    assert (codex / "SKILL.md").read_bytes() == (claude / "SKILL.md").read_bytes()
    assert b"$lean-to-latex" in (codex / "agents/openai.yaml").read_bytes()
    assert not (claude / "agents").exists()
    (claude / "SKILL.md").write_text("Local notes")
    run("install-skill", "claude", "--project", project, status=2)
    assert (claude / "SKILL.md").read_text() == "Local notes"
    run("install-skill", "other", status=2)
    run("install-skill", "codex", env=dict(os.environ, HOME=str(workspace), USERPROFILE=str(workspace)))
    personal = workspace / ".agents/skills/lean-to-latex/SKILL.md"
    assert str(compiler.resolve()) in personal.read_text(encoding="utf-8")
    assert not (workspace / ".claude").exists()

    original = source.read_bytes()
    example = project / "Example & test.lean"
    example.write_bytes(original)
    target = workspace / "first draft"
    result = request("paper", example, "--out", target, *(["--offline"] if offline else []))
    assert Path(result["pdf"]).read_bytes().startswith(b"%PDF-")
    assert b"3/3 proofs complete" in Path(result["log"]).read_bytes()
    assert len(json.loads(Path(result["checked"]).read_bytes())[0]) == 3
    tex = Path(result["tex"])
    draft = tex.read_bytes()
    assert b"\\begin{proof}" in draft
    request("explain", example, "--out", target, status=2)
    assert tex.read_bytes() == draft
    focused = request("explain", example, "--focus", "Examples.two_dvd_double_mul")
    graph = json.loads(Path(focused["graph"]).read_bytes())
    assert graph["removed"] == ["Examples.even_of_two_dvd"]
    assert graph["proofs"]["Examples.two_dvd_double_mul"] == ["Examples.two_dvd_double"]
    assert focused["pdf"] is None
    again = request("explain", example)
    assert Path(again["tex"]).read_bytes() == draft
    assert example.read_bytes() == original
    partial = request("explain", ROOT / "tests/fixtures/EqualityDecisions.lean",
                      "--out", workspace / "partial", status=1)
    assert b"unrendered equations" in Path(partial["log"]).read_bytes()
    invalid = project / "invalid.lean"
    invalid.write_text("theorem broken : False := True.intro\n")
    error = request("paper", invalid, status=2)
    assert error["stage"] == "lean" and Path(error["log"]).is_file()
    assert "pdf" not in error
    assert request("explain", example, "--project", project, status=2)["stage"] == "arguments"
    (project / "lakefile.toml").write_text('name = "portableProof"\n')
    lake = request("explain", example, "--project", project)
    assert Path(lake["tex"]).read_bytes() == draft

    vsix, = package.glob("*.vsix")
    with ZipFile(vsix) as archive:
        manifest = ElementTree.fromstring(archive.read("extension.vsixmanifest"))
        package_json = json.loads(archive.read("extension/package.json"))
        assert manifest.find(".//{*}Identity").get("Version") == package_json["version"] == "0.2.0"
        assert not package_json["capabilities"]["untrustedWorkspaces"]["supported"]
        assert b"shell: false" in archive.read("extension/extension.js")
    assert not list(package.rglob("lean-to-latex.cpp"))
    print("Portable package, partial coverage, graph, skill installs and VSIX passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    package = args.package.resolve()
    with TemporaryDirectory(dir=package.parent, prefix="portable-") as work:
        verify(package, Path(work), args.offline)
