"""Build the portable Codex/Claude skill and the dependency-free editor VSIX."""

import argparse
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
SKILL = ROOT / "skills/lean-to-latex"
EDITOR = ROOT / "editors/vscode"
SKILL_VERSION = "0.1.0"


def archive(path, files):
    with ZipFile(path, "w") as out:
        for name, value in sorted(files.items()):
            data = value.read_bytes() if isinstance(value, Path) else value.encode()
            entry = ZipInfo(name)
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            out.writestr(entry, data.replace(b"\r\n", b"\n"), compress_type=ZIP_DEFLATED)
    with ZipFile(path) as check:
        if check.testzip() is not None:
            raise RuntimeError(f"Corrupt client package {path}")
    return path


def build(output):
    output.mkdir(parents=True, exist_ok=True)
    skill = archive(output / f"lean-to-latex-skill-{SKILL_VERSION}.zip", {
        "lean-to-latex/SKILL.md": SKILL / "SKILL.md",
        "lean-to-latex/agents/openai.yaml": SKILL / "agents/openai.yaml",
        "lean-to-latex/LICENSE": ROOT / "LICENSE",
    })
    meta = json.loads((EDITOR / "package.json").read_bytes())
    version = meta["version"]
    manifest = f"""<?xml version="1.0" encoding="utf-8"?>
<PackageManifest Version="2.0.0" xmlns="http://schemas.microsoft.com/developer/vsx-schema/2011">
  <Metadata>
    <Identity Language="en-US" Id="{meta['name']}" Version="{version}" Publisher="{meta['publisher']}" />
    <DisplayName>{meta['displayName']}</DisplayName>
    <Description xml:space="preserve">{meta['description']}</Description>
    <Categories>Other</Categories>
    <License>extension/LICENSE.txt</License>
    <Properties>
      <Property Id="Microsoft.VisualStudio.Code.Engine" Value="{meta['engines']['vscode']}" />
      <Property Id="Microsoft.VisualStudio.Code.ExtensionKind" Value="workspace" />
      <Property Id="Microsoft.VisualStudio.Services.Links.Source" Value="{meta['repository']['url']}" />
    </Properties>
  </Metadata>
  <Installation><InstallationTarget Id="Microsoft.VisualStudio.Code" /></Installation>
  <Dependencies />
  <Assets>
    <Asset Type="Microsoft.VisualStudio.Code.Manifest" Path="extension/package.json" Addressable="true" />
    <Asset Type="Microsoft.VisualStudio.Services.Content.Details" Path="extension/README.md" Addressable="true" />
    <Asset Type="Microsoft.VisualStudio.Services.Content.License" Path="extension/LICENSE.txt" Addressable="true" />
  </Assets>
</PackageManifest>
"""
    types = """<?xml version="1.0" encoding="utf-8"?>
<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">
  <Default Extension="json" ContentType="application/json" />
  <Default Extension="js" ContentType="application/javascript" />
  <Default Extension="md" ContentType="text/markdown" />
  <Default Extension="txt" ContentType="text/plain" />
  <Default Extension="vsixmanifest" ContentType="text/xml" />
</Types>
"""
    vsix = archive(output / f"lean-to-latex-{version}.vsix", {
        "[Content_Types].xml": types,
        "extension.vsixmanifest": manifest,
        "extension/LICENSE.txt": ROOT / "LICENSE",
        **{"extension/" + name: EDITOR / name for name in ("package.json", "extension.js", "README.md")},
    })
    return skill, vsix


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    for artifact in build(parser.parse_args().output):
        print(artifact)
