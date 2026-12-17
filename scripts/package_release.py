"""Stage a native release archive and exercise it from a fresh extraction."""

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from package_clients import build as build_clients


ROOT = Path(__file__).resolve().parents[1]
LEAN_TAG = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":")[1]
LEAN_VERSION = LEAN_TAG.removeprefix("v")
TECTONIC_VERSION = "0.17.0"
# Lean 4.19.0 predates GitHub's asset digests. The sizes are from its release.
PLATFORMS = {
    "windows-x64": ("windows", ".zip", 478683633, "x86_64-pc-windows-msvc",
                    "f61ce51f0b0ade1015b7de7ef368541c5424e9756ecbd0d7af97d6d48030845f"),
    "linux-x64": ("linux", ".tar.zst", 343842845, "x86_64-unknown-linux-musl",
                  "8533d07f9ccbd7a65824b9e0459041bca34af1eb33daba48f59215593753a3b7"),
    "linux-arm64": ("linux_aarch64", ".tar.zst", 335030192, "aarch64-unknown-linux-musl",
                    "b10954a95404f3ab2328d2fa59a5ebab8e657f893fab096f98be8db7c0c979b8"),
    "macos-x64": ("darwin", ".tar.zst", 335065416, "x86_64-apple-darwin",
                  "7c90ef5b6ddb1eb1937e4337add5237b79338e4b9676459fa91187d24d6cdf80"),
    "macos-arm64": ("darwin_aarch64", ".tar.zst", 329275227, "aarch64-apple-darwin",
                    "a3f1cac7c5678f01661a92212f58480ae3b0634115d880dbc59e2953ded45667"),
}


def run(*args, cwd=None, capture=False):
    return subprocess.run(
        args, cwd=cwd, check=True, stdout=subprocess.PIPE if capture else None,
    ).stdout


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def download(url, target, *, size=None, digest=None):
    def valid(path):
        return (path.is_file() and path.stat().st_size > 0
                and (size is None or path.stat().st_size == size)
                and (digest is None or sha256(path) == digest))

    if not valid(target):
        partial = target.with_name(target.name + ".part")
        run("curl", "--fail", "--location", "--silent", "--show-error", "--retry", "3",
            "--output", partial, url)
        if not valid(partial):
            raise RuntimeError(f"Unexpected download contents for {target.name}")
        partial.replace(target)
    return target


def extract(archive, destination):
    destination.mkdir(parents=True, exist_ok=True)
    run("cmake", "-E", "tar", "xf", archive, cwd=destination)


def executable(directory, name):
    return directory / (name + ".exe" if os.name == "nt" else name)


def smoke_test(package, work, offline):
    data = package / "share" / "lean-to-latex"
    compiler = executable(package / "bin", "lean-to-latex")
    lean = executable(package / "toolchains" / "lean" / "bin", "lean")
    lake = executable(lean.parent, "lake")
    tectonic = executable(package / "toolchains" / "tectonic", "tectonic")
    version = run(lean, "--version", capture=True).decode().strip()
    if f"version {LEAN_VERSION}," not in version:
        raise RuntimeError(f"Unexpected bundled Lean version: {version}")
    run(lake, "--version")
    if run(tectonic, "--version", capture=True).decode().strip() != f"Tectonic {TECTONIC_VERSION}":
        raise RuntimeError("Unexpected bundled Tectonic version")
    work.mkdir()
    run(lean, "--run", data / "Adapter.lean", "checked.json", data / "Development.lean", cwd=work)
    checked = json.loads((work / "checked.json").read_text(encoding="utf-8"))
    if len(checked[0]) != 3:
        raise RuntimeError("Expected three checked proofs from the packaged example")
    run(compiler, "checked.json", "divisibility.tex", cwd=work)
    run(compiler, "checked.json", "repeated.tex", cwd=work)
    latex = (work / "divisibility.tex").read_bytes()
    if latex != (work / "repeated.tex").read_bytes() or b"\\begin{proof}" not in latex:
        raise RuntimeError("Packaged translation did not yield stable LaTeX proofs")
    run(tectonic, *(["--only-cached"] if offline else []), "divisibility.tex", cwd=work)
    if not (work / "divisibility.pdf").read_bytes().startswith(b"%PDF-"):
        raise RuntimeError("Packaged Tectonic did not produce a PDF")
    run(sys.executable, "-B", ROOT / "tests" / "verify_issue_regressions.py",
        "--compiler", compiler, "--lean", lean, "--tectonic", tectonic,
        "--adapter", data / "Adapter.lean", *(["--only-cached"] if offline else []), cwd=work)
    run(sys.executable, "-B", ROOT / "tests/packaging/verify_portable.py", package,
        *(["--offline"] if offline else []), cwd=work)
    if os.environ.get("GITHUB_ACTIONS") or shutil.which("node"):
        run("node", ROOT / "tests/packaging/verify_editor.js", ROOT / "editors/vscode/extension.js",
            compiler, work / "editor", cwd=work)


def package(build, output, downloads, offline=False):
    system = {"Darwin": "macos", "Linux": "linux", "Windows": "windows"}[platform.system()]
    arch = {"amd64": "x64", "x86_64": "x64", "aarch64": "arm64", "arm64": "arm64"}[
        platform.machine().lower()
    ]
    target = f"{system}-{arch}"
    lean_platform, lean_suffix, lean_size, tectonic_platform, tectonic_digest = PLATFORMS[target]
    windows = system == "windows"
    suffix = ".zip" if windows else ".tar.gz"
    lean_name = f"lean-{LEAN_VERSION}-{lean_platform}"
    tectonic_name = f"tectonic-{TECTONIC_VERSION}-{tectonic_platform}{suffix}"
    lean_file = lean_name + lean_suffix
    lean_base = f"https://github.com/leanprover/lean4/releases/download/{LEAN_TAG}"
    tex_base = f"https://github.com/tectonic-typesetting/tectonic/releases/download/tectonic%40{TECTONIC_VERSION}"
    downloads.mkdir(parents=True, exist_ok=True)
    if offline:
        for name in (lean_file, tectonic_name, f"lean-{LEAN_VERSION}-LICENSE", f"lean-{LEAN_VERSION}-LICENSES"):
            if not (downloads / name).is_file():
                raise RuntimeError(f"Missing cached dependency {name}")
        if (downloads / lean_file).stat().st_size != lean_size or sha256(downloads / tectonic_name) != tectonic_digest:
            raise RuntimeError("Cached toolchain verification failed")
    lean_archive = download(f"{lean_base}/{lean_file}", downloads / lean_file, size=lean_size)
    tex_archive = download(f"{tex_base}/{tectonic_name}", downloads / tectonic_name, digest=tectonic_digest)

    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="pkg-", dir=output.parent) as temporary:
        temp = Path(temporary)
        stage = temp / "stage"
        run("cmake", "--install", build, "--config", "Release", "--prefix", stage)
        banner = run(executable(stage / "bin", "lean-to-latex"), "--version", capture=True).decode().strip()
        version = re.fullmatch(r"lean-to-latex (\d+\.\d+\.\d+)", banner)
        if not version:
            raise RuntimeError(f"Unexpected compiler version: {banner}")
        version = version[1]
        tag = os.environ.get("GITHUB_REF_NAME") if os.environ.get("GITHUB_REF_TYPE") == "tag" else None
        if tag and tag != f"v{version}":
            raise RuntimeError(f"Tag {tag} does not match compiler version {version}")

        staged_package = stage.rename(temp / f"lean-to-latex-{version}-{target}")
        _, editor = build_clients(output)
        shutil.copyfile(editor, staged_package / editor.name)
        binary = executable(staged_package / "bin", "lean-to-latex")
        binary.chmod(0o555)
        (staged_package / "COMPILER.sha256").write_text(
            f"{sha256(binary)}  bin/{binary.name}\n", encoding="ascii")
        shutil.copyfile(ROOT / "docs" / "installation.md", staged_package / "INSTALL.md")
        toolchains = staged_package / "toolchains"
        extract(lean_archive, toolchains)
        lean_root = (toolchains / lean_name).rename(toolchains / "lean")
        for name in ("LICENSE", "LICENSES"):
            url = f"https://raw.githubusercontent.com/leanprover/lean4/{LEAN_TAG}/{name}"
            license_file = download(url, downloads / f"lean-{LEAN_VERSION}-{name}")
            shutil.copyfile(license_file, lean_root / name)
        extract(tex_archive, toolchains / "tectonic")

        archive = temp / (staged_package.name + suffix)
        if windows:
            run("cmake", "-E", "tar", "cf", archive, "--format=zip", staged_package.name, cwd=temp)
        else:
            run("cmake", "-E", "tar", "czf", archive, staged_package.name, cwd=temp)
        unpacked = temp / "clean"
        extract(archive, unpacked)
        clean = unpacked / staged_package.name
        if sha256(executable(clean / "bin", "lean-to-latex")) != sha256(binary):
            raise RuntimeError("Extracted compiler checksum mismatch")
        smoke_test(clean, temp / "smoke", offline)
        release_asset = output / archive.name
        archive.replace(release_asset)
        print(f"Verified {release_asset.name} ({release_asset.stat().st_size:,} bytes)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--downloads", type=Path, required=True)
    parser.add_argument("--offline", action="store_true", help="Use cached toolchains and TeX resources")
    args = parser.parse_args()
    package(args.build.resolve(), args.output.resolve(), args.downloads.resolve(), args.offline)
