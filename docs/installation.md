# Install Lean to LaTeX

Download the archive for your machine from the [0.2.0 release](https://github.com/kusicheng/readable-lean-project/releases/tag/v0.2.0). Extract it into a directory you own. It includes the compiler, Lean and Lake 4.19.0, Tectonic 0.17.0, and a Lean example. Tectonic downloads TeX resources the first time it needs them. The release includes `SHA256SUMS` for checking downloads.

| System | Archive suffix |
|---|---|
| Windows x64 | `windows-x64.zip` |
| Linux x64 | `linux-x64.tar.gz` |
| Linux ARM64 | `linux-arm64.tar.gz` |
| macOS Intel | `macos-x64.tar.gz` |
| macOS Apple Silicon | `macos-arm64.tar.gz` |

## First run

Run only Lean files and Lake projects you trust. Lean source can execute programs. No separate Python or Node installation is needed for the portable commands.

On Windows, run these commands in PowerShell in the download directory.

```powershell
Expand-Archive .\lean-to-latex-0.2.0-windows-x64.zip -DestinationPath .
Set-Location .\lean-to-latex-0.2.0-windows-x64
.\bin\lean-to-latex.exe paper share/lean-to-latex/Development.lean
```

On Linux and macOS, use the matching archive suffix from the table.

```sh
tar -xzf lean-to-latex-0.2.0-linux-x64.tar.gz
cd lean-to-latex-0.2.0-linux-x64
./bin/lean-to-latex paper share/lean-to-latex/Development.lean
```

The example reports `3/3 proofs complete`. Open the printed PDF path. Its directory also contains editable `proof.tex`, the exported evidence in `checked.json`, local theorem dependencies in `graph.json`, and stage logs. Each run creates a new directory beside the input. Supply `--out NEW_DIR` to choose another location. List options with `./bin/lean-to-latex --help`.

## Codex and Claude Code

The archive includes skill **0.1.0** for both clients. Run one command from the extracted package. On Windows use `.\bin\lean-to-latex.exe` for the executable.

```sh
./bin/lean-to-latex install-skill both
```

Choose `codex` or `claude` in place of `both` for one client. This copies instructions to [Codex user skills](https://developers.openai.com/codex/skills/) under `~/.agents/skills/lean-to-latex` and [Claude Code skills](https://code.claude.com/docs/en/skills) under `~/.claude/skills/lean-to-latex`. Personal installs record the executable path. Keep the extracted folder in place. The installer refuses to overwrite an existing skill. To update, review and move the previous skill folder first.

For a shared project add `--project PATH_TO_REPOSITORY`. For manual installation, extract the [skill ZIP](https://github.com/kusicheng/readable-lean-project/releases/download/v0.2.0/lean-to-latex-skill-0.1.0.zip) into the client's skills directory. Project and manual installs require the package's `bin` on PATH. Start a new client session in your project.

- In Codex, enter `$lean-to-latex Explain Examples.two_dvd_double_mul in Development.lean and identify its dependencies.`
- In Claude Code, enter `/lean-to-latex Build a paper from Development.lean and flag any missing steps.`

The skill reads the compiler output and checks it against the source. Its commentary remains separate from the generated paper. The local compiler needs no model API key. The selected client has its own data handling and account requirements.

## VS Code

In **Extensions**, select **Install from VSIX** and choose `lean-to-latex-0.2.0.vsix` in the extracted folder. Alternatively run the following command.

```sh
code --install-extension lean-to-latex-0.2.0.vsix
```

Set `leanToLatex.compilerPath` to the absolute path of the executable in `bin` or add that directory to PATH. Open a saved Lean file in a trusted workspace. Run **Lean to LaTeX: Explain Proof** for editable LaTeX or **Lean to LaTeX: Build Paper (PDF)** for both files. Enable `leanToLatex.useLake` for an already built project opened at its root. Set `leanToLatex.offline` to use only cached TeX resources.

## Local commands and JSON

```sh
./bin/lean-to-latex explain share/lean-to-latex/Development.lean --focus Examples.two_dvd_double_mul --json
./bin/lean-to-latex paper share/lean-to-latex/Development.lean --paper "Divisibility" --offline --json
```

Both commands use the reader edition and controlled English. For imports, add `--project DIR` with the root of a trusted Lean 4.19 Lake project whose dependencies have been built. The package does not include Mathlib. [Chapter and compiler options](https://github.com/kusicheng/readable-lean-project/blob/v0.2.0/docs/configuration.md)

The local interface returns one JSON object on stdout with `--json`. No server or listening port is needed.

| Exit | Status | What to read |
|---|---|---|
| 0 | `complete` | `tex`, `graph`, `checked`, `log` and `pdf` contain absolute paths. For `explain`, `pdf` is null. |
| 1 | `partial` | The same paths are available. Inspect the render log and document for omissions. |
| 2 | `error` | Read `stage`, `error` and the diagnostic `log` path if available. A typesetting failure leaves the LaTeX beside the log. |

The focused example keeps the target and its doubling lemma. The graph lists the unrelated theorem in `removed`. Complete coverage describes the renderer. Check the original assumptions, admissions and generated prose before publication.

## Verifying the package

Compare the archive's SHA-256 digest with the release's `SHA256SUMS`. For the installed executable compare `Get-FileHash .\bin\lean-to-latex.exe` on Windows with `COMPILER.sha256`, or run `shasum -a 256 -c COMPILER.sha256` on macOS and `sha256sum -c COMPILER.sha256` on Linux. The package ships the compiled C++ renderer and a readable Lean adapter. A machine owner can replace local files. Keep your trusted copy of the release checksum separate.
