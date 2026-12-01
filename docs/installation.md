# Install Lean to LaTeX

Download the archive for your machine from the [0.1.0 release](https://github.com/kusicheng/readable-lean-project/releases/tag/v0.1.0). Extract it into a directory you own. It includes the compiler, Lean and Lake 4.19.0, Tectonic 0.17.0, and a Lean example. Tectonic downloads TeX resources the first time it needs them. The release includes `SHA256SUMS` for checking downloads.

| System | Archive suffix |
|---|---|
| Windows x64 | `windows-x64.zip` |
| Linux x64 | `linux-x64.tar.gz` |
| Linux ARM64 | `linux-arm64.tar.gz` |
| macOS Intel | `macos-x64.tar.gz` |
| macOS Apple Silicon | `macos-arm64.tar.gz` |

## Windows

In PowerShell, run these commands from the directory containing the downloaded ZIP.

```powershell
Expand-Archive .\lean-to-latex-0.1.0-windows-x64.zip -DestinationPath .
Set-Location .\lean-to-latex-0.1.0-windows-x64
.\toolchains\lean\bin\lean.exe --run share/lean-to-latex/Adapter.lean checked.json share/lean-to-latex/Development.lean
.\bin\lean-to-latex.exe checked.json divisibility.tex
.\toolchains\tectonic\tectonic.exe divisibility.tex
```

## Linux and macOS

Use the archive suffix from the table. The commands below show the Linux x64 download.

```sh
tar -xzf lean-to-latex-0.1.0-linux-x64.tar.gz
cd lean-to-latex-0.1.0-linux-x64
./toolchains/lean/bin/lean --run share/lean-to-latex/Adapter.lean checked.json share/lean-to-latex/Development.lean
./bin/lean-to-latex checked.json divisibility.tex
./toolchains/tectonic/tectonic divisibility.tex
```

The compiler reports `3/3 proofs complete`. Open `divisibility.pdf` in the extracted directory.

For a Lean project with imports, run `lake env lean --run` from that project's root and give it the packaged `share/lean-to-latex/Adapter.lean` path. Use the packaged Lake executable for a project on Lean 4.19.0. Build the project's dependencies as usual. [Compile a file in a Lake project](https://github.com/kusicheng/readable-lean-project/blob/v0.1.0/docs/configuration.md#compile-a-file-in-another-lake-project)
