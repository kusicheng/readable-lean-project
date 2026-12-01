# Create and import chapters

A chapter layout is JSON that selects and organizes checked Lean declarations. Use a layout on its own or import it into a larger paper. Keep layouts alongside the Lean project that owns the proofs. The repository uses the `chapter/` directory.

## Create your own chapter

Write and check your Lean proofs first. Use their full declaration names, including any namespace, in the layout. This example uses the repository's three divisibility proofs so you can try the commands before substituting your own input. [Lean source](../proofs/Development.lean)

1. Save this layout as `chapter/my-divisibility.json`. It can render on its own and will also supply the first section of a larger paper.

   ```json
   {
     "format": "paper",
     "title": "Divisibility by two",
     "sections": [
       {
         "title": "The doubling lemma",
         "theorems": [
           {
             "theorem": "Examples.two_dvd_double",
             "role": "lemma",
             "title": "A doubled natural number is divisible by two"
           }
         ]
       }
     ]
   }
   ```

2. Save the combined layout as `chapter/my-paper.json`. Its second section includes a proof that uses the imported lemma. The optional `main` must name the last result in the final local section. It gives `--prune` a result to keep. [Pruning engine](pruning-engine.md)

   ```json
   {
     "format": "paper",
     "title": "Divisibility and evenness",
     "introduction": "We use a doubling lemma to study divisibility by two.",
     "imports": ["my-divisibility.json"],
     "sections": [
       {
         "title": "Consequences for even numbers",
         "theorems": [
           "Examples.even_of_two_dvd",
           "Examples.two_dvd_double_mul"
         ],
         "main": "Examples.two_dvd_double_mul"
       }
     ]
   }
   ```

3. Run these PowerShell commands from the repository root with Lean 4.19.0, CMake, Ninja and a C++17 compiler available. `--list-chapter` prints the exact selections from the combined layout for the Lean adapter.

   ```powershell
   cmake -S . -B build/cli -G Ninja
   cmake --build build/cli
   $compiler = ".\build\cli\lean-to-latex.exe"
   $layout = "chapter/my-paper.json"
   $selections = @(& $compiler --list-chapter $layout)
   lake env lean --run Adapter.lean build/cli/custom.json proofs/Development.lean @selections
   & $compiler build/cli/custom.json build/cli/custom.tex --chapter $layout
   ```

   The compiler reports `3/3 proofs complete`. The final proof cites the doubling lemma in the first section. To build the smaller layout on its own, set `$layout` to `chapter/my-divisibility.json` and rerun the selection, export and render commands with `standalone.json` and `standalone.tex` as output filenames. [Bash example](configuration.md#select-results-and-sections-with-a-layout)

For your own Lean project, run the adapter from that project's root. Use paths to the built compiler and `Adapter.lean`, replace `proofs/Development.lean` with your source file, and list the declarations you want in `theorems`. Each entry can be a name or an object with a `theorem` name and optional `role` (`theorem`, `lemma` or `corollary`) and `title`. A section may also have an `introduction`. The compiler escapes titles and introductions as text. [External Lean project setup](configuration.md#compile-a-file-in-another-lake-project)

## Combine layouts across Lean modules

For selections defined in several modules, build them with Lake and pass their comma-separated module names as one argument in place of the source filename. The bundled incidence and first-moment layout uses `lake build CombinatoricsPapers` and the module argument `proofs.Incidence580,proofs.FirstMoment580`. The imports combine document layouts. Lean's module system supplies the checked declarations separately. [Combined layout](../chapter/incidence-and-first-moment.json)

- Relative import paths resolve from the layout that lists them. The compiler visits imports in array order, recursively adds their sections before the importing file's own sections, and loads a shared layout once.
- The outer file supplies the document title, format and introduction. Use `"format": "paper"` for an article with the top-level introduction as its abstract. The default format is `"chapter"`. Imported sections keep their own introductions and main results. The compiler merges `symbols`, `prerequisites`, `terminology` and `glossary` across layouts.
- Keep a selected result and its supporting results in the same section or put the supporting results in earlier sections. The compiler orders proofs within each section so dependencies come first. References to selected proofs in later sections produce an error.
- Each selected theorem belongs to one section. A repeated theorem from distinct layouts, a metadata conflict, a missing file or an import cycle produces an error. A `sections` entry can also be a relative path to a JSON file containing one section object.

[Example with symbols and prerequisite titles](../chapter/firstmoment580.json) · [Chapter import verification](../tests/document/verify_chapter_imports.py)
