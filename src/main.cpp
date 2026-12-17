#include "cli/portable.hpp"
#include "narration/narration.hpp"
#include "document/proof_graph.hpp"
#include "document/tex_source.hpp"

#include <charconv>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr char usage[] =
    "Portable package (trusted Lean inputs only):\n"
    "  lean-to-latex explain FILE.lean [--out NEW_DIR] [--json]\n"
    "  lean-to-latex paper FILE.lean [--out NEW_DIR] [--json] [--offline]\n"
    "  Both accept --project LAKE_DIR, --focus NAME, --paper TITLE, --chapter FILE,\n"
    "  --abstract-file FILE, --proof-budget N, --threshold N, --prune or --no-prune.\n"
    "  lean-to-latex install-skill codex|claude|both [--project DIR]\n\n"
    "Usage: lean-to-latex INPUT.json OUTPUT.tex [--chapter FILE | --paper TITLE | --outline]\n"
    "       lean-to-latex --list-chapter FILE\n"
    "       lean-to-latex --help | --version\n"
    "\n"
    "  --paper TITLE        Set the article title (default: Mathematical proofs).\n"
    "  --outline            Reproduce the original numbered-step outline.\n"
    "  --chapter FILE       Use the sections and selections in a JSON layout.\n"
    "  --list-chapter FILE  Print the declarations selected by a layout.\n"
    "  --graph FILE         Write the checked proof dependency graph as JSON.\n"
    "  --prune              Keep proofs that support focused or chapter main results.\n"
    "  --no-prune           Keep every exported proof, including when --focus is set.\n"
    "  --focus NAME         Keep this result and its dependencies (repeatable).\n"
    "  --controlled-english  Apply the project's proof prose dictionary.\n"
    "  --reader             Group checked deductions and use descriptive citations in a paper.\n"
    "  --abstract-file FILE  Use a reviewed plain-English paper abstract.\n"
    "  --threshold N        Set the display threshold for a formula (default 5).\n"
    "  --proof-budget N     Set the detail budget in paper mode (default 24).\n"
    "  --proof-weights KEY=N,...  Override weights for hypothesis, application,\n"
    "                             rewrite, binding, branch, or certificate.\n";

bool samePath(const std::filesystem::path& left, const std::filesystem::path& right) {
    std::error_code ignored;
    return std::filesystem::equivalent(left, right, ignored) ||
           std::filesystem::weakly_canonical(std::filesystem::absolute(left)) ==
               std::filesystem::weakly_canonical(std::filesystem::absolute(right));
}

std::string readAbstract(const std::filesystem::path& path) {
    constexpr std::size_t maxSize = 16384;
    std::ifstream input(path, std::ios::binary);
    if (!input) throw std::runtime_error("Cannot read the abstract file");
    std::string prose(maxSize + 1, '\0');
    input.read(prose.data(), static_cast<std::streamsize>(prose.size()));
    const auto length = static_cast<std::size_t>(input.gcount());
    if (input.bad()) throw std::runtime_error("Cannot read the abstract file");
    if (length > maxSize) throw std::runtime_error("The abstract file exceeds 16 KiB");
    prose.resize(length);
    if (prose.compare(0, 3, "\xef\xbb\xbf") == 0) prose.erase(0, 3);
    std::string normalized;
    for (const unsigned char c : prose) {
        if (c == '\r') continue;
        if ((c < 32 && c != '\n' && c != '\t') || c == 127)
            throw std::runtime_error("The abstract file must be plain text");
        normalized += static_cast<char>(c);
    }
    const auto first = normalized.find_first_not_of(" \t\n");
    if (first == std::string::npos) throw std::runtime_error("The abstract file is empty");
    return normalized.substr(first, normalized.find_last_not_of(" \t\n") - first + 1);
}
}

#ifdef _WIN32
int wmain(int argc, wchar_t* argv[]) {
#else
int main(int argc, char* argv[]) {
#endif
    try {
        const auto argument = [&](int index) -> std::string {
#ifdef _WIN32
            return std::filesystem::path(argv[index]).u8string();
#else
            return argv[index];
#endif
        };
        if (argc >= 2 && (argument(1) == "explain" || argument(1) == "paper" ||
                          argument(1) == "install-skill")) {
            std::vector<std::string> args;
            for (int i = 1; i < argc; ++i) args.push_back(argument(i));
            return portable::run(args);
        }
        if (argc == 2 && argument(1) == "--version") {
            std::cout << "lean-to-latex " LEAN_TO_LATEX_VERSION "\n";
            return 0;
        }
        if (argc == 2 && (argument(1) == "--help" || argument(1) == "-h")) {
            std::cout << usage;
            return 0;
        }
        if (argc == 3 && argument(1) == "--list-chapter") {
            const auto chapter = proof::readChapter(std::filesystem::path(argv[2]));
            for (const auto& section : chapter.sections)
                for (const auto& theorem : section.theorems) std::cout << theorem.request() << '\n';
            return 0;
        }
        if (argc < 3) {
            std::cerr << usage;
            return 2;
        }
        std::size_t threshold = 5;
        std::optional<proof::Chapter> chapter;
        std::optional<std::filesystem::path> chapterFile;
        std::optional<std::string> paperTitle;
        std::optional<std::filesystem::path> graphFile;
        std::optional<std::filesystem::path> abstractFile;
        std::vector<std::string> roots;
        std::optional<std::size_t> proofBudget;
        std::optional<proof::ProofWeights> proofWeights;
        bool thresholdSpecified = false;
        bool outline = false;
        std::optional<bool> pruning;
        bool controlledEnglish = false;
        bool reader = false;
        for (int i = 3; i < argc; ++i) {
            const std::string option = argument(i);
            if (option == "--outline" && !outline && !chapter && !paperTitle) {
                outline = true;
                continue;
            }
            if (option == "--prune" || option == "--no-prune") {
                pruning = option == "--prune";
                continue;
            }
            if (option == "--controlled-english" && !controlledEnglish) {
                controlledEnglish = true;
                continue;
            }
            if (option == "--reader" && !reader) {
                reader = true;
                continue;
            }
            if (option == "--format-tex") continue; // Accepted for existing commands.
            if (i + 1 >= argc) throw std::runtime_error("Missing argument or conflicting option: " + option);
            const std::string value = argument(++i);
            if ((option == "--threshold" && !thresholdSpecified) ||
                (option == "--proof-budget" && !proofBudget)) {
                std::size_t n;
                const auto parsed = std::from_chars(value.data(), value.data() + value.size(), n);
                if (parsed.ec != std::errc{} || parsed.ptr != value.data() + value.size())
                    throw std::runtime_error(option + " must be a nonnegative integer");
                if (option == "--threshold") { threshold = n; thresholdSpecified = true; }
                else proofBudget = n;
            } else if (option == "--proof-weights" && !proofWeights) {
                proofWeights = proof::parseProofWeights(value);
            } else if (option == "--chapter" && !outline && !chapter && !paperTitle) {
                chapterFile = std::filesystem::path(argv[i]);
                chapter = proof::readChapter(*chapterFile);
            } else if (option == "--paper" && !outline && !chapter && !paperTitle) {
                paperTitle = value;
            } else if (option == "--graph" && !graphFile) {
                graphFile = std::filesystem::path(argv[i]);
            } else if (option == "--abstract-file" && !abstractFile) {
                abstractFile = std::filesystem::path(argv[i]);
            } else if (option == "--focus") {
                roots.push_back(value);
            } else {
                throw std::runtime_error("Unknown or repeated option " + option);
            }
        }
        const std::filesystem::path inputFile(argv[1]), outputFile(argv[2]);
        const auto isInput = [&](const std::filesystem::path& path) {
            return samePath(path, inputFile) || (chapterFile && samePath(path, *chapterFile)) ||
                   (abstractFile && samePath(path, *abstractFile));
        };
        if (isInput(outputFile))
            throw std::runtime_error("The LaTeX output must be separate from the input files");
        if (graphFile && (isInput(*graphFile) || samePath(*graphFile, outputFile)))
            throw std::runtime_error("The proof graph needs its own output file");
        const bool prune = pruning.value_or(!roots.empty());
        if (prune && roots.empty() && chapter)
            for (const auto& section : chapter->sections)
                if (!section.main.empty()) roots.push_back(section.main);
        if (prune && roots.empty())
            throw std::runtime_error("Pruning requires a chapter main result or --focus NAME");

        std::ifstream input(inputFile, std::ios::binary);
        if (!input) throw std::runtime_error("Cannot read the adapter input");
        auto checked = proof::readJson(input);
        input.close();
        std::optional<proof::ProofGraph> graph;
        std::set<std::string> kept;
        if (graphFile || prune) {
            graph.emplace(checked);
            kept = graph->reachable(roots);
            if (prune) {
                proof::pruneProofs(checked, chapter ? &*chapter : nullptr, kept);
                std::cerr << "Proof graph keeps " << kept.size() << '/' << graph->size() << " results\n";
            } else if (!roots.empty()) kept = graph->reachable({});
        }
        if (!chapter && !outline) chapter = proof::automaticPaper(checked, paperTitle.value_or("Mathematical proofs"));
        if (reader) {
            if (!chapter || !chapter->paper) throw std::runtime_error("--reader requires a paper");
            chapter->reader = true;
            if (!proofBudget) chapter->proofBudget = 0;
        }
        if ((abstractFile || controlledEnglish) && (!chapter || !chapter->paper))
            throw std::runtime_error("The abstract file and controlled English options require a paper");
        if (abstractFile) {
            if (!chapter->introduction.empty()) throw std::runtime_error("The chapter already has an abstract");
            chapter->introduction = readAbstract(*abstractFile);
        }
        if (proofBudget || proofWeights) {
            if (!chapter || !chapter->paper) throw std::runtime_error("Proof detail controls require a paper");
            if (proofBudget) chapter->proofBudget = *proofBudget;
            if (proofWeights) chapter->proofWeights = *proofWeights;
        }
        if (chapter) {
            if (chapter->paper) proof::prepareCheckedNames(checked);
            proof::applyChapterSymbols(checked, *chapter);
            proof::preparePaper(*chapter, checked);
        }
        std::ostringstream document;
        const auto result = proof::writeDocument(checked, document, std::cerr, threshold,
                                                 chapter ? &*chapter : nullptr, controlledEnglish);
        // Binary mode keeps line endings identical on Windows and Unix.
        std::ofstream output(outputFile, std::ios::binary | std::ios::trunc);
        if (!output) throw std::runtime_error("Cannot open the LaTeX output");
        if (chapter && chapter->paper) {
            std::ostringstream wrapped;
            proof::writeWrappedPaperMath(wrapped, document.str());
            proof::writeFormattedTex(output, wrapped.str());
        } else proof::writeFormattedTex(output, document.str());
        output.close();
        if (!output) throw std::runtime_error("Cannot write the LaTeX output");
        if (graphFile) {
            std::ofstream graphOutput(*graphFile, std::ios::binary);
            if (!graphOutput) throw std::runtime_error("Cannot open the proof graph output");
            graph->write(graphOutput, roots, kept);
            graphOutput.close();
            if (!graphOutput) throw std::runtime_error("Cannot write the proof graph output");
        }
        std::cerr << result.theorems - result.incomplete << '/' << result.theorems
                  << " proofs complete\n";
        if (result.alternates > 0)
            std::cerr << result.alternates << " separately checked alternate proofs selected\n";
        if (result.incompleteDefinitions)
            std::cerr << result.incompleteDefinitions << " definitions have unrendered equations\n";
        return result.incomplete == 0 && !result.incompleteDefinitions ? 0 : 1;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
