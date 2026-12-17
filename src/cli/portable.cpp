#include "cli/portable.hpp"

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>

namespace portable {
namespace fs = std::filesystem;
using Args = std::vector<std::string>;

namespace {
fs::path program(fs::path path) {
#ifdef _WIN32
    path += ".exe";
#endif
    return path;
}

fs::path absolutePath(const std::string& value) {
    if (value.empty()) throw std::runtime_error("Expected a nonempty path");
    return fs::absolute(fs::u8path(value)).lexically_normal();
}

int install(const Args& args, const fs::path& data, const fs::path& compiler) {
    if ((args.size() != 2 && !(args.size() == 4 && args[2] == "--project")) ||
        (args[1] != "codex" && args[1] != "claude" && args[1] != "both"))
        throw std::runtime_error("Usage: install-skill codex|claude|both [--project DIR]");
    fs::path base;
    if (args.size() == 4) base = absolutePath(args[3]);
    else {
#ifdef _WIN32
        const auto* home = _wgetenv(L"USERPROFILE");
#else
        const auto* home = std::getenv("HOME");
#endif
        if (!home || !*home) throw std::runtime_error("No home directory. Specify --project DIR");
        base = home;
    }
    if (!fs::is_directory(base)) throw std::runtime_error("Choose an existing project directory");
    const auto source = data / "skills" / "lean-to-latex";
    std::vector<std::pair<fs::path, fs::path>> files;
    for (const std::string client : {"codex", "claude"}) {
        if (args[1] != "both" && args[1] != client) continue;
        auto dest = base / (client == "codex" ? ".agents" : ".claude") / "skills" / "lean-to-latex";
        files.emplace_back(source / "SKILL.md", dest / "SKILL.md");
        if (client == "codex")
            files.emplace_back(source / "agents/openai.yaml", dest / "agents/openai.yaml");
    }
    for (const auto& [from, to] : files) {
        if (!fs::is_regular_file(from)) throw std::runtime_error("Missing packaged skill " + from.u8string());
        if (fs::exists(to) || fs::is_symlink(to))
            throw std::runtime_error("Refusing to overwrite " + to.u8string());
    }
    for (const auto& [from, to] : files) {
        fs::create_directories(to.parent_path());
        fs::copy_file(from, to);
        if (to.filename() == "SKILL.md") {
            if (args.size() == 2) {
                std::ofstream hint(to, std::ios::binary | std::ios::app);
                hint << "\nLocal compiler path (pass this as one executable path)\n\n    "
                     << compiler.u8string() << "\n";
                hint.close();
                if (!hint) throw std::runtime_error("Cannot record the compiler path");
            }
            std::cout << "Installed lean-to-latex 0.1.0 at " << to.u8string() << '\n';
        }
    }
    return 0;
}

std::string jsonString(const std::string& value) {
    constexpr char hex[] = "0123456789abcdef";
    std::string out = "\"";
    for (unsigned char c : value) {
        if (c < 32) {
            out += "\\u00";
            out += hex[c >> 4];
            out += hex[c & 15];
        } else {
            if (c == '"' || c == '\\') out += '\\';
            out += c;
        }
    }
    return out + '"';
}

fs::path newDirectory(const fs::path& input, const fs::path& requested) {
    if (!requested.empty()) {
        if (fs::create_directories(requested)) return requested;
        throw std::runtime_error("Choose a new --out directory to protect previous results");
    }
    auto base = input.parent_path() / input.stem();
    base += ".proof";
    for (int i = 0; i < 10000; ++i) {
        fs::path dir = base;
        if (i) dir += "-" + std::to_string(i);
        if (fs::create_directory(dir)) return dir;
    }
    throw std::runtime_error("Choose a new output directory with --out");
}
} // namespace

int run(const Args& args) {
    const auto compiler = executablePath();
    const auto root = compiler.parent_path().parent_path();
    const auto data = root / "share/lean-to-latex";
    if (args[0] == "install-skill") return install(args, data, compiler);
    const bool json = std::find(args.begin(), args.end(), "--json") != args.end();
    const bool pdf = args[0] == "paper";
    std::string stage = "arguments";
    fs::path log;
    try {
        if (args.size() < 2) throw std::runtime_error("Expected a trusted Lean file");
        const auto input = absolutePath(args[1]);
        if (input.extension() != ".lean" || !fs::is_regular_file(input))
            throw std::runtime_error("Expected an existing .lean file");
        fs::path requested, project;
        bool offline = false;
        Args options{"--reader", "--controlled-english"};
        for (std::size_t i = 2; i < args.size(); ++i) {
            const auto& key = args[i];
            if (key == "--json") continue;
            if (key == "--offline" && pdf) { offline = true; continue; }
            if (key == "--prune" || key == "--no-prune") { options.push_back(key); continue; }
            if (i + 1 == args.size()) throw std::runtime_error("Missing value or unknown option " + key);
            const auto& value = args[++i];
            if (key == "--out" && requested.empty()) requested = absolutePath(value);
            else if (key == "--project" && project.empty()) project = absolutePath(value);
            else if (key == "--chapter" || key == "--abstract-file")
                options.insert(options.end(), {key, absolutePath(value).u8string()});
            else if (key == "--focus" || key == "--paper" || key == "--proof-budget" || key == "--threshold")
                options.insert(options.end(), {key, value});
            else throw std::runtime_error("Unknown or repeated option " + key);
        }
        if (!project.empty() && !fs::is_regular_file(project / "lakefile.toml") &&
            !fs::is_regular_file(project / "lakefile.lean"))
            throw std::runtime_error("--project requires the root of a trusted Lake project");
        auto adapter = data / "Adapter.lean";
        if (!fs::is_regular_file(adapter)) throw std::runtime_error("Use the extracted portable package");
        const auto out = newDirectory(input, requested);
        const auto leanBin = root / "toolchains/lean/bin";
        const auto lean = program(leanBin / "lean");
        const auto checked = out / "checked.json";
        const auto tex = out / "proof.tex";
        const auto graph = out / "graph.json";
        stage = "lean";
        log = out / "lean.log";
        Args check;
        if (!project.empty()) check = {"env", lean.u8string()};
        check.insert(check.end(), {"--run", adapter.u8string(), checked.u8string(), input.u8string()});
        if (execute(project.empty() ? lean : program(leanBin / "lake"), check,
                    project.empty() ? out : project, log) != 0 || !fs::is_regular_file(checked))
            throw std::runtime_error("Lean could not export this file");
        stage = "render";
        log = out / "render.log";
        Args render{checked.u8string(), tex.u8string(), "--graph", graph.u8string()};
        render.insert(render.end(), options.begin(), options.end());
        const int status = execute(compiler, render, out, log);
        if ((status != 0 && status != 1) || !fs::is_regular_file(tex) || !fs::is_regular_file(graph))
            throw std::runtime_error("Could not render the checked proofs");
        if (pdf) {
            stage = "typeset";
            log = out / "typeset.log";
            Args typeset{"--untrusted", "proof.tex"};
            if (offline) typeset.insert(typeset.begin(), "--only-cached");
            if (execute(program(root / "toolchains/tectonic/tectonic"), typeset, out, log) != 0 ||
                !fs::is_regular_file(out / "proof.pdf"))
                throw std::runtime_error("Could not typeset proof.tex");
        }
        const auto label = status == 0 ? "complete" : "partial";
        if (json) {
            std::cout << "{\"status\":\"" << label << "\",\"tex\":" << jsonString(tex.u8string())
                      << ",\"graph\":" << jsonString(graph.u8string())
                      << ",\"checked\":" << jsonString(checked.u8string())
                      << ",\"pdf\":" << (pdf ? jsonString((out / "proof.pdf").u8string()) : "null")
                      << ",\"log\":" << jsonString((out / "render.log").u8string()) << "}\n";
        } else {
            std::cout << std::ifstream(out / "render.log").rdbuf();
            std::cout << label << " " << (pdf ? out / "proof.pdf" : tex).u8string() << '\n';
        }
        return status;
    } catch (const std::exception& e) {
        if (json) std::cout << "{\"status\":\"error\",\"stage\":" << jsonString(stage)
                            << ",\"error\":" << jsonString(e.what()) << ",\"log\":"
                            << (log.empty() ? "null" : jsonString(log.u8string())) << "}\n";
        else {
            std::cerr << e.what() << '\n';
            if (!log.empty()) std::cerr << "See " << log.u8string() << '\n';
        }
        return 2;
    }
}

} // namespace portable
