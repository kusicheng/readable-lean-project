#include "tex_source.hpp"

#include <algorithm>
#include <ostream>
#include <string>
#include <vector>

namespace proof {
namespace {

constexpr std::size_t lineWidth = 96;

struct Break {
    std::size_t offset;
    std::size_t next;
    bool sentence;
};

// Keep control symbols such as "\ " and "\%" together. The only zero-space
// breaks are before generated structural commands or between macro arguments.
// A TeX comment at those breaks suppresses the inserted end-of-line token.
void writeLine(std::ostream& out, std::string_view line, int& depth) {
    int environmentChange = 0;
    int braces = 0;
    bool math = false;
    std::vector<Break> breaks;
    for (std::size_t i = 0; i < line.size(); ++i) {
        const char c = line[i];
        if (c == '%') {
            out << line << '\n';
            return;
        }
        if (c == '\\' && i + 1 < line.size()) {
            const auto command = line.substr(i);
            if (command.substr(0, 7) == "\\begin{") ++environmentChange;
            if (command.substr(0, 5) == "\\end{") --environmentChange;
            const char symbol = line[i + 1];
            if (symbol == '(' || symbol == '[') math = true;
            if (symbol == ')' || symbol == ']') math = false;
            if (i && (line[i-1] == '}' || line[i-1] == '[') &&
                (command.substr(0, 11) == "\\paperlink{" || command.substr(0, 17) == "\\paperlineanchor{" ||
                 command.substr(0, 7) == "\\label{" || command.substr(0, 8) == "\\textbf{"))
                breaks.push_back({i, i, false});
            ++i;
        } else if (c == '{') {
            if (i && line[i-1] == '}') breaks.push_back({i, i, false});
            ++braces;
        } else if (c == '}') {
            --braces;
        } else if (c == ' ' && i > 0) {
            const auto next = line.find_first_not_of(' ', i);
            if (next == std::string_view::npos) break;
            breaks.push_back({i, next, line[i-1] == '.' && !math && braces == 0});
            i = next - 1;
        }
    }

    const bool closing = line.substr(0, 5) == "\\end{";
    const auto base = static_cast<std::size_t>(std::max(0, depth - int(closing))) * 2;
    depth = std::max(0, depth + environmentChange);
    std::size_t indent = base;
    std::size_t start = 0;
    std::size_t candidate = 0;
    while (start < line.size()) {
        std::size_t limit = start + lineWidth - std::min(indent, lineWidth - 1);
        std::size_t chosen = candidate;
        // Prefer the last legal break within the width, or finish a sentence.
        // A long indivisible token (for example an anchor) may exceed the width.
        while (chosen < breaks.size() && !breaks[chosen].sentence &&
               breaks[chosen].offset < limit) ++chosen;
        if (chosen == breaks.size() && line.size() <= limit) break;
        if (chosen > candidate && (chosen == breaks.size() || breaks[chosen].offset > limit))
            --chosen;
        if (chosen == breaks.size()) break;
        const auto boundary = breaks[chosen];
        out << std::string(indent, ' ') << line.substr(start, boundary.offset - start);
        if (boundary.offset == boundary.next) out << '%';
        out << '\n';
        start = boundary.next;
        indent = boundary.sentence ? base : base + 2;
        candidate = chosen + 1;
    }
    out << std::string(indent, ' ') << line.substr(start) << '\n';
}

} // namespace

void writeFormattedTex(std::ostream& output, std::string_view document) {
    constexpr std::string_view start = "\\begin{document}\n";
    const auto marker = document.find(start);
    if (marker == std::string_view::npos) {
        output << document;
        return;
    }
    const auto body = marker + start.size();
    output << document.substr(0, body);
    int depth = 1;
    for (auto offset = body; offset < document.size();) {
        const auto newline = document.find('\n', offset);
        const auto line = document.substr(offset, newline - offset);
        if (line.empty()) output << '\n';
        else writeLine(output, line, depth);
        if (newline == std::string_view::npos) break;
        offset = newline + 1;
    }
}

} // namespace proof
