#include "controlled_english.hpp"

#include <array>
#include <utility>

namespace proof {
namespace {

using Rule = std::pair<std::string_view, std::string_view>;
constexpr std::array dictionary{
    Rule{"Applying the same function to equal arguments, we obtain",
         "Apply the same function to both sides to get"},
    Rule{"By the preceding argument, we obtain", "The preceding argument gives"},
    Rule{"The substitution uses the following argument.", "The next argument justifies the substitution."},
    Rule{"Consider the following case.", "Consider this case."},
    Rule{"For the required implication, argue as follows.", "Prove the implication as follows."},
    Rule{"Together the two implications give the equivalence.", "The two implications give the equivalence."},
    Rule{"Chaining the equalities, we obtain", "Combine the equalities to get"},
    Rule{"Use the hypothesis", "Use the assumption"},
    Rule{"Applying the hypothesis", "Applying the assumption"},
    Rule{", we obtain", ", we get"},
};

bool asciiLetter(char c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
}

bool wordCharacter(char c) {
    return asciiLetter(c) || (c >= '0' && c <= '9') || c == '_' ||
           static_cast<unsigned char>(c) >= 128;
}

void rewrite(std::string& output, std::string_view text) {
    while (!text.empty()) {
        auto first = std::string_view::npos;
        const Rule* replacement = nullptr;
        for (const auto& rule : dictionary) {
            for (auto match = text.find(rule.first); match < first; match = text.find(rule.first, match + 1)) {
                const auto end = match + rule.first.size();
                if ((match && wordCharacter(rule.first.front()) && wordCharacter(text[match - 1])) ||
                    (end < text.size() && wordCharacter(rule.first.back()) && wordCharacter(text[end])))
                    continue;
                first = match;
                replacement = &rule;
                break;
            }
        }
        if (!replacement) {
            output.append(text);
            return;
        }
        output.append(text.substr(0, first));
        output.append(replacement->second);
        text.remove_prefix(first + replacement->first.size());
    }
}

std::size_t afterDelimiter(std::string_view text, std::size_t start, std::string_view closing) {
    const auto match = text.find(closing, start);
    return match == std::string_view::npos ? text.size() : match + closing.size();
}

std::size_t afterGroup(std::string_view text, std::size_t position) {
    const char open = text[position];
    const char close = open == '{' ? '}' : ']';
    std::size_t depth = 1;
    while (++position < text.size()) {
        if (text[position] == '\\' && position + 1 < text.size()) ++position;
        else if (text[position] == open) ++depth;
        else if (text[position] == close && --depth == 0) return position + 1;
    }
    return text.size();
}

std::size_t afterMarkup(std::string_view text, std::size_t start) {
    if (text[start] == '%') return afterDelimiter(text, start + 1, "\n");
    if (text[start] == '$') {
        const auto delimiter = text.substr(start, 2) == "$$" ? "$$" : "$";
        return afterDelimiter(text, start + std::string_view(delimiter).size(), delimiter);
    }
    if (text[start] == '{') return afterGroup(text, start);
    if (start + 1 == text.size()) return text.size();
    if (text[start + 1] == '(') return afterDelimiter(text, start + 2, "\\)");
    if (text[start + 1] == '[') return afterDelimiter(text, start + 2, "\\]");
    constexpr std::array mathEnvironments{
        Rule{"\\begin{align*}", "\\end{align*}"},
        Rule{"\\begin{equation}", "\\end{equation}"},
        Rule{"\\begin{multline*}", "\\end{multline*}"},
    };
    for (const auto& [opening, closing] : mathEnvironments)
        if (text.substr(start, opening.size()) == opening)
            return afterDelimiter(text, start + opening.size(), closing);
    auto end = start + 2;
    if (!asciiLetter(text[start + 1])) return end;
    while (end < text.size() && asciiLetter(text[end])) ++end;
    if (end < text.size() && text[end] == '*') ++end;
    while (end < text.size() && (text[end] == '{' || text[end] == '['))
        end = afterGroup(text, end);
    return end;
}

} // namespace

std::string controlledProofEnglish(std::string_view proof) {
    std::string result;
    result.reserve(proof.size());
    while (!proof.empty()) {
        const auto markup = proof.find_first_of("\\$%{");
        rewrite(result, proof.substr(0, markup));
        if (markup == std::string_view::npos) break;
        const auto end = afterMarkup(proof, markup);
        result.append(proof.substr(markup, end - markup));
        proof.remove_prefix(end);
    }
    return result;
}

} // namespace proof
