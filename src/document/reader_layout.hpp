#pragma once

#include <ostream>
#include <string_view>

namespace proof {

// These displays use paragraph-mode math so a formula that exceeds the
// measure can wrap at TeX's math breakpoints, including in an indented proof.
inline constexpr char readerLayout[] = R"tex(\setlength{\topmargin}{0pt}
\setlength{\headheight}{0pt}
\setlength{\headsep}{0pt}
\setlength{\textheight}{\dimexpr\paperheight-2in\relax}
\newenvironment{readerstatement}
  {\par\nobreak\smallskip\nobreak\centering\noindent\ignorespaces}
  {\par}
\newenvironment{readerformula}
  {\par\nobreak\smallskip\nobreak\advance\leftskip by 1em\relax
   \hangindent=1em\relax\noindent\ignorespaces}
  {\par\smallskip}
)tex";

inline void writeReaderProof(std::ostream& out, std::string_view proof) {
    while (!proof.empty()) {
        const auto newline = proof.find('\n');
        const auto line = proof.substr(0, newline);
        proof.remove_prefix(newline == proof.npos ? proof.size() : newline + 1);
        // A generated branch heading belongs to the first line of its case.
        // Keeping both in the same paragraph also preserves the indentation.
        constexpr std::string_view step = "\\begin{proofstep}\n";
        if (line.substr(0, 6) == "\\emph{" && line.back() == '}' &&
            proof.substr(0, step.size()) == step) {
            out << step << line << "~";
            proof.remove_prefix(step.size());
            continue;
        }
        const auto open = line.rfind("\\(");
        const auto close = open == line.npos ? line.npos : line.find("\\)", open + 2);
        // Only move the final assertion of a generated prose sentence. Lists,
        // existing displays and section commands have their own TeX structure.
        if (!line.empty() && line.front() != '\\' && close != line.npos &&
            line.substr(close + 2) == "." && open > 0) {
            const auto math = line.substr(open + 2, close - open - 2);
            const bool substantial = math.find("\\sum_") != math.npos ||
                (math.size() >= 105 && (math.find(" = ") != math.npos ||
                                        math.find("\\iff") != math.npos));
            if (substantial) {
                auto lead = line.substr(0, open);
                while (!lead.empty() && lead.back() == ' ') lead.remove_suffix(1);
                out << lead << "\n\\begin{readerformula}\n\\(\\displaystyle " << math << "\\).";
                const auto next = proof.find_first_not_of(" \n\t");
                constexpr std::string_view endProof = "\\end{proof}";
                if (next != proof.npos && proof.substr(next, endProof.size()) == endProof)
                    out << "\\qedhere";
                out << "\n\\end{readerformula}\n";
                continue;
            }
        }
        out << line;
        if (newline != proof.npos) out << '\n';
    }
}

} // namespace proof
