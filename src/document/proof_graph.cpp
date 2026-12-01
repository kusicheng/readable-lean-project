#include "proof_graph.hpp"

#include "chapter.hpp"
#include "expressions/expressions.hpp"

#include <algorithm>
#include <ostream>
#include <stdexcept>
#include <string_view>
#include <unordered_map>
#include <unordered_set>

namespace proof {
namespace {

enum class KindOfDeclaration { result, helper, definition };
struct Declaration {
    KindOfDeclaration kind;
    const Node& node;
};
using Catalog = std::unordered_map<std::string_view, Declaration>;
using Expanded = std::unordered_set<std::string_view>;

// These are checked expressions, including propositions hidden in proof
// annotations. Follow local definitions and private helpers without making them
// standalone results. Public prerequisites stay in the separate catalog.
void collect(const Node& node, const Catalog& catalog, Expanded& expanded, std::set<std::string>& dependencies) {
    if (node.is("c")) {
        const auto& name = node.at(1).atom;
        const auto entry = catalog.find(name);
        if (entry == catalog.end()) return;
        const auto& [kind, declaration] = entry->second;
        if (kind == KindOfDeclaration::result) dependencies.insert(name);
        else if (expanded.insert(name).second) {
            if (kind == KindOfDeclaration::helper)
                collect(declaration.at(2), catalog, expanded, dependencies);
            collect(declaration.at(1), catalog, expanded, dependencies);
        }
        return;
    }
    for (const auto& child : node.children)
        if (child.array) collect(child, catalog, expanded, dependencies);
}

void quote(std::ostream& output, std::string_view value) {
    static constexpr char hex[] = "0123456789abcdef";
    output << '"';
    for (const unsigned char character : value) {
        if (character == '"' || character == '\\') output << '\\' << character;
        else if (character < 32) output << "\\u00" << hex[character >> 4] << hex[character & 15];
        else output << character;
    }
    output << '"';
}

template<class Range>
void writeNames(std::ostream& output, const Range& names) {
    output << '[';
    const char* separator = "";
    for (const auto& name : names) {
        output << separator;
        quote(output, name);
        separator = ", ";
    }
    output << ']';
}

} // namespace

ProofGraph::ProofGraph(const Node& document) {
    Catalog catalog;
    const auto& records = document.at(0).children;
    for (const auto& record : records)
        if (!catalog.emplace(record.at(0).atom, Declaration{KindOfDeclaration::result, record}).second)
            throw std::runtime_error("Duplicate theorem in document");
    if (document.children.size() > 6)
        for (const auto& helper : document.at(6).children)
            catalog.emplace(helper.at(0).atom, Declaration{KindOfDeclaration::helper, helper});
    if (document.children.size() > 4)
        for (const auto& definition : document.at(4).children) {
            const Declaration entry{KindOfDeclaration::definition, definition};
            catalog.emplace(definition.at(0).atom, entry);
            if (definition.children.size() > 2)
                for (const auto& equation : definition.at(2).children)
                    if (!equation.atom.empty()) catalog.emplace(equation.atom, entry);
        }
    for (const auto& record : records) {
        auto& dependencies = edges_[record.at(0).atom];
        Expanded expanded;
        collect(record.at(1), catalog, expanded, dependencies);
        collect(record.at(2), catalog, expanded, dependencies);
    }
}

std::set<std::string> ProofGraph::reachable(const std::vector<std::string>& roots) const {
    std::set<std::string> kept;
    if (roots.empty()) {
        for (const auto& entry : edges_) kept.insert(entry.first);
        return kept;
    }
    std::vector<std::string> pending = roots;
    for (const auto& name : roots)
        if (!edges_.count(name)) throw std::runtime_error("Unknown proof graph root " + name);
    while (!pending.empty()) {
        auto name = std::move(pending.back());
        pending.pop_back();
        if (kept.insert(name).second) {
            const auto& dependencies = edges_.at(name);
            pending.insert(pending.end(), dependencies.begin(), dependencies.end());
        }
    }
    return kept;
}

void ProofGraph::write(std::ostream& output, const std::vector<std::string>& roots,
                       const std::set<std::string>& kept) const {
    output << "{\n  \"roots\": ";
    writeNames(output, roots);
    output << ",\n  \"proofs\": {";
    const char* separator = "";
    std::vector<std::string> removed;
    for (const auto& [name, dependencies] : edges_) {
        if (!kept.count(name)) {
            removed.push_back(name);
            continue;
        }
        output << separator << "\n    ";
        quote(output, name);
        output << ": ";
        writeNames(output, dependencies);
        separator = ",";
    }
    output << "\n  },\n  \"removed\": ";
    writeNames(output, removed);
    output << "\n}\n";
}

void pruneProofs(Node& document, Chapter* chapter, const std::set<std::string>& kept) {
    auto& records = document.children.at(0).children;
    records.erase(std::remove_if(records.begin(), records.end(), [&](const Node& record) {
        return !kept.count(record.at(0).atom);
    }), records.end());
    if (!chapter) return;
    for (auto& section : chapter->sections) {
        auto& selections = section.theorems;
        selections.erase(std::remove_if(selections.begin(), selections.end(), [&](const Selection& selection) {
            return !kept.count(selection.theorem);
        }), selections.end());
        if (!kept.count(section.main)) section.main.clear();
    }
    auto& sections = chapter->sections;
    sections.erase(std::remove_if(sections.begin(), sections.end(), [](const Section& section) {
        return section.theorems.empty();
    }), sections.end());
}

} // namespace proof
