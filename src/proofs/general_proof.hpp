#pragma once

#include "expressions/expressions.hpp"
#include "document/chapter.hpp"

#include <set>
#include <vector>

namespace proof {

struct RewriteNote {
    std::string destination;
    std::vector<std::string> reasons;
};

using RewriteNotes = std::vector<RewriteNote>;

// A proof succeeds only when each proof argument of every used rule is
// accounted for. Failed attempts do not register any imported premises.
std::optional<std::string> generalProof(const Node& record, const Node& input,
    const std::map<std::string, std::string>& earlierReferences,
    const DefinitionRules& definitions, std::set<std::string>& externalPremises,
    bool compact = true, std::string* failure = nullptr, std::size_t resultNumber = 0,
    const std::map<std::string, std::string>* readerReferences = nullptr,
    RewriteNotes* rewriteNotes = nullptr);

} // namespace proof
