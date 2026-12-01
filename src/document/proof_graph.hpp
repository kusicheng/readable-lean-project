#pragma once

#include <iosfwd>
#include <map>
#include <set>
#include <string>
#include <vector>

namespace proof {

struct Chapter;
struct Node;

class ProofGraph {
public:
    explicit ProofGraph(const Node& document);
    std::set<std::string> reachable(const std::vector<std::string>& roots) const;
    void write(std::ostream& output, const std::vector<std::string>& roots,
               const std::set<std::string>& kept) const;
    std::size_t size() const { return edges_.size(); }

private:
    std::map<std::string, std::set<std::string>> edges_;
};

void pruneProofs(Node& document, Chapter* chapter, const std::set<std::string>& kept);

} // namespace proof
