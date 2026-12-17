#pragma once

#include <filesystem>
#include <string>
#include <vector>

namespace portable {

int run(const std::vector<std::string>& args);
std::filesystem::path executablePath();

// Child tools receive individual UTF-8 arguments. Both output streams go to the
// stage log, leaving the parent's stdout free for one machine-readable reply.
int execute(const std::filesystem::path& program, const std::vector<std::string>& args,
            const std::filesystem::path& cwd, const std::filesystem::path& log);

} // namespace portable
