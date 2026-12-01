#pragma once

#include <string>
#include <string_view>

namespace proof {

// Apply the project dictionary to English in one generated proof.
std::string controlledProofEnglish(std::string_view proof);

} // namespace proof
