#pragma once

#include <iosfwd>
#include <string_view>

namespace proof {

// Format the document body produced by the renderer for hand editing.
void writeFormattedTex(std::ostream& output, std::string_view document);

} // namespace proof
