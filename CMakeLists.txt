cmake_minimum_required(VERSION 3.16)
project(lean_to_latex VERSION 0.2.0 LANGUAGES CXX)

add_executable(lean-to-latex
  src/main.cpp
  src/cli/portable.cpp
  src/cli/process.cpp
  src/document/chapter.cpp
  src/document/proof_graph.cpp
  src/document/tex_source.cpp
  src/expressions/checked_expressions.cpp
  src/expressions/expressions.cpp
  src/narration/controlled_english.cpp
  src/narration/narration.cpp
  src/proofs/arithmetic/arithmetic_proof.cpp
  src/proofs/general_proof.cpp
  src/proofs/proof_cost.cpp
  src/proofs/tactic_proof.cpp
)
target_include_directories(lean-to-latex PRIVATE src)
target_compile_features(lean-to-latex PRIVATE cxx_std_17)
target_compile_definitions(lean-to-latex PRIVATE LEAN_TO_LATEX_VERSION="${PROJECT_VERSION}")
set_target_properties(lean-to-latex PROPERTIES CXX_EXTENSIONS OFF)
if(MSVC)
  target_compile_options(lean-to-latex PRIVATE /W4 /utf-8)
else()
  target_compile_options(lean-to-latex PRIVATE -Wall -Wextra -Wpedantic)
endif()
if(MINGW)
  target_link_options(lean-to-latex PRIVATE -municode -static)
endif()

install(TARGETS lean-to-latex RUNTIME DESTINATION bin)
install(FILES Adapter.lean lean-toolchain proofs/Development.lean LICENSE
        DESTINATION share/lean-to-latex)
install(DIRECTORY skills/lean-to-latex DESTINATION share/lean-to-latex/skills
        FILES_MATCHING PATTERN "SKILL.md" PATTERN "openai.yaml")
