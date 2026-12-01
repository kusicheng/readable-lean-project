cmake_minimum_required(VERSION 3.16)
project(lean_to_latex VERSION 0.1.0 LANGUAGES CXX)

add_executable(lean-to-latex src/main.cpp src/chapter.cpp src/expressions.cpp
               src/checked_expressions.cpp src/general_proof.cpp src/proof_cost.cpp src/arithmetic_proof.cpp
               src/tactic_proof.cpp src/narration.cpp src/proof_graph.cpp src/controlled_english.cpp)
target_compile_features(lean-to-latex PRIVATE cxx_std_17)
target_compile_definitions(lean-to-latex PRIVATE LEAN_TO_LATEX_VERSION="${PROJECT_VERSION}")
set_target_properties(lean-to-latex PROPERTIES CXX_EXTENSIONS OFF)
if(MSVC)
  target_compile_options(lean-to-latex PRIVATE /W4 /utf-8)
else()
  target_compile_options(lean-to-latex PRIVATE -Wall -Wextra -Wpedantic)
endif()

install(TARGETS lean-to-latex RUNTIME DESTINATION bin)
install(FILES Adapter.lean lean-toolchain proofs/Development.lean LICENSE
        DESTINATION share/lean-to-latex)
