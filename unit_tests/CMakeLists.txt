cmake_minimum_required(VERSION 3.5...3.28)

project(unit_tests)

include_directories(../include)
include_directories(../include/z3)
include_directories(${CMAKE_CURRENT_SOURCE_DIR})

set(TESTS
  "aqhl_cli_test"
  "aqhl_hhl_cli_test"
  "aqhl_qil_cli_test"
  "aqhl_permutation_cli_test"
  "aqhl_naming_cli_test"
  "explicit_tree_aut_test"
  "hsl_qubit_name_test"
  "hhl_example_test"
  "qasm_parsing_inclusion_cli_test"
  "radical_tuple_test"
  "span_inclusion_test"
  "span_inclusion_cli_test"
  "span_symbolic_test"
)

foreach (TEST ${TESTS})
	add_executable(${TEST} ${TEST}.cc)

	target_link_libraries(${TEST} lsta)
	target_link_libraries(${TEST} ${Boost_UNIT_TEST_FRAMEWORK_LIBRARY})
	target_link_libraries(${TEST} ${Boost_FILESYSTEM_LIBRARY})

	if (${TEST} STREQUAL "qasm_parsing_inclusion_cli_test" OR ${TEST} STREQUAL "span_inclusion_cli_test" OR ${TEST} STREQUAL "aqhl_cli_test" OR ${TEST} STREQUAL "aqhl_hhl_cli_test" OR ${TEST} STREQUAL "aqhl_qil_cli_test" OR ${TEST} STREQUAL "aqhl_permutation_cli_test" OR ${TEST} STREQUAL "aqhl_naming_cli_test")
		target_compile_definitions(${TEST} PRIVATE
			AUTOQ_CLI_PATH="${CMAKE_BINARY_DIR}/cli/autoq")
		add_dependencies(${TEST} autoq)
	endif()

	if (${TEST} STREQUAL "aqhl_cli_test" OR ${TEST} STREQUAL "aqhl_hhl_cli_test" OR ${TEST} STREQUAL "aqhl_qil_cli_test")
		target_compile_definitions(${TEST} PRIVATE
			AUTOQ_SOURCE_DIR="${CMAKE_SOURCE_DIR}")
	endif()

	add_test(${TEST} ${CMAKE_CURRENT_BINARY_DIR}/${TEST})
endforeach(TEST)

target_sources(span_inclusion_test PRIVATE grover_span_cases.cc)

# Manual executable only: deliberately not registered with add_test.
add_executable(grover_plane_benchmark grover_plane_benchmark.cc)
target_link_libraries(grover_plane_benchmark lsta ${Boost_FILESYSTEM_LIBRARY})

# Manual comparison only: not registered with CTest or invoked by CI tests.
add_executable(grover_sym_benchmark grover_sym_benchmark.cc)
target_link_libraries(grover_sym_benchmark lsta ${Boost_FILESYSTEM_LIBRARY})
