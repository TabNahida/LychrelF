cmake_minimum_required(VERSION 3.18)
project(LychrelF LANGUAGES CXX)
set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
find_package(OpenMP REQUIRED COMPONENTS CXX)
find_path(GMP_INCLUDE_DIR gmpxx.h REQUIRED)
find_library(GMP_LIBRARY gmp REQUIRED)
find_library(GMPXX_LIBRARY gmpxx REQUIRED)

set(engines
    native_scan growth_means alternating_groups short_ancestors six_cuts five_chains
    atg_entropy atg_strips orbit_tensor orbit_entropy power_preimage power_ancestors entrance_tensor
    certify_ancestry audit_ancestry
    paired_periods audit_paired_periods paired_orbits paired_preimages temporal_center
    one_run_graph base197_raw_graph
    one_run_frontiers audit_one_run_frontiers
    one_overflow_forward one_overflow_reverse
    period_three_digits period_three_sums
    period_four_pairs audit_period_four_pairs
    period_seven_bounded period_seven_layers audit_period_seven
    short_period_digits short_period_sums
    lifted_one_overflow audit_lifted_one_overflow lifted_useful_cuts)
foreach(engine IN LISTS engines)
    add_executable(${engine} scripts/${engine}.cpp)
    target_compile_options(${engine} PRIVATE -Wall -Wextra)
endforeach()
foreach(engine native_scan atg_entropy power_preimage certify_ancestry audit_ancestry paired_orbits entrance_tensor five_chains)
    target_include_directories(${engine} PRIVATE ${GMP_INCLUDE_DIR})
    target_link_libraries(${engine} PRIVATE ${GMPXX_LIBRARY} ${GMP_LIBRARY})
endforeach()
foreach(engine native_scan one_run_frontiers audit_one_run_frontiers)
    target_link_libraries(${engine} PRIVATE OpenMP::OpenMP_CXX)
endforeach()

# The extra-wide cut representation uses the Clang _BitInt extension.
# It is needed only by the last few schedules of the one-run frontier.
find_program(WIDE_CLANGXX clang++)
if(WIDE_CLANGXX)
    foreach(engine one_run_frontiers audit_one_run_frontiers)
        set(src ${CMAKE_CURRENT_SOURCE_DIR}/scripts/${engine}.cpp)
        add_custom_command(OUTPUT ${engine}_wide
            COMMAND ${WIDE_CLANGXX} -std=c++20 -O3 -Wall -Wextra -DWIDE_CUT
                    ${src} -o ${engine}_wide DEPENDS ${src} VERBATIM)
    endforeach()
    add_custom_target(wide_cuts DEPENDS one_run_frontiers_wide audit_one_run_frontiers_wide)
endif()

include(CTest)
if(BUILD_TESTING)
    foreach(test check_one_run_tables check_period_seven_layers)
        add_executable(${test} tests/${test}.cpp)
        add_test(NAME ${test} COMMAND ${test})
    endforeach()
    target_link_libraries(check_one_run_tables PRIVATE OpenMP::OpenMP_CXX)
endif()
