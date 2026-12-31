set_xmakever("3.0.0")
set_project("LychrelF")
set_languages("c++20")
set_defaultmode("release")
add_rules("mode.release", "mode.debug")
set_targetdir("$(builddir)/native")

-- Use the system libraries, including for offline builds of a source archive.
local function openmp()
    add_cxxflags("-fopenmp", {force = true})
    add_ldflags("-fopenmp", {force = true})
end

local function engine(name, options)
    options = options or {}
    target(name)
        set_kind("binary")
        set_warnings("all", "extra")
        add_files("scripts/" .. name .. ".cpp")
        if options.gmp then
            add_syslinks("gmpxx", "gmp")
        end
        if options.openmp then
            openmp()
        end
    target_end()
end

engine("audit_carry_records")
engine("carry_records")
engine("visit_widths", {gmp = true})
engine("phase_spacing", {gmp = true})
engine("audit_shift_visits", {openmp = true})
engine("shift_visits", {openmp = true})
engine("one_shift")
engine("audit_tenfold_steps", {openmp = true})
engine("tenfold_steps", {openmp = true})
engine("radix_certificate")
engine("slow_returns")
engine("slow_rings")
engine("half_cycles")
engine("quad_delay")
engine("quad_layers")
engine("quad_sweeps")
engine("strip_limits")
engine("binary_loops")
engine("binary_frontier", {gmp = true})
engine("triple_pal")
engine("pal_chains")
engine("power_cuts")
engine("two_widths")
engine("alternating_roots", {gmp = true})
engine("deep_centers")
engine("center_branches")
engine("deep_profiles")
engine("quad_spectrum")
engine("native_scan", {gmp = true, openmp = true})
engine("return_search", {openmp = true})
engine("audit_decimal_window", {openmp = true})
engine("decimal_window")
engine("decimal_trade")
engine("decimal_quarter")
engine("decimal_orbit")
engine("decimal_delay")
engine("decimal_gap")
engine("decimal_typical")
engine("audit_decimal_quints")
engine("audit_decimal_six")
engine("decimal_basin")
engine("decimal_reverse_path")
engine("decimal_laps", {openmp = true})
engine("decimal_seam53")
engine("decimal_language")
engine("decimal_ancestry", {gmp = true})
engine("decimal_roots")
engine("decimal_surge")
engine("decimal_strip")
engine("decimal_signal")
engine("decimal_entropy")
engine("decimal_timing")
engine("decimal_gauge")
engine("decimal_outlook")
engine("decimal_dawn")
engine("decimal_dawn_centres", {gmp = true})
engine("decimal_pulse")
engine("decimal_growing")
engine("audit_decimal_growing")
engine("decimal_spatial")
engine("decimal_periods", {openmp = true})
engine("audit_decimal_periods", {openmp = true})
engine("decimal_exclusion", {openmp = true})
engine("decimal_collision")
engine("decimal_alignment")
engine("decimal_forcing")
engine("decimal_grid", {gmp = true})
engine("decimal_lineage", {gmp = true})
engine("decimal_splices")
engine("decimal_parents", {gmp = true})
engine("decimal_tails")
engine("decimal_lifetime")
engine("decimal_neutral")
engine("audit_decimal_neutral")
engine("decimal_rate")
engine("decimal_watch")
engine("decimal_history")
engine("decimal_tracking")
engine("audit_decimal_caps")
engine("decimal_ceiling")
engine("decimal_peaks")
engine("audit_decimal_peaks")
engine("decimal_filter")
engine("decimal_gate")
engine("audit_decimal_gate")
engine("decimal_fixed", {openmp = true})
engine("decimal_exterior")
engine("decimal_identify")
engine("decimal_guard")
engine("decimal_wave")
engine("decimal_chain", {openmp = true})
engine("audit_decimal_chain", {openmp = true})
engine("decimal_tail")
engine("decimal_refine")
engine("audit_decimal_guard")
engine("decimal_reach")
engine("decimal_copy")
engine("copy_budget")
engine("decimal_ends", {openmp = true})
engine("decimal_layers")
engine("decimal_seams")
engine("decimal_insertions", {gmp = true})
engine("decimal_middle")
engine("decimal_marked")
engine("decimal_prefix")
engine("decimal_center")
engine("decimal_alternation")
engine("decimal_fill")
engine("decimal_ring", {openmp = true})
engine("audit_decimal_ring", {openmp = true})
engine("audit_decimal_ends", {openmp = true})
engine("audit_decimal_streak", {openmp = true})
engine("decimal_streak", {openmp = true})
engine("decimal_density")
engine("reduce_decimal_density")
engine("seven_layers")
engine("five_pairs")
engine("mersenne_caps")
engine("seven_gaps")
engine("audit_seven_gaps", {openmp = true})
engine("seven_exterior", {openmp = true})
engine("audit_seven_ends", {openmp = true})
engine("paired_short")
engine("center_powers")
engine("center_minima")
engine("eight_returns")
engine("four_equal")
target("audit_four_equal")
    set_kind("binary")
    set_warnings("all", "extra")
    add_defines("INDIVIDUAL_CUTS")
    add_files("scripts/four_equal.cpp")
target_end()
engine("quinary_search")
engine("quinary_entrance")
engine("quinary_rates")
engine("quinary_palindromes")
engine("word_returns")
engine("triple197")
engine("six_neutral")
engine("six_growth")
engine("word_exterior", {gmp = true})
engine("alternating_strips")
engine("audit_paired_short")
engine("neutral_sieve", {openmp = true})
engine("audit_neutral_sieve", {openmp = true})
engine("marker_scan")
engine("nines", {openmp = true})
for _, name in ipairs({
    "atg_entropy", "power_preimage", "certify_ancestry", "audit_ancestry",
    "paired_orbits", "entrance_tensor", "five_chains"
}) do
    engine(name, {gmp = true})
end

for _, name in ipairs({
    "growth_means", "alternating_groups", "short_ancestors", "six_cuts",
    "return_codes", "return_orbits", "atg_strips", "orbit_tensor", "orbit_entropy", "power_ancestors",
    "paired_periods", "audit_paired_periods", "paired_preimages", "temporal_center",
    "one_run_graph", "base197_raw_graph", "one_overflow_forward", "one_overflow_reverse",
    "period_three_digits", "period_three_sums", "period_four_pairs", "audit_period_four_pairs",
    "period_seven_bounded", "period_seven_layers", "audit_period_seven",
    "short_period_digits", "short_period_sums", "lifted_one_overflow",
    "audit_lifted_one_overflow", "lifted_useful_cuts"
}) do
    engine(name)
end

-- Only the widest schedules need Clang's _BitInt. Keep these builds serial.
target("return_search_wide")
    set_default(false)
    set_kind("binary")
    set_toolchains("clang")
    set_warnings("all", "extra")
    add_defines("WIDE_RETURN")
    add_files("scripts/return_search.cpp")
target_end()

for _, name in ipairs({
    "one_run_frontiers", "audit_one_run_frontiers", "decimal_depth", "audit_decimal_depth"
}) do
    engine(name, {openmp = true})
    target(name .. "_wide")
        set_default(false)
        set_kind("binary")
        set_toolchains("clang")
        set_warnings("all", "extra")
        add_defines("WIDE_CUT")
        add_files("scripts/" .. name .. ".cpp")
    target_end()
end

for _, name in ipairs({"decimal_narrow", "audit_decimal_narrow"}) do
    target(name)
        set_default(false)
        set_kind("binary")
        set_toolchains("clang")
        set_warnings("all", "extra")
        if name:find("^audit_") then
            add_defines("REVERSE_SEGMENTS")
        end
        add_files("scripts/decimal_circuits.cpp")
    target_end()
end

for _, name in ipairs({"decimal_circuits", "audit_decimal_circuits",
                       "decimal_palindrome", "audit_decimal_palindrome"}) do
    target(name)
        set_default(false)
        set_kind("binary")
        set_toolchains("clang")
        set_warnings("all", "extra")
        add_defines("WIDE_CUT")
        if name:find("^audit_") then
            add_defines("REVERSE_SEGMENTS")
        end
        local source = name:gsub("^audit_", "")
        add_files("scripts/" .. source .. ".cpp")
    target_end()
end

target("wide_cuts")
    set_default(false)
    set_kind("phony")
    add_deps("one_run_frontiers_wide", "audit_one_run_frontiers_wide")
target_end()

for _, name in ipairs({"check_one_run_tables", "check_period_seven_layers", "check_return_search"}) do
    target(name)
        set_kind("binary")
        add_files("tests/" .. name .. ".cpp")
        if name == "check_one_run_tables" or name == "check_return_search" then
            openmp()
        end
        add_tests("default")
    target_end()
end

-- CUDA is optional. By default the device driver compiles portable PTX.
-- For an offline architecture-specific build use e.g. xmake f --cuda_arch=sm_120.
option("cuda_arch")
    set_showmenu(true)
    set_description("CUDA architecture for optional decimal searches")
    set_default("compute_75")
option_end()
for _, name in ipairs({"cuda_window", "cuda_orbit", "cuda_pairs", "cuda_copy", "cuda_splices", "cuda_centers", "cuda_signal", "cuda_exterior", "cuda_even", "cuda_middle", "cuda_fixed", "cuda_six", "cuda_exclusion"}) do
    target(name)
        set_default(false)
        set_kind("binary")
        add_files("scripts/" .. name .. ".cu")
        add_cugencodes(get_config("cuda_arch") or "compute_75")
        add_cuflags("-O3", "-std=c++20", {force = true})
    target_end()
end
