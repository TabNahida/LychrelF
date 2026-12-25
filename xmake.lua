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

engine("native_scan", {gmp = true, openmp = true})
for _, name in ipairs({
    "atg_entropy", "power_preimage", "certify_ancestry", "audit_ancestry",
    "paired_orbits", "entrance_tensor", "five_chains"
}) do
    engine(name, {gmp = true})
end

for _, name in ipairs({
    "growth_means", "alternating_groups", "short_ancestors", "six_cuts",
    "atg_strips", "orbit_tensor", "orbit_entropy", "power_ancestors",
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
for _, name in ipairs({"one_run_frontiers", "audit_one_run_frontiers"}) do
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

target("wide_cuts")
    set_default(false)
    set_kind("phony")
    add_deps("one_run_frontiers_wide", "audit_one_run_frontiers_wide")
target_end()

for _, name in ipairs({"check_one_run_tables", "check_period_seven_layers"}) do
    target(name)
        set_kind("binary")
        add_files("tests/" .. name .. ".cpp")
        if name == "check_one_run_tables" then
            openmp()
        end
        add_tests("default")
    target_end()
end
