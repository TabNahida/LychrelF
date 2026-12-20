#!/usr/bin/env python3
"""Offline consistency and integrity check for the extracted local bundle.

This does not run experiment code, compilers or proof checkers. The replay
commands, evidence logs and formal reports are described in README.zh-CN.md.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo, ZIP_STORED, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent
P, S = "825bf77add70", "80d0a1ec44c8"
PROOF, SOURCE = f"LychrelF-proofs-{P}.zip", f"LychrelF-research-{S}.zip"
PAGE, TITLE = f"LychrelF-review-{S}.html", f"LychrelF-local-{S}-expanded"
ARCHIVES = {
    PROOF: ("85561668301edf4e1235db579340f48a99d9e4c4aad73b3c36a70531a64fb12f", 113),
    SOURCE: ("217fadb7cf6f78519edcbb788ce703eaf0719ce3555a79029c4e1e8da96ff8a2", 2825),
}
LOGS = """825bf77add70 80d0a1ec44c8 825bf77add70-alternate 80d0a1ec44c8-unittest
    window-saved window-source 290-independent 290-clang 290-record prefix-gcc
    target-clang target-gcc ui-verification wide-clang decimal-source decimal-saved
    strict-source strict-saved graph orbit-source orbit-saved prices lift-source
    lift-saved certificates-native certificates-saved density-clean density-saved
    seven-native seven-saved seventh-table seventh-source peak-prices-native
    peak-prices-saved peaks-table peaks-source schedules-native schedules-saved
    early-source early-saved bounds-native bounds-saved charts-native charts-saved
    middle-source middle-saved intervals-native intervals-saved strip-source
    exact-prices-native exact-prices-saved exact-table exact-source hit-source
    hit-saved hits-native hits-saved atg-source atg-saved cuts-native cuts-saved
    natural-native natural-saved paired-native paired-saved equality-native
    equality-saved history-forward history-inverse frontier rings extension-forward
    extension-inverse residual""".split()
FOLDERS = {
    "appendix-window": """AffineAudit.lean Earliest.lean OffsetPlan.lean OffsetRules.lean Offsets.lean
        README.md formal_audit.json nanoda.json offset_plan.cpp statements.txt
        target_scan.cpp target_scan.json verify_target.py verify_window.py
        window.ndjson""",
    "appendix-290": """README.md finite_290.json quaternary.cpp record.json state_2224820.bin
        state_4194304.bin verify_290.py verify_record.py""",
    "appendix-conventions": """README.md gap.py prefix_counts.json verify_gap.py""",
    "appendix-decimal": """DecimalColumn.lean DecimalEdges.lean DecimalLayers.lean
        DecimalObstruction.lean DecimalRate.lean DecimalResidues.lean
        DecimalReturn.lean DecimalRun.lean DecimalStep.lean DecimalTape.lean
        README.md decimal.ndjson formal_audit.json nanoda.json statements.txt
        verify_decimal.py""",
    "appendix-strict": """DecimalBound.lean DecimalChart.lean DecimalDual.lean DecimalGraph.lean
        DecimalStrict.lean DecimalWalk.lean README.md certificate.txt counts.txt
        decimal_graph.cpp formal_audit.json graph.json nanoda.json statements.txt
        strict.ndjson verify_graph.py verify_strict.py""",
    "appendix-orbit": """DecimalAll.lean DecimalAttain.lean DecimalCharge.lean DecimalExtremal.lean
        DecimalFees.lean DecimalMirror.lean DecimalOrbit.lean DecimalPairs.lean
        DecimalPrice.lean DecimalRecord.lean DecimalRings.lean DecimalSmall.lean
        DecimalTriple.lean DecimalVisits.lean README.md decimal_price.cpp
        formal_audit.json nanoda.json orbit.ndjson pal.txt price.txt prices.json
        statements.txt verify_orbit.py verify_prices.py""",
    "appendix-lift": """README.md TileExamples.lean TileGaps.lean TileMany.lean TileOrbit.lean
        TilePattern.lean formal_audit.json lift.ndjson nanoda.json statements.txt
        verify_lift.py""",
    "appendix-density": """CardsEight.lean CardsSix.lean CardsThree.lean CheckEight.lean CheckSix.lean
        CheckThree.lean DecimalEnvelope.lean DecimalGlue.lean DecimalMaximum.lean
        DecimalNumeric.lean DecimalPacked.lean DecimalPrefix.lean DecimalTree.lean
        DecimalWeights.lean README.md certificates.json density.ndjson early.txt
        formal_audit.json nanoda.json prefix_budget.cpp prefix_compact.cpp sixth.txt
        statements.txt third.txt verify_certificates.py verify_density.py""",
    "appendix-seventh": """CardsSeven.lean CheckSeven.lean CheckSeven01.lean CheckSeven02.lean
        CheckSeven03.lean CheckSeven04.lean CheckSeven05.lean CheckSeven06.lean
        CheckSeven07.lean CheckSeven08.lean CheckSeven09.lean CheckSeven10.lean
        CheckSeven11.lean CheckSeven12.lean CheckSeven13.lean CheckSeven14.lean
        CheckSeven15.lean CheckSeven16.lean CheckSeven17.lean CheckSeven18.lean
        DecimalBoth.lean DecimalCentury.lean DecimalInitial.lean DecimalSeventh.lean
        README.md build_table.py certificates.json formal_audit.json nanoda.json
        seventh.ndjson seventh.txt statements.txt verify_certificates.py
        verify_seventh.py""",
    "appendix-peaks": """PeakBytes.lean PeakCheck.lean PeakCheck01.lean PeakCheck02.lean
        PeakCheck03.lean PeakCheck04.lean PeakCheck05.lean PeakCheck06.lean
        PeakCheck07.lean PeakCheck08.lean PeakCheck09.lean PeakCheck10.lean
        PeakCheck11.lean PeakCheck12.lean PeakCheck13.lean PeakCheck14.lean
        PeakCheck15.lean PeakCheck16.lean PeakCheck17.lean PeakCheck18.lean
        PeakClock.lean PeakData01.lean PeakData02.lean PeakData03.lean
        PeakData04.lean PeakData05.lean PeakData06.lean PeakData07.lean
        PeakData08.lean PeakData09.lean PeakData10.lean PeakData11.lean
        PeakData12.lean PeakData13.lean PeakData14.lean PeakData15.lean
        PeakData16.lean PeakData17.lean PeakData18.lean PeakRecords.lean
        PeakResults.lean PeakScan.lean PeakSound.lean PeakTable.lean PeakTimes.lean
        PeakWidth.lean PeakZero.lean README.md build_table.py formal_audit.json
        merge_records.cpp nanoda.json peaks.ndjson prices.json prices.txt
        search_records.cpp statements.txt verify_peaks.py verify_prices.py""",
    "appendix-early": """EarlyBand.lean EarlyBurst.lean EarlyCheck.lean EarlyCost.lean EarlyData.lean
        EarlyEleven.lean EarlyForce.lean EarlyLocal.lean EarlyNine.lean
        EarlyQuartet.lean EarlyStream.lean EarlyTrace.lean EarlyWide.lean README.md
        costs.txt early.ndjson formal_audit.json nanoda.json schedules.cpp
        schedules.json statements.txt verify_early.py verify_schedules.py""",
    "appendix-middle": """MidBasics.lean MidCharts.lean MidCheck.lean MidCost.lean MidData.lean
        MidLanguage.lean MidMachine.lean MidRead.lean MidRecords.lean MidRun.lean
        MidSpacing.lean MidSummary.lean MidTile.lean MidTime.lean MidWrite.lean
        README.md bounds.cpp bounds.json bounds.txt charts.cpp charts.json charts.txt
        formal_audit.json middle.ndjson nanoda.json statements.txt verify_bounds.py
        verify_charts.py verify_middle.py""",
    "appendix-strip": """README.md StripBounds.lean StripBridge.lean StripFill.lean StripFinal.lean
        StripPart0.lean StripPart1.lean StripPart2.lean StripPaths.lean
        StripPieces.lean StripProbe.lean StripProgram.lean StripReduce.lean
        StripRow.lean StripTrail.lean StripWords.lean formal_audit.json intervals.cpp
        nanoda.json statements.txt strip.ndjson strips.json strips.txt
        verify_intervals.py verify_strip.py""",
    "appendix-exact": """ExactBytes.lean ExactCheck.lean ExactCheck01.lean ExactCheck02.lean
        ExactCheck03.lean ExactCheck04.lean ExactCheck05.lean ExactCheck06.lean
        ExactCheck07.lean ExactCheck08.lean ExactCheck09.lean ExactCheck10.lean
        ExactCheck11.lean ExactCheck12.lean ExactCheck13.lean ExactCheck14.lean
        ExactCheck15.lean ExactCheck16.lean ExactCheck17.lean ExactCheck18.lean
        ExactClock.lean ExactData01.lean ExactData02.lean ExactData03.lean
        ExactData04.lean ExactData05.lean ExactData06.lean ExactData07.lean
        ExactData08.lean ExactData09.lean ExactData10.lean ExactData11.lean
        ExactData12.lean ExactData13.lean ExactData14.lean ExactData15.lean
        ExactData16.lean ExactData17.lean ExactData18.lean ExactRecords.lean
        ExactScan.lean ExactSound.lean ExactTable.lean ExactTrack.lean ExactZero.lean
        README.md build_table.py exact.ndjson formal_audit.json merge_records.cpp
        nanoda.json prices.json prices.txt search_records.cpp statements.txt
        verify_exact.py verify_prices.py""",
    "appendix-hit": """PairBinary.lean PairColumn.lean PairHit.lean PairRule.lean PairWidth.lean
        README.md check_hits.cpp formal_audit.json hit.ndjson hits.json nanoda.json
        statements.txt verify_hit.py verify_hits.py""",
    "appendix-atg": """MarkedBasis.lean MarkedBlock.lean MarkedWalk.lean README.md formal_audit.json
        marked.ndjson nanoda.json statements.txt verify_marked.py""",
    "appendix-paired": """README.md RecordAutomaton.lean RecordCuts.lean RecordFibres.lean
        RecordLanguage.lean RecordPivots.lean cuts.cpp cuts.csv cuts.json
        formal_audit.json nanoda.json natural.cpp natural.csv natural.json
        paired.ndjson statements.txt verify_cuts.py verify_natural.py
        verify_paired.py""",
    "appendix-equality": """README.md boundary0.txt boundary1.txt boundary2.txt counts.csv crossings.cpp
        equality.json placements.cpp schedule.cpp schedule.txt
        verify_classification.py""",
    "appendix-frontier": """README.md audit_six_ring.cpp extend.cpp extension_forward.json
        extension_inverse.json frontier.json inverse_one.cpp replay_forward.json
        replay_inverse.json residual.json rings.json six_ring.cpp six_subset.cpp
        verify_extension.py verify_frontier.py verify_history.py verify_pending.py
        verify_ring.py""",
    "review-tools": """check_family.js check_window.js make_review.py template.html verify_review.js
        verify_ui.py verify_wide.py""",
}
CHAPTERS = {
    "decimal": 29, "strict": 14, "orbit": 43, "lift": 14, "density": 24, "seventh": 15,
    "peaks": 27, "early": 43, "middle": 38, "strip": 30, "exact": 24, "hit": 24,
    "atg": 14, "paired": 18,
}


def check(test, reason):
    if not test:
        raise ValueError(reason)


def inputs():
    names = ["README.zh-CN.md", "verify_bundle.py", *[s+".log" for s in LOGS]]
    for path in (PAGE, SOURCE, PROOF):
        names += [path, path+".sha256"]
    for folder, items in FOLDERS.items():
        names += [folder+"/"+name for name in items.split()]
    check(len(set(names)) == len(names), "duplicate input")
    return sorted(names)


def digest(stream):
    h = sha256()
    for chunk in iter(lambda: stream.read(1024*1024), b""):
        h.update(chunk)
    return h.hexdigest()


def file_sha(path):
    with path.open("rb") as f:
        return digest(f)


def manifest(inventory):
    return "".join(f"{inventory[k]}  {k}\n" for k in sorted(inventory)).encode()


def nested(path, sha):
    want, count = ARCHIVES[path.name]
    check(sha == want, "pinned archive "+path.name)
    with ZipFile(path) as z:
        names = z.namelist()
        prefix = path.stem+"/"
        check(len(names) == count == len(set(names)), "ZIP inventory")
        check(names[-1] == prefix+"SHA256SUMS", "inner manifest")
        files = {}
        for name in names[:-1]:
            key = name.removeprefix(prefix)
            check(name.startswith(prefix) and "\\" not in name and
                  not {"", ".", ".."}.intersection(key.split("/")), "ZIP path")
            with z.open(name) as f:
                files[key] = digest(f)
        check(manifest(files) == z.read(names[-1]), "inner hashes "+path.name)
    return files


def obj(folder, name):
    return json.loads((ROOT / folder / name).read_bytes())


def check_chapters(hashes, proof, main, logs, names):
    """Check every cross-appendix import by filename and content hash."""
    sources = {k.removeprefix("formal/"): v for k, v in proof.items()
               if k.startswith("formal/") and k.endswith(".lean")}
    for key, sha in hashes.items():
        if key.endswith(".lean"):
            name = key.split("/")[-1]
            check(name not in sources, "ambiguous Lean source "+name)
            sources[name] = sha
    result = {}
    for chapter, count in CHAPTERS.items():
        base = "appendix-"+chapter
        data = obj(base, "formal_audit.json")
        for key in ("toolchain", "nanoda", "axioms", "accepted_by"):
            check(data[key] == main[key], "kernel configuration "+chapter)
        if chapter not in {"atg", "paired"}:
            check(data["dependencies_archive_sha256"] == hashes[PROOF], "proof dependency "+chapter)
        check(data["missing_axiom_rejected_by"] == ["nanoda_bin"], "axiom control "+chapter)
        own = {path for path in FOLDERS[base].split() if path.endswith(".lean")}
        check(own <= data["sources"].keys(), "missing module "+chapter)
        for name, digest in data["sources"].items():
            check(sources.get(name) == digest, "changed Lean dependency "+chapter+"/"+name)
        verifier = "verify_"+("marked" if chapter=="atg" else chapter)+".py"
        check(data["verifier_sha256"] == hashes[base+"/"+verifier], "verifier "+chapter)
        if chapter in {"seventh", "peaks", "exact"}:
            check(data["table_builder_sha256"] == hashes[base+"/build_table.py"], "builder "+chapter)
            check("Lean kernel accepted all 18 leading sums" in logs[chapter+"-table"],
                  "table log "+chapter)
        labels = data["named_results"]
        check(len(labels) == len(set(labels)) == count and not set(labels).intersection(names),
              "result list "+chapter)
        names.extend(labels)
        controls = data["damaged_rejected_by_both"]
        check(len(controls) == len(set(controls)) >= 3 and set(controls) <= set(labels),
              "controls "+chapter)
        if chapter in {"density", "seventh", "strip", "exact"}:
            check(data["intact_prefixes_accepted_by_both"] == controls, "prefix controls "+chapter)
        for name, sha in data["artifacts"].items():
            check(hashes[base+"/"+name] == sha, "artifact "+chapter+"/"+name)
        cfg = obj(base, "nanoda.json")
        check(set(data["artifacts"]) == {"nanoda.json", "statements.txt", cfg["export_file_path"]} and
              cfg["permitted_axioms"] == main["axioms"] and cfg["unpermitted_axiom_hard_error"] and
              cfg["pp_declars"] == labels, "Nanoda config "+chapter)
        text = (ROOT/base/"statements.txt").read_text(encoding="utf8")
        check(re.findall(r"^theorem (\w+(?:\.\w+)*)(?:\.\{u\})?\s", text, re.M) == labels, "statement list "+chapter)
        primary = {"density": "density-clean", "paired": "paired-native"}.get(chapter, chapter+"-source")
        evidence = [primary]
        if chapter+"-saved" in logs:
            evidence.append(chapter+"-saved")
        for stem in evidence:
            body = logs[stem].strip()
            mode = "from source" if stem == primary else "from saved export"
            check(f"Both kernels accepted {count} targets and {data['declarations']} declarations" in body and
                  all("Both kernels rejected damaged proof "+key in body for key in controls) and
                  body.endswith(mode), "formal log "+stem)
        result[chapter] = dict(named=count, modules=len(own), declarations=data["declarations"],
                               rejected=len(controls), logs=evidence)
    return result


def check_data(hashes, source, logs):
    """Cross-check the independently generated finite tables and the example orbits."""
    def table(folder, filename, key="sha256", fallback=None):
        data = obj("appendix-"+folder, filename+".json")
        for name, sha in data[key].items():
            base = "appendix-"+folder+"/"
            if base+name not in hashes and fallback:
                base = "appendix-"+fallback+"/"
            check(hashes[base+name] == sha, "data dependency "+folder+"/"+name)
        return data

    graph = table("strict", "graph", "files")
    price = table("orbit", "prices", "files")
    bounds = table("middle", "bounds")
    early = table("early", "schedules")
    charts = table("middle", "charts")
    check((graph["vertices"], graph["edges"]) == (746, 5320) and price["states"] == 6498 and
          price["edges"] == early["edges"] == bounds["edges"] == 12996 and
          len(charts["charts"]) == 8 and early["steps"] == 26 and bounds["steps"] == 10,
          "decimal graph sizes")
    six = table("density", "certificates", "files")
    seven = table("seventh", "certificates", "files", "density")
    for name, states, depth, rate, cap in [
            ("early", 198, 2, (5, 8), 12), ("third", 3960, 4, (1, 3), 15),
            ("sixth", 1180260, 8, (1, 6), 48), ("seventh", 5081166, 9, (1, 7), 59)]:
        item = (seven if name == "seventh" else six)[name]
        base = "appendix-"+("seventh" if name == "seventh" else "density")+"/"
        check(hashes[base+name+".txt"] == item["sha256"] and
              all(hashes[base+k] == v for k, v in item["lean"].items()), name+" data")
        check((item["numerator"], item["denominator"]) == rate and
              item["peak"] == cap and item["depth"] == depth and item["edges"] == 2*states and
              item["states"] == sum(item["counts"].values()) == states and
              item["full"] == 18*19**(depth-1) ==
              sum(v*19**(depth-int(k)) for k, v in item["counts"].items()), name+" coverage")

    exact = table("exact", "prices")
    peaks = table("peaks", "prices")
    strips = table("strip", "strips")
    same = table("equality", "equality")
    cuts = table("paired", "cuts", fallback="equality")
    natural = table("paired", "natural", fallback="equality")
    target = [1, 2, 3, 4, 6, 8, 10, 11, 12, 16, 18, 53]
    for data, leaves in [(exact, 3056688), (peaks, 2550402)]:
        check(data["minimum_steps"] == target and data["depth"] == 18 and
              data["leaves"] == sum(data["counts"].values()) == leaves and
              sum(v*19**(18-int(k)) for k, v in data["counts"].items()) == 18*19**17 and
              data["edges"] == 2*leaves, "time certificate")
    check(exact["even_tight"] == 374849 and strips["paths"] == 8 and
          [r["leaves"] for r in strips["partitions"]] == [503, 503, 93] and
          all(r["leaves"] == r["exits"]+r["impossible"] for r in strips["partitions"]),
          "record partitions")
    check(same["prices_sha256"] == hashes["appendix-peaks/prices.txt"] and
          exact["schedule"] == same["records"]["hit"] and
          exact["growth"] == same["records"]["overflow"], "schedule cross-check")
    for n in [10000, 1000150]:
        value, hits, growth = n, [], []
        for i in range(1, 54):
            previous = str(value)
            value += int(previous[::-1])
            if str(value) == str(value)[::-1]:
                hits.append(i)
            if len(str(value)) > len(previous):
                growth.append(i)
        check(exact["visits"][str(n)] == peaks["visits"][str(n)] == hits, "example orbit")
        if n == 10000:
            check(hits == exact["schedule"] and growth == exact["growth"] and
                  hits[:-1] == six["visits_from_10000"] == seven["visits_from_10000"], "visit times")
    check([exact["visits"]["1000150" if j==5 else "10000"][j] for j in range(12)] == target,
          "witness deadlines")
    counts = (ROOT/"appendix-equality/counts.csv").read_text().splitlines()[1:]
    by_width = [list(map(int, row.split(","))) for row in counts]
    check([w for w, _, _ in by_width] == list(range(1,257)) and
          [w for w, p, i in by_width if p and i] == [5,29]+list(range(31,257)) and
          by_width[-1][1:] == same["counts"]["at_width_256"] == [2494850,14350] and
          cuts["cases"] == 11016 and natural["width_256"] == {"inclusive":14350,"positive":120828},
          "counts and ranks")
    one = table("hit", "hits", "inputs")
    rows = one["rows"]
    check([(b,k) for b,k,*_ in rows] == [(b,k) for b in range(2,65) for k in range(1,21)
                                          if b**k <= 1100000] and
          sum(r[2] for r in rows) == one["tested"] == 20093034 and
          one["python_direct"] == 1215802, "single step coverage")
    for b, k, n, f, g in rows:
        check(n == (b-1)*b**(k-1) and 0 <= f+g <= n, "single step row")
    raw = "".join(",".join(map(str, row))+"\n" for row in rows).encode()
    check(sha256(raw).hexdigest() == one["enumeration_sha256"], "single step digest")
    for stem, key in [("certificates","1180260 leaves"), ("seven","5081166 leaves"),
                      ("peak-prices","2550402 leaves"), ("exact-prices","3056688 leaves"),
                      ("charts","eight finite projections"), ("bounds","12,996 edges"),
                      ("intervals","eight bridges"), ("hits","20093034 positive inputs"),
                      ("schedules","both clocks"), ("cuts","11016 cut ranks"),
                      ("natural","154 anchored ranks"), ("equality","387688 palindrome placements")]:
        for suffix in ("native", "saved"):
            check(key in logs[stem+"-"+suffix], "audit "+stem+"-"+suffix)
    check("Complete graph certificate verified." in logs["graph"] and
          "Verified both potential inequalities." in logs["prices"], "graph and price audits")
    return dict(
        all_bases_one_step={"bases":[2,64], "inputs":one["tested"], "widths":len(rows),
                            "direct_python":one["python_direct"]},
        decimal={"positive_times":target, "inclusive_times":[i-1 for i in target],
                 "visits_from_10000":exact["schedule"], "growth_from_10000":exact["growth"],
                 "record_leaves":peaks["leaves"], "equality_leaves":exact["leaves"],
                 "equality_partitions":sum(r["leaves"] for r in strips["partitions"]),
                 "seventh_leaves":seven["seventh"]["states"],
                 "weight_seven_intercepts":{"positive":59,"inclusive":60},
                 "record_counts_at_256":dict(zip(("positive","inclusive"),by_width[-1][1:])),
                 "natural_ranks_at_256":natural["width_256"]},
        single_run=check_frontier(hashes, source, logs, table))


def check_frontier(hashes, source, logs, table):
    folder = "appendix-frontier/"
    def load(name):
        return obj("appendix-frontier", name+".json")
    def file(name):
        return hashes[folder+name]

    summaries = []
    todo = set()
    for mode in ["forward", "inverse"]:
        history = load("replay_"+mode)
        check(history["archive_sha256"] == hashes[SOURCE] and history["mode"] == mode and
              history["verifier_sha256"] == file("verify_history.py"), "history dependencies")
        extension = load("extension_"+mode)
        check(extension["source_sha256"] == hashes[SOURCE] and extension["engine"] == mode and
              extension["verifier"] == file("verify_extension.py") and extension["wrapper"] ==
              file("extend.cpp"), "extension dependencies")
        rows = extension["rows"]
        check(len(history["rows"]) == 128 and len(rows) == 15 and
              "Verified 128 earlier rows" in logs["history-"+mode] and
              "Verified 15 rows" in logs["extension-"+mode], "temporal coverage")
        for r in rows:
            check(r["schedules"] == r["excluded"]+len(r["pending"]), "temporal accounting")
            for w in r["pending"]:
                check(len(w) == r["period"] and w.count("1") == r["growth"], "temporal word")
                todo.add((r["base"],w))
        summaries.append(([r[:4] for r in history["rows"]],
                          [[r[k] for k in ("base","period","growth","schedules","masks_sha256")]
                           for r in rows]))
    check(summaries[0] == summaries[1], "forward and inverse schedule lists")
    old, new = summaries[0]
    check(len({tuple(r[:3]) for r in old}) == 128 and all(r[1]<48 for r in old) and
          {(b,p,g) for b,p,g,*_ in new} ==
          {(6,52,20),(6,52,25)} | {(10,50,g) for g in range(13,26)}, "frontier rows")
    def count(rows):
        return {str(b): sum(r[3] for r in rows if r[0]==b) for b in [6,10]}
    residual = table("frontier", "residual", "files")
    complete = residual["deferred_then_completed"]
    check(residual["archive_sha256"] == hashes[SOURCE] and not residual["unresolved"] and
          residual["excluded"] == count(new) == {"6":10973309,"10":146010697} and
          count(old) == {"6":1708491,"10":41145363} and
          {(r["base"],r["word"]) for r in complete} == todo and len(complete) == len(todo) == 9 and
          "All rotation classes resolved with both solvers." in logs["residual"], "residuals")
    mid = load("frontier")
    for name, sha in mid["sources"].items():
        check(hashes.get(folder+name, source.get("scripts/"+name)) == sha, "period-48 source "+name)
    ring = table("frontier", "rings", "files")
    x, y = mid["six"], mid["decimal"]
    check(mid["archive_sha256"] == hashes[SOURCE] and mid["period"] == ring["period"] == 48 and
          x["patterns"] == x["excluded"]+1 == 7346562 and x["growth"] == ring["growth"] == 20 and
          x["omitted"] == ring["pattern"] == "000101001010101001010011"*2 and
          [r["growth"] for r in y] == [15,18,21] and sum(r["patterns"] for r in y) == 21976584 and
          x["normalized_sha256"] in logs["frontier"], "period 48")
    layers = ring["normalized_counts"]
    rank = ring["cut_ranks"]
    check(ring["local_transitions"] == 13032 and len(layers) == len(rank) == 168 and
          all(row[-1] == 0 for row in layers) and
          [(d,k) for d,k,n,*_ in layers if not n] == [(1,8),(2,76),(3,76),(4,8)] and
          [r[:2] for r in rank] == [r[:2] for r in layers] and all(len(r)==21 for r in rank) and
          max(max(r[2:]) for r in rank) == ring["maximum_rank"] == 122402 and
          [(d,k,j) for d,k,*v in rank for j,r in enumerate(v,1) if r==122402] ==
          [(2,43,12),(3,43,12)] and "All 168 layers match" in logs["rings"], "ring checks")
    return dict(scope="fixed periodic ends with one growing constant run, computer-assisted",
                minimum_period_lower_bounds={"6":56,"10":52}, earlier=count(old),
                at_48={"6":x["patterns"],"10":sum(r["patterns"] for r in y)}, extension=count(new),
                residuals_closed=len(todo), ring_layers=len(layers), marked_cuts=len(rank)*19,
                maximum_marked_rank=ring["maximum_rank"])


def report(hashes, proof, source):
    # Bind numeric summaries to both archived reports and the original replay logs.
    def record(stem):
        path = "results/"+stem+".json"
        if path in proof:
            check(proof[path] == source[path], "report differs "+stem)
        with ZipFile(ROOT/SOURCE) as z:
            return json.loads(z.read(Path(SOURCE).stem+"/"+path))

    def attachments(folder, items):
        for name, sha in items.items():
            check(hashes[folder+"/"+name] == sha, "attachment "+name)

    logs = {s: (ROOT/(s+".log")).read_text(encoding="utf8") for s in LOGS}
    for name, log in logs.items():
        check(log.strip() and "Traceback (most recent call last)" not in log
              and not re.search(r"/(tmp|media|home)/", log), "invalid or untrimmed log "+name)
    for name, (wanted, count) in ARCHIVES.items():
        key = P if name == PROOF else S
        body = logs[key]
        check(body.splitlines()[0] == f"{name} {count} members {wanted}" and
              body.strip().endswith("Verified clean extraction and replay "+name), "replay "+name)
        runs = 2 if key == P else 1
        for line in ("Verified 179 theorems and 6915 declarations with two kernels and all negative controls",
                     "Verified 209 natural-number theorems with both kernels, 72 odd bases"):
            check(body.splitlines().count(line) == runs, "proof log "+key)
        check("Verified 550 balanced cuts over every field" in body and
              "Compared 23066610 classes through base 1048576 including depths and first times" in body,
              "native controls "+key)
    check("100% tests passed, 0 tests failed out of 2" in logs[S] and
          len(set(re.findall(r"Built target (\w+)", logs[S]))) == 40, "CMake")
    check(re.search(r"Ran 1487 tests in [\d.]+s\s+OK\s*\Z", logs[S+"-unittest"]), "Python tests")
    check(re.search(r"Ran 12 tests in [\d.]+s\s+OK\s+Clang replay passed\s*\Z", logs[P+"-alternate"]),
          "Clang tests")
    check(logs["wide-clang"].count("Matched ") == 13 and
          "Validated 13 extra-width schedules" in logs["wide-clang"], "extra-width cases")
    for key in ("target-gcc", "target-clang"):
        check("Verified 1048575 targets and 495 larger boundary cases with independent integers" in logs[key],
              "target scan "+key)
    check("Verified 1048575 prefix sums and 89 additional bases with GMP. Total 4325269" in
          logs["prefix-gcc"], "prefix count")
    check(hashes[PAGE] in logs["ui-verification"] and "562 theorem selectors" in logs["ui-verification"] and
          "Verified offline page in Node with a simulated DOM" in logs["ui-verification"], "review log")

    origin = "results/one_run_checkpoint_verification.json"
    check(source[origin][:12] == S and
          sha256(json.dumps(proof, sort_keys=True, separators=(",", ":")).encode()).hexdigest()[:12] == P,
          "archive names")
    snapshot = record("one_run_checkpoint_verification")
    mapped = {origin: source[origin], "LOCAL-REPLAY.md": source["LOCAL-REPLAY.md"]}
    for label in ("inherited_non_overview_files_sha256", "new_files_sha256", "overview_documents_sha256"):
        mapped.update(snapshot[label])
    check(mapped == source, "source snapshot")
    test = record("one_run_checkpoint_test_summary")
    check(test["status"] == "passed" and test["tests"] == 227, "snapshot tests")

    main = record("formal_suite")
    extra = obj("appendix-window", "formal_audit.json")
    catalogue = record("catalogue_lean")
    for item in (main, extra, catalogue):
        check(item["toolchain"] == "leanprover/lean4:v4.35.0" and
              item["nanoda"] == "nanoda_bin 0.4.19" and
              item["axioms"] == ["propext", "Classical.choice", "Quot.sound"], "checker configuration")
    kernels = ["leanchecker", "nanoda_bin"]
    check(main["accepted_by"] == extra["accepted_by"] == kernels and
          main["missing_permission_rejected_by"] == extra["missing_axiom_rejected_by"] == kernels[1:],
          "proof controls")
    targets = [name for a in main["modules"].values() for name in a]
    all_names = targets+extra["named_results"]
    check(len(main["modules"]) == 24 and len(targets) == main["targets"] == 179 and
          len(all_names) == len(set(all_names)) == 205 and main["declarations_checked"] == 6915 and
          extra["declarations"] == 4582 and len(main["damaged_proofs_rejected_by_both"]) == 24 and
          len(extra["damaged_rejected_by_both"]) == 5, "named targets")
    check(extra["dependencies_archive_sha256"] == hashes[PROOF], "window imports")
    for k, sha in main["sources"].items():
        path = "formal/"+k
        check(proof[path] == sha == source[path], "module "+path)
    for k, sha in main["artifacts"].items():
        check(proof["export/"+k] == sha, "export "+k)
    for k, sha in extra["sources"].items():
        check(hashes.get("appendix-window/"+k, proof.get("formal/"+k)) == sha, "window source "+k)
    attachments("appendix-window", extra["artifacts"])
    attachments("appendix-window", {"offset_plan.cpp": extra["generator_sha256"],
                                    "verify_window.py": extra["verifier_sha256"]})
    for mode in ("source", "saved"):
        log = logs["window-"+mode]
        check("Both kernels accepted 26 targets and 4582 declarations" in log and
              all("Both kernels rejected damaged proof "+key in log
                  for key in extra["damaged_rejected_by_both"]) and
              "Verified all five window modules from "+mode in log, "window "+mode)
    extra_checks = check_chapters(hashes, proof, main, logs, all_names)
    check(len(all_names) == len(set(all_names)) == 562, "expanded names")
    decimal_checks = check_data(hashes, source, logs)
    ordinary = record("ordinary_catalog")
    entries = {row["base"]: row for row in ordinary["entries"]}
    check(len(entries) == len(ordinary["entries"]) == catalogue["base_count"] == 209 and
          sum(b%2 for b in entries) == catalogue["odd_base_count"] == 72, "seed bases")
    known = []
    for name, batch in catalogue["batches"].items():
        known.extend(batch["bases"])
        check(batch["kernel_replay"] == kernels and
              batch["wrong_proof_rejected_by_both"] in {"Catalogue.base"+str(b) for b in batch["bases"]},
              "batch "+name)
        for end, key in ((".lean", "source_sha256"), (".ndjson", "export_sha256")):
            check(proof["catalogue/"+name+end] == batch[key], name+end)
        line = f"Checked {name} {len(batch['bases'])} explicit seed statements and both kernels"
        check(logs[P].count(line) == 2 and logs[S].count(line) == 1, "missing batch "+name)
    check(sorted(known) == sorted(entries) and len(catalogue["batches"]) == 12, "catalogue")
    with ZipFile(ROOT/PROOF) as z:
        lines = z.read(Path(PROOF).stem+"/catalogue/starts.tsv").splitlines()
    seen = set()
    digits = 0
    for row in lines:
        tag, ds = row.split(b"\t")
        b = int(tag)
        check(b not in seen and sha256(ds).hexdigest() == entries[b]["seed_sha256"], "seed digest")
        seen.add(b)
        values = list(map(int, ds.split(b",")))
        check(values[0] and min(values) >= 0 and max(values) < b and
              len(values) == entries[b]["length"], "base-"+str(b)+" digits")
        digits += len(values)
    check(seen == set(entries) and digits == catalogue["seed_digits"] == 502329, "catalogue digits")

    inverse = record("inverse_interval")
    positive = record("positive_steps")
    six = record("six_cuts")
    pos = obj("appendix-conventions", "prefix_counts.json")
    scan = obj("appendix-window", "target_scan.json")
    attachments("appendix-window", scan["inputs"])
    for filename, want in pos["inputs"].items():
        actual = proof.get("scripts/"+filename) if filename.endswith(".cpp") else hashes["appendix-conventions/"+filename]
        check(want == actual, "prefix inputs "+filename)
    check((inverse["first"], inverse["last"], inverse["classes"]) == (2, 1048576, 23066610) and
          inverse["positive_minus_strict"] == pos["total"] == 4325269 and
          inverse["last"] == scan["last"] == pos["through"] and
          scan["count"] == pos["tested_prefixes"] == 1048575, "ranges")
    check(len(six["cuts"])*len(six["rows"]) == 550, "balanced cuts")
    for row in pos["samples"]:
        h = row["histogram"]
        check(sum(h.values()) == row["bound"]-1 and
              sum(int(k)*v for k, v in h.items()) == row["total"], "histogram "+str(row["bound"]))
    hist = scan["histogram"]
    even = scan["even_bases"]
    hits = sum(hist.values())-hist["clear"]-hist["power"]
    ehits = sum(even.values())-even["clear"]-even["power"]
    check((hits, ehits, hist["clear"], hist["power"]) == (183914, 91965, 864641, 20), "window totals")
    # Count intervals independently, including the exceptional lines.
    q = 0
    for n in range(1, 21):
        table = scan["cumulative_by_exponent"][str(n)]
        m = 1 << n
        expected = {"power": n, "early": m//6, "five": int(n>=3), "decimal": int(n>=4),
                    "six": (n+1)//4, "line": (n+1)//6, "late": q}
        expected["clear"] = m-1-sum(expected.values())
        check(table == {k: v for k, v in expected.items() if v}, "histogram at 2^"+str(n))
        q += max(0, (9*m+4)//8-max(m+3, (48*m+68)//43)+1)
    check(table == hist, "last histogram")

    finite = obj("appendix-290", "finite_290.json")
    longest = obj("appendix-290", "record.json")
    attachments("appendix-290", finite["inputs"])
    check(finite["seed"] == 290 and finite["base"] == 4 and finite["first"] == 0 and
          finite["through"] == 4194304 and finite["palindrome_hits"] == 0 and
          sum(finite["first_mismatch_histogram"].values()) == finite["states"] == 4194305 and
          finite["first_mismatch_histogram"]["35"] == 1, "finite replay")
    check(logs["290-clang"].count(finite["stdout_sha256"]) == 2 and
          "full independent Python replay" in logs["290-independent"] and
          "agreed on the whole record state 2224820" in logs["290-record"], "base-four logs")
    earlier = positive["finite_290"]
    snapshots = {x["step"]: x for x in finite["checkpoints"]}
    check(sorted(snapshots) == sorted([0, 100000]+[1 << j for j in range(23)]) and
          snapshots[earlier["steps"]]["integer_be_sha256"] == earlier["final_integer_be_sha256"],
          "checkpoints")
    check(all(longest[key] == v for key, v in finite["records"][-1].items()), "record")
    for row in (snapshots[4194304], longest):
        name = f"appendix-290/state_{row['step']}.bin"
        check(hashes[name] == row["integer_be_sha256"], "state "+name)
        raw = (ROOT/name).read_bytes()
        num = int.from_bytes(raw, "big")
        width = (num.bit_length()+1)//2
        check(raw[0] and width == row["digits"], "minimal width "+name)
        def at(i):
            return (num >> (2*i)) & 3
        gap = next(i for i in range(36) if at(i) != at(width-1-i))
        if row is longest:
            check(gap == longest["matched_pairs"] == 35 and
                  "".join(str(at(i)) for i in range(36)) == longest["from_low_end"] and
                  "".join(str(at(width-1-i)) for i in range(36)) == longest["from_high_end"], "end pairs")
    return {
        "status": "pre-archive package, no priority or personal review attestation",
        "snapshot_files": snapshot["inventory_size_excluding_this_manifest"]+1,
        "archive_and_page_sha256": {k: hashes[k] for k in [PROOF, SOURCE, PAGE]},
        "verification_scope": "Hashes, shared sources, saved reports and replay logs. Re-execution is separate.",
        "kernels": {"lean": main["toolchain"], "nanoda": main["nanoda"],
                    "axioms": main["axioms"], "accepted_by": kernels,
                    "declaration_counts_overlap": True},
        "appendices": extra_checks,
        "independent_checks": decimal_checks,
        "theorems": {"additional_named_excluding_window": sum(CHAPTERS.values()),
                     "named_main": len(targets), "additional_window": len(extra["named_results"]),
                     "all_named": len(all_names), "main_declarations": main["declarations_checked"],
                     "window_declarations": extra["declarations"],
                     "rejected_mutations": {"main": 24, "window": 5, "catalogue": 12}},
        "explicit_seeds": {"bases": len(entries), "odd_bases": catalogue["odd_base_count"],
                           "digits": digits, "batches": len(catalogue["batches"]),
                           "predicate": catalogue["theorem_predicate"],
                           "positive_time_corollary": "VanLandingham.of_strict"},
        "tests": {"snapshot_focused": test["tests"], "fresh_extraction_unittest": 1487,
                  "cmake_engines": 38, "ctest": 2, "extra_width_controls": 13,
                  "clang_ubsan_unittest": 12, "counts_overlap": True,
                  "browser_layout_checked": False, "offline_page": "Node, simulated DOM"},
        "ancestor_comparisons": {"first_base": inverse["first"], "last_base": inverse["last"],
                                 "classes": inverse["classes"], "balanced_tensor_cuts": 550,
                                 "decimal": positive["entrances"]["decimal_first_hit"],
                                 "decimal_members": positive["entrances"]["decimal_members"],
                                 "positive_minus_strict_through_arrival": pos["total"]},
        "target_window": {"scope": scan["scope"], "first": scan["first"], "last": scan["last"],
                          "hits": hits, "hits_in_even_bases": ehits, "by_case": hist,
                          "additional_boundaries": scan["additional_boundaries"]},
        "base4_290": {"status": finite["status"], "last": snapshots[finite["through"]],
                      "palindromes": 0, "record": longest, "whole_integer_checks": len(snapshots)},
    }


def inspect():
    files = {}
    for name in inputs():
        path = ROOT/name
        check(path.is_file() and path.resolve() == path, "missing or indirect file "+name)
        files[name] = file_sha(path)
    for name in (PROOF, SOURCE, PAGE):
        check((ROOT/(name+".sha256")).read_bytes() == manifest({name: files[name]}), "sidecar "+name)
    inner = [nested(ROOT/k, files[k]) for k in (PROOF, SOURCE)]
    result = report(files, *inner)
    data = (json.dumps(result, sort_keys=True, indent=2)+"\n").encode()
    files["verification.json"] = sha256(data).hexdigest()
    return files, data


def pack(dest, files, data):
    """Create a reproducible archive without bundling unrelated files."""
    dest.mkdir(parents=True, exist_ok=True)
    prefix = TITLE+"/"
    sums = manifest(files)
    parts = {"verification.json": data, "SHA256SUMS": sums}
    inventory = {**dict(sorted(files.items())), "SHA256SUMS": sha256(sums).hexdigest()}
    with TemporaryDirectory(dir=dest) as tmp:
        staged = Path(tmp)/(TITLE+".zip")
        with ZipFile(staged, "w") as z:
            for name, want in inventory.items():
                raw = parts[name] if name in parts else (ROOT/name).read_bytes()
                check(sha256(raw).hexdigest() == want, "stale input "+name)
                zi = ZipInfo(prefix+name, date_time=(2026, 12, 19, 0, 0, 0))
                zi.create_system = 3
                zi.external_attr = 0o100644 << 16
                method = ZIP_STORED if name.endswith(".zip") else ZIP_DEFLATED
                z.writestr(zi, raw, compress_type=method, compresslevel=6)
                del raw
        with ZipFile(staged) as z:
            check(z.namelist() == [prefix+key for key in inventory], "ZIP order")
            for name, want in inventory.items():
                with z.open(prefix+name) as f:
                    check(digest(f) == want, "bad member "+name)
        archive = dest/staged.name
        sidecar = dest/(staged.name+".sha256")
        sha = file_sha(staged)
        if archive.exists():
            check(file_sha(archive) == sha, "different ZIP already present, choose another output folder")
        else:
            staged.replace(archive)
        listing = manifest({archive.name: sha})
        if sidecar.exists():
            check(sidecar.read_bytes() == listing, "different checksum already present")
        else:
            sidecar.write_bytes(listing)
        print(archive.name, len(inventory), "members,", archive.stat().st_size, "bytes,", sha)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repack-to", type=Path, help="also rebuild the verified bundle in this directory")
    args = parser.parse_args()
    files, data = inspect()
    check((ROOT/"SHA256SUMS").read_bytes() == manifest(files), "outer manifest mismatch")
    check((ROOT/"verification.json").read_bytes() == data, "verification report mismatch")
    print("Verified", len(files), "outer files, 113 proof and 2825 research ZIP members.")
    print("Checked reports and logs for 562 named theorems, 209 seeds and the finite experiments.")
    print("This integrity check does not re-execute the proof checkers or searches.")
    if args.repack_to is not None:
        pack(args.repack_to, files, data)


if __name__ == "__main__":
    main()
