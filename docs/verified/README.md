# Verified reverse-and-add results

**English** · [简体中文](README.zh-CN.md)

[LychrelF](../../README.md) · [Base index](../bases.md) · [Map of results](#map-of-results) · [Archive record](../submission-status.md)

This edition joins the main proof suite, the concrete seed catalogue
and 19 research appendices. The arithmetic uses positive integers with
canonical base expansions. Reverse-and-add continues after a palindrome
when counting later visits.

**Evidence.** Lean 4.35.0 and Nanoda 0.4.19 accepted the exported
proofs of **562 distinct named results** (179 main and 383 in the
appendices) and, separately, 209 concrete seed statements including
72 in odd bases. The declaration counts of dependency closures overlap.
The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
The checkers also reject the supplied mutations. Code-generated data
are checked within Lean where specified. The finite orbit checks,
some counting and tensor estimates, and the full native period searches
have separate verification paths.

## Restore a runnable copy

From the repository root use a fresh output directory. The checked-in
tree keeps source files readable and compresses large tables and proof
exports with XZ. Git LFS and a separate data service are unnecessary.
Run appendix commands in the **restored directory**, where the compressed
inputs and pinned ZIP dependencies have been reconstructed.

~~~sh
python3 -I -B docs/verified/restore.py
cd build/verified
sha256sum --quiet -c SHA256SUMS
python3 -I -B verify_bundle.py
~~~

The [restorer](restore.py) uses only the Python standard library, a
complete checkout and local disk. No Git history is required. Use
Python 3.11 or later and allow several GiB of free space. Optional
`--output DIR` selects a new destination. Adding `--zip` also reconstructs
and compares the byte-for-byte outer ZIP in `DIR/repacked`.
ZIP reproduction uses the zlib implementation described in
[distribution.json](distribution.json). If zlib changes the compressed
bytes, the restorer fails closed. No downloads occur during restoration.

The two nested archives preserve the earlier
[research checkpoint](https://github.com/TabNahida/LychrelF/commit/da9da84de4bebf6241cdb3a88b85be5a00175b89).
Their manifests, original versions of files changed or removed since
that checkpoint and a Chinese offline review with its UI tests are in
[support.zip](support.zip). Run `sha256sum` inside the restored directory.
The hashes in `SHA256SUMS` describe the original package, including the
original typesetting, while GitHub shows the edited reading copies.
Unchanged sources come from the checkout. For current builds see the
[xmake guide](../native-search.md). [Verification data](verification.json)
give the exact file identities, completion logs, and test counts.
The original archive logs describe the earlier checkout, including
the archival status at the time. They do not certify this later revision.

### Recheck the proofs

Install the indicated Lean toolchain with elan, including `leanchecker`,
`leanexport` and `nanoda_bin`. Mathlib is unnecessary. The following
commands assume that the current directory is `build/verified`.
The first two replay the same theorems from the export and from Lean
sources respectively.

~~~sh
python3 -I -B appendix-hit/verify_hit.py --saved
python3 -I -B appendix-hit/verify_hit.py
python3 -I -B appendix-middle/verify_middle.py --saved
python3 -I -B appendix-exact/verify_exact.py --saved
~~~

The last command can require hours. The chapter guides give full
source build commands and the native C++20 and Python cross-checks.
GCC, Clang, GMP and OpenMP are used by the computational controls.
For the main suite and the seed statements, extract
`LychrelF-proofs-825bf77add70.zip` inside the restored directory
and follow its README. The source-level historical checks that inspect
old Git objects need a full clone. Hash verification alone does not
rerun the experiments or proof kernels.

## Map of results

| Topic | Evidence and scope |
|---|---|
| Definitions | [Positive-time and strict conventions](../positive-steps.md), [ancestors](../five-chains.md) and [the difference in counts](appendix-conventions/README.md) |
| Any base | [One-step palindrome criterion](appendix-hit/README.md), [finite traces at larger widths](appendix-lift/README.md), [seven-digit target window](appendix-window/README.md) |
| Explicit seeds | [Main Lean guide](../formal-suite.md), [209 proofs by base](../bases.md#kernel-checked-seeds), [catalogue](../catalogue-lean.md), [concrete digits](catalogue/starts.tsv) |
| Base four | [290 through 4,194,304 additions](appendix-290/README.md). Positive-time minimum 255. Strict minimum 290 or 318 |
| Decimal visits | [Growth and 196](appendix-orbit/README.md), [prefix bounds](appendix-density/README.md), [sharp intercepts at weight seven](appendix-seventh/README.md) |
| First twelve records | [Minimum times](appendix-peaks/README.md), [early schedules](appendix-early/README.md), [classification table](appendix-middle/README.md) |
| Twelfth record | [Spatial certificate](appendix-strip/README.md), [unconditional Lean theorem](appendix-exact/ExactRecords.lean), [time certificate](appendix-exact/README.md), [independent counts](appendix-equality/README.md) |
| Fixed ends and one growing run | [Decimal obstruction](appendix-decimal/README.md), [strict growth](appendix-strict/README.md), [computational period exclusions](appendix-frontier/README.md) |
| Matrix ranks | [Marked walks](appendix-atg/README.md), [digit ordering for record inputs](appendix-paired/README.md), [earlier entrance tensors](../entrance-tensor.md) |

The palindrome frequency bound limits the number of future visits but
does not rule out a first visit by 196. The period lower bounds 56
and 52 in bases six and ten only concern the fixed-end, single-run
model. The rank results concern specified matrix flattenings.

## Provenance

The [proof revision](https://archive.softwareheritage.org/swh:1:rev:acf96f3d8bf769a4419f8a003f1cb968daa6aa1d/)
was archived on 20 December 2026. The [earlier evidence review](../release-evidence.md) distinguishes
prior work, proved statements and experimental observations. For the
public repository see [LychrelF](https://github.com/TabNahida/LychrelF).
Cite an exact revision when referring to a specific result. The project
[license](../../LICENSE) is included. OpenAI Codex assisted with
research, code, formalization, verification and writing. The checks
establish the stated mathematical and computational evidence without
any claim of priority, personal review or peer review.
