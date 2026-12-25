# Citing the research and reproducing the archives

## Preliminary results archived on 20 December 2026

**Tab Ye.** *LychrelF — Find Lychrel Number*. Preliminary research,
20 December 2026. [Source and proofs on GitHub](https://github.com/TabNahida/LychrelF/tree/acf96f3d8bf769a4419f8a003f1cb968daa6aa1d).

| Record | Value |
|---|---|
| Revision SWHID | [`swh:1:rev:acf96f3d8bf769a4419f8a003f1cb968daa6aa1d`](https://archive.softwareheritage.org/swh:1:rev:acf96f3d8bf769a4419f8a003f1cb968daa6aa1d/) |
| Snapshot SWHID | [`swh:1:snp:2a4f9c77c1ed4f4b3126d6c05f0ae763980fe421`](https://archive.softwareheritage.org/swh:1:snp:2a4f9c77c1ed4f4b3126d6c05f0ae763980fe421/) |
| Visit time | 2026-12-20 01:07:04.719 UTC |
| Software Heritage | [Request 2782002](https://archive.softwareheritage.org/api/1/origin/save/2782002/) succeeded with a full visit |
| Root directory | [`4b037a74d44e870c809f6d5ddbe3f216b31e3fcf`](https://archive.softwareheritage.org/api/1/revision/acf96f3d8bf769a4419f8a003f1cb968daa6aa1d/) |

Use this revision for the [209 explicit seeds](catalogue-lean.md) and the
[first twelve decimal records](verified/appendix-middle/README.md).
The archive identifies the source at the time of the visit. The
[verification guide](verified/README.md) describes the mathematical checks.
The current GitHub checkout has bilingual guides and uses xmake for native builds.
The restorer preserves the original text and checksums of the proof package.

## Historical packages

The sections below describe earlier checkpoints. Use the
[restorer](verified/README.md#restore-a-runnable-copy) for a current
checkout. Historical scripts that check every source file, including
Markdown, need the matching files and Git history. For the original
source package use [da9da84](https://github.com/TabNahida/LychrelF/tree/da9da84de4bebf6241cdb3a88b85be5a00175b89).

### Archive verified on 19 December 2026

Software Heritage accepted [Save Code Now request 2780210](https://archive.softwareheritage.org/api/1/origin/save/2780210/)
for the [public Git repository](https://github.com/TabNahida/LychrelF).
The task succeeded with a full visit. The [snapshot](https://archive.softwareheritage.org/api/1/snapshot/8b3c3c781ead640e32165a56189957a71765f53f/)
resolves HEAD to refs/heads/main and that branch to
[swh:1:rev:45c0a7e1795537237495476398fbc65dc23498c8](https://archive.softwareheritage.org/swh:1:rev:45c0a7e1795537237495476398fbc65dc23498c8/).
The [revision metadata](https://archive.softwareheritage.org/api/1/revision/45c0a7e1795537237495476398fbc65dc23498c8/)
gives directory `5da9776a7d4cd08182a16c378d2fa9ad2e5f5be7`, identical to
the Git tree. The [receipt](../results/software_heritage.json) records
the comparison fields. This archive identifies the public files as
they stood at that commit. Later work in the working directory, including
the external checker supplement, has a separate provenance.

See the [archive API](https://archive.softwareheritage.org/api/1/origin/save/doc/)
and the [ethical charter](https://www.softwareheritage.org/legal/users-ethical-charter/).
Archival provides a stable source reference. No result is certified by the archive.

### Reproduce the first proof bundle

~~~sh
python3 -B scripts/package_coded.py --replay
cd build/release
sha256sum -c LychrelF-coded-45c0a7e17955.zip.sha256
~~~

The [packer](../scripts/package_coded.py) reads 15 named blobs from
the Git object database. It checks the Git tree against the receipt
and the proof digest against three reports. The compact ZIP contains
these files, three later files for additional verification, a README,
a provenance record and SHA256SUMS. Replay uses a clean directory and
isolated Python imports. The ZIP carries no submission metadata.
An optional `--creator 'Family name, Given names'` writes a separate
local Zenodo metadata draft. This command has no upload operation.

The [external check](../scripts/verify_coded_export.py) uses an installed
Lean 4.35.0 release with elan, leanchecker, leanexport and Nanoda.
It compiles the source, replays the module and exports the dependency
closure of 17 explicit statements, checking the names and the exact
axiom list. Lean replays the export from an empty environment.
Nanoda independently checked all 3,137 declarations. Both rejected
a copy in which the proof of `Coded.different_shells` was replaced
by a sort. Removing `Quot.sound` from the permission list caused
Nanoda to reject the unchanged export. See the [machine report](../results/coded_export.json).
For inspection use `python3 -B scripts/verify_coded_export.py --keep build/release/lean-export`.
The export is reproducible from source and omitted from the ZIP.

### Other platforms

No Zenodo record, DOI, OEIS edit or new sequence was submitted.
The [evidence review](release-evidence.md) distinguishes the formal
theorems, additional finite computations, related work and unresolved
questions. There is no priority or human-review attestation.

* **Zenodo.** Follow the [deposit instructions](https://help.zenodo.org/docs/deposit/create-new-upload/),
  [creator fields](https://help.zenodo.org/docs/deposit/describe-records/creators/),
  [license fields](https://help.zenodo.org/docs/deposit/describe-records/licenses/),
  [terms](https://about.zenodo.org/terms/), [policies](https://about.zenodo.org/policies/)
  and [generative AI guidance](https://support.zenodo.org/help/en-gb/13-policies/227).
  Review the actual human research contribution and the scope of the AI
  assistance before considering a deposit. Confirm who created the work,
  their permission to distribute it, the exact GPL version option and
  attribution of previous results. The local draft uses the repository's
  GPL version 3 text as the basis for a proposed `gpl-3.0-only` entry.
  The draft discloses the role of AI in the mathematics and software.
  Only responsible human creators or eligible organisations belong in the
  citation. Machine checking alone cannot settle research provenance.
* **OEIS.** Check the [real-name rule](https://oeis.org/wiki/New_Users),
  [contributor license](https://oeis.org/wiki/The_OEIS_Contributor%27s_License_Agreement),
  [submission process](https://oeis.org/Submit.html) and
  [AI guidance](https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions_is_Forbidden).
  A registered human contributor must understand and verify material
  they submit. Review [A077404](https://oeis.org/A077404) for relevance
  to the explicit ternary proof and [A126116](https://oeis.org/A126116)
  for the base-six orbit interpretation. The former evidence does not
  determine the least ternary Lychrel number. No complete AI-written
  comment or reply to an editor is supplied.

### Local growth and source packages

The local [packer](../scripts/package_local.py) also produces a compact
growth supplement and a snapshot of the current committed sources. The commands below stay on
the local machine with the required tools already installed.

~~~sh
python3 -B scripts/package_local.py growth --replay
python3 -B scripts/package_local.py source --replay
~~~

The growth supplement includes both Lean sources, the exported
dependency closure for the five [growth statements](two-pair-growth.md),
the checker configuration and statement text, the [integer cycle
mean code](growth-means.md) and the reports. [Lean and Nanoda](../results/growth_export.json)
checked 3,451 declarations. There are shared arithmetic dependencies
with the earlier proof bundle. Adding the two declaration counts
would overcount. The controls used a false proof term and a missing
axiom permission. Both checks failed as required.

Run source packaging from a clean checkout with xmake 3.0 or later
for native replay. The new filename uses the first twelve hexadecimal
digits of a hash of the sorted file checksums, including the replay guide.
The packer reads the tracked project paths at HEAD, rejects changed
sources and checks each digest again while writing. For the original
`results/one_run_checkpoint_verification.json` and its test log,
use the matching historical checkout described above.
ZIP members have fixed ordering, permissions and timestamps. Each
package has a separate SHA-256 file. Extracted files can be checked
using SHA256SUMS from the top directory inside the ZIP. The source
archive adds LOCAL-REPLAY.md for the [native and Lean replays](native-search.md).
Large census reruns are separate. Building a ZIP with a stale source
fails before replacing an existing package.

The source archive excludes Git history, draft platform metadata,
compiled binaries and scratch files. Work added after the first visit
is included in the 20 December revision listed above.

### Combined local proof archive

The combined package includes the [179 named results](formal-suite.md),
the [209 selected seeds](catalogue-lean.md), all exported dependencies,
the sources needed to recompile the proofs, the digit table and
the [even-base checks](power-entrance.md), [two first-check conventions](positive-steps.md),
[all-base inverse tests](five-chains.md) and [six-digit rank checks](six-cuts.md). There are
twelve catalogue exports and one joint export. The shared checker
lemmas appear repeatedly. The proofs archive and the research
snapshot have different contents and independent checksums.

Run these steps in a full source tree with the tools installed.
The first two commands can take minutes. For concurrent batches use
`--workers 3` on the catalogue command and the packer if memory permits.

~~~sh
python3 -I -B scripts/verify_formal_suite.py --keep build/release/joint-export
python3 -I -B scripts/verify_catalogue_export.py --keep build/release/catalogue
python3 -I -B scripts/catalogue_digits.py build/release/catalogue/starts.tsv --make
python3 -I -B scripts/package_local.py proofs --replay
~~~

The proof archive's filename uses the first twelve hexadecimal digits
of the SHA-256 of the sorted compact JSON mapping member paths to
digests before adding SHA256SUMS. Use the separate `.zip.sha256` file
for the byte digest of the complete ZIP. The packer verifies the input
bindings before replacing an archive. Replay verifies every member,
checks the saved exports, recompiles all the Lean sources in fresh
directories, checks the integer controls and verifies all member
hashes again. The source snapshot replay includes fresh generation
of the proof batches from the original witnesses.
