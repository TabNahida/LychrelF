# Exclusions for a single growing constant run

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Consider a return with two finite ends, periodic in phase, around a
single growing run of one repeated digit. The digit may change from
one phase to the next. A period `p` counts individual reverse-and-add
steps and `g` is the increase of the length over a period. The ends
need no prescribed width bound. An eventual orbit of this form supplies
a candidate after an arbitrarily long initial transient.

**Under these hypotheses**, the period must be **at least 56 in base 6**
and **at least 52 in base 10**. These are necessary conditions. The
calculation supplies no example at those periods. Multiple growing
runs, nonconstant repeated blocks and arbitrary trajectories such as
196 are outside this conclusion. The full finite exclusions are
computer-assisted. Their scope goes beyond the Lean statements.

## Coverage

The frozen research ZIP's `docs/one-run-frontiers.md` gives the
schedule enumeration, the two original algorithms and the earlier
period bound of 48. The following results supersede its list of open
cases. Existing arithmetic restrictions and the archived runs through
period 20 are used as there. For base six, `4 | p`, `5 | g` and
`p/3 ≤ g ≤ p/2`. In decimal, `p` is even. The [strict lower growth
bound](../appendix-strict/README.md) gives `p < 4g`. At `2g = p`,
[the orbit argument](../appendix-orbit/README.md) requires `72 | p`.
At period 48 the bulk digit and residue conditions then leave
`g = 15,18,21` in base ten. In base six the only option is `g = 20`.

| Base | Period | Growth | Rotation classes tested |
|---|---|---|---:|
| 6 | Earlier rows below 48 | 8 cases | 1,708,491 |
| 10 | Earlier rows below 48 | 120 cases | 41,145,363 |
| 6 | 48 | 20 | 7,346,562 |
| 10 | 48 | 15, 18, 21 | 21,976,584 |
| 6 | 52 | 20, 25 | 10,973,309 |
| 10 | 50 | 13 through 25 | 146,010,697 |

The histories are reproduced with independent forward and inverse
C++ implementations. In the final two rows the initial runs defer
large cases at a three-million-entry budget. The two solvers agree
on schedule digests. [verify_pending.py](verify_pending.py) takes the
**union** of their deferred words and reruns every one separately
in both directions. [residual.json](residual.json) contains all
nine completions and an empty unresolved list. A budget cutoff alone
never counts as an exclusion.

## The last base-six class at period 48

[frontier.json](frontier.json) records one deliberate omission from
both temporal runs. Its growth bits are two copies of

~~~text
000101001010101001010011
~~~

One may group the additions into ten phases ending with an overflow
in each half. The cut labels need not repeat at the halfway point.
The test therefore takes **twenty** phases to close a walk.

Start from the periodic cut in the constant middle. The exterior
is a different cut. On a shortest successful outward path the first
layer must change at least one label, since otherwise this first
layer could be removed. Mark exactly those first-layer changes. A
realization must contain a mark somewhere on its twenty-phase walk.

At each layer combine the previous graph with the inverse column
relation. A vertex `v` and a new opposite digit sum `q` give index
`11v+q`. Each local edge carries a new boundary label, and after the
first layer it inherits the mark. Delete edges with impossible sources
or sinks. Keep the union of edges lying on closed twenty-phase walks
containing a mark. Any realization that can reach the exterior must
survive these tests at every preceding layer. After each lift also
restrict to the exterior labels and test closure again.

The two C++ programs and an independent Python bit-mask computation
agree on 13,032 local transitions and all 168 digit-depth rows. No
exterior walk survives at any depth. For middle digits 1 and 4 the
whole graph is empty at depth 8. For 2 and 3 it is empty at depth 76.
Thus no length cutoff on the putative ends is required. See the
[layer report](rings.json) and the [marked-walk ranks](../appendix-atg/README.md).

## Reproduction from this directory

~~~sh
python3 -I -B verify_history.py forward
python3 -I -B verify_history.py inverse
python3 -I -B verify_frontier.py
python3 -I -B verify_ring.py
python3 -I -B verify_extension.py forward
python3 -I -B verify_extension.py inverse
python3 -I -B verify_pending.py
~~~

Use Python 3.11 or later, a 64-bit host, GCC, Clang and the original
research ZIP in the parent directory. The runs can take hours and use
several GiB. Each script compares with the stored reports by default.
The typed formal result for the marked-walk rank formula is separate
from these numerical comparisons.
