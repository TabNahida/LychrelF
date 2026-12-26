# Selected research notes

**English** · [简体中文](research-notes.zh-CN.md) · [Topic index](topics.md)

[Project](../README.md) · [Documentation](README.md) · [Verification](verified/README.md)

This annotated list covers the structural searches and their limits.
For ordinary Lychrel numbers start with the [base index](bases.md).

## Reference examples and proof methods

- [Reference proofs](reference-proofs.md): all phases, reversals,
  polynomial expansions, entry paths, and non-palindrome arguments for
  binary 22 and base-four 318; sources for the other reference constructions.
- [Carry and modular analysis](carry-and-modular-analysis.md): complete
  one-step palindrome criteria, the binary exception, block carry maps,
  counting consequences, and a rigorous limitation of fixed coprime moduli.
- [Exact symbolic method](symbolic-method.md): the derivation from
  repeated digits and words to polynomial identities, seed-entry induction,
  and an exhaustive root-bound proof of non-palindromicity.
- [Family classification](family-classification.md): exact phase
  rotations and parameter shifts, cycle-boundary handling, witnesses,
  and the distinction between seed counts and family counts.
- [Power-of-two bases](power-of-two-family.md): a common construction
  and its algebraic transitions for every base `b=2^r`.
- [Binary core dynamics](binary-core-dynamics.md): a finite core map,
  a sufficient infinite-step criterion, and three constructions with two
  independent parameters, including a repeated three-bit block.
- [Beyond the carry boundary](nonpower-boundaries.md): exact
  overshoot words in arbitrary bases, wider-core successors, and explicit
  counterexamples to extending the original family to all even bases.
- [Direct symbolic exploration](symbolic-orbits.md): searching entire
  templates, proving each edge, and handling parameter-shift recurrences.
- [Two growing runs](two-front-dynamics.md): restrictions on their
  digits and an exact reversal rule for quadratic coefficient triples.
- [Coefficient-orbit certificates](coefficient-orbit-method.md): exact
  reversals without fitting, common parameter bounds, and scaled closure.
- [Known-family mutations](known-family-mutations.md): a simultaneous
  17-choice theorem and shorter certified predecessors in base 17.

## Binary waiting and return paths

- [Exact backward padding for arbitrary finite waits](binary-backward-padding.md):
  a universal three-wait recovery theorem, exact preimage automata, sharpness,
  and all-gap guards after the original prefix image.
- [Universal waiting absorption](binary-waiting-absorption.md):
  a sixteen-state proof, padding growth under arbitrary waits, quantitative
  reset guards, and an exact counterexample to a stronger image invariant.
- [Complete binary two-cycle waiting language](binary-waiting-attractor.md):
  a minimal 48-state partial DFA and an exponentially branching family.
- [Exact binary output languages](binary-output-language.md):
  a complete 429-state image automaton, finite-center preimage decisions,
  and a counterexample to the proposed four-phase closure.
- [Guarded binary return bounds](binary-guarded-return-bounds.md):
  bounds nine and 57, complete restricted graphs, and parent-specific
  component budgets including transients and short initial middles.
- [All-width binary zero guards](binary-zero-guard-prefix.md):
  complement reduction, an endpoint invariant, and a complete finite-center
  obstruction forcing carry 17 one after a guarded prefix.
- [All-width short-wait padding](binary-short-wait-padding.md):
  complete proofs for waiting counts zero through three, sound leaf pruning,
  and the original four-phase closure proposal, now disproved by the exact
  output-language result. The backward theorem now settles arbitrary finite gaps.
- [Actual binary reinjection structure](binary-reinjection-structure.md):
  a residue invariant, an exact finite-center criterion, bounded padding
  observations, and a documented incomplete temporal graph.
- [Arbitrary-gap binary carry language](binary-return-carry-language.md):
  complete finite-star closure, a seven-state boundary intersection,
  two necessary prefix templates, and an explicitly incomplete gap-two frontier.
- [Flexible binary returns](binary-flexible-returns.md):
  all compatible carries and arbitrary zero/one waiting choices,
  complete recurrent graphs, and transient-aware finite bounds.
- [Actual completed binary returns](binary-completed-returns.md):
  necessary-and-sufficient core reinjection arithmetic, free visible
  carries, and counterexamples to transferring fixed-carry or padding
  arguments to the broader return map.
- [Actual infinite binary waits](binary-waiting-loops.md): exact
  families, padding conjugacy, reset/recovery compatibility, and a
  complete classification of initial middles through width twelve.
- [Variable binary returns](binary-variable-returns.md): complete
  bounded-width gap languages and an all-width projection barrier to
  excluding arbitrary gaps using the current inward approximation.
- [Binary middle recurrence](binary-middle-recurrence.md): a bound
  of 29 consecutive copies of one prescribed return, uniformly over all
  finite middle lengths; longer variable-control paths remain open.
- [Binary middle compatibility](binary-return-compatibility.md):
  exact finite realization, a uniform nonpalindromic four-step reset,
  and actual unchanged/decreasing buffer-depth returns;
  [independent review](binary-return-compatibility-review.md).
- [Binary buffer returns](binary-buffer-return.md): explicit local
  returns at every exterior width show that the current arbitrary-gap,
  independent-carry graph cannot become empty. They do not construct
  an actual recurrent trajectory;
  [independent review](binary-buffer-return-review.md).

## Carry hierarchies and suffixes

- [2-adic carry hierarchy](dyadic-hierarchy.md): exact loop domains
  converge to the unique 2-adic root of `8b^2+29b+38`. Each finite
  prefix has arbitrarily large legal bases, but no fixed positive base
  supports the entire chain; [independent review](dyadic-hierarchy-review.md).
- [Dyadic chain acceleration](dyadic-chain-acceleration.md): a full
  quadratic invariant, exact stopping times and jumps, all first exits,
  and an all-index classification of centers on the repeated branch.
- [All dyadic exits](dyadic-exits.md): sixteen exact symbolic edge
  families at every hierarchy level and complete bounded suffix controls.
- [All-index short suffixes](dyadic-short-suffixes.md): complete
  two-edge classification, a universal odd numerator and conic reduction,
  and negative-index anchors for all-index lifting exclusions.
- [Four-edge suffix classification](dyadic-four-suffixes.md): an
  all-base, all-index classification and a sharp five-edge minimum for
  nonbinary acceptance in the specified branch.
- [Five-edge suffix classification](dyadic-five-suffixes.md):
  complete all-base and all-index decisions using convex envelopes,
  exact band support, closed recurrence orbits, and full digit checks.
- [Six-edge suffix classification](dyadic-six-suffixes.md):
  complete all-base and all-index closure, twelve distinct binary cores,
  and the known cores in bases 27026 and 52866.
- [Positive-norm six-edge closure](dyadic-six-numeric.md):
  every legal parameter pair in the proved bounded branch and complete
  original-column digit checks.
- [Six-edge streamed conic reduction](suffix-six-conics.md):
  signed targets, exact anchors, closed orbits, independent quadratic-root
  factor sieving, and exhaustive candidate reconstruction inputs.
- [Six-edge exact support and extrema](suffix-six-support.md):
  compact complete Boolean bands, exact scalar counts and attainable
  extrema and stronger norm bounds, used by the six-edge classification.
- [Seven-edge nonpositive support](suffix-seven-support.md):
  prefix-lattice compression, eight exhaustive assignment classes, and
  independent comparison of all 205459104 supported forms.
- [Seven-edge positive branch and first-edge lattice](dyadic-seven-numeric.md):
  all-length primitive reduction, exact column extrema, complete bounded
  reconstruction, and terminal-merge coverage.
- [Packed suffix bands](suffix-band-compression.md): exact
  multiplicities in integral lattice coordinates and an all-length
  modulo-fifteen carry-potential theorem.
- [Fixed-suffix nondegeneracy](dyadic-suffix-nondegeneracy.md): an
  all-length carry-potential proof that every genuine suffix has a
  nonzero conic constant and a finite signed odd-divisor target list.
- [Universal primitive suffix conics](suffix-primitive-conics.md):
  all-length coprimality, exact content, and a quadratic normal form for
  the nonzero arithmetic target constant.
- [Universal index isometry](dyadic-index-isometry.md): exact
  3-adic distances, uniqueness across signed indices, and modular
  target-index lifting with explicit limitations.
- [Shifted Lucas scalar-factor obstruction](suffix-shifted-factor-obstruction.md):
  every covered root field retains the nonsplit quadratic field, forcing
  even-degree irreducible factors at all lengths, multipliers, and shifts.
- [Unshifted odd-multiplier obstruction](suffix-odd-multiplier-obstruction.md):
  a proof that the rational-root route adds no new exclusions at lengths
  two through eight, and precisely scoped length-nine algebraic leads.
- [All-length split-column index bounds](suffix-split-index-bounds.md):
  Lucas factorizations, positive norm growth, and complete exclusion of
  1,400,796 seven-edge forms without an assumed index cutoff.

## Joint insertions and offsets

- [Joint core insertions](joint-core-insertions.md): all repetitions
  excluded on the slices m=1, m=2, and n=2, with a nondegenerate evolving
  determinant and norm for every early insertion count.
- [Joint diagonal exclusion](joint-core-diagonals.md): a uniform
  polynomial divisor bound and exact lifting exclude all n=m>0.
- [All fixed joint offsets](joint-core-offsets.md): nondegenerate
  elimination for every offset, and complete exclusions at distances
  one and two from the diagonal.
- [Joint projection factors](joint-offset-resultants.md): a smaller
  all-offset divisor bound and twelve further entire-line exclusions.
- [Joint offset arithmetic](joint-offset-arithmetic.md):
  splitting restrictions, conditional coefficient valuations, two
  all-level five-adic branches, and eight further infinite-line exclusions.
- [All-depth joint five-adic centers](joint-five-adic-centers.md):
  a unique normalized root, exact common valuations and offset maxima,
  and the uniform necessary divisor bound C divides 5V_h.
- [Uniform joint prime obstructions](joint-torus-annihilators.md):
  complete algebraic candidates, generator annihilators, and all-index
  exclusions for both directions of offsets thirteen through sixteen.
- [Joint Galois character obstruction](joint-galois-characters.md):
  exact prime density 25/32 for a uniform sufficient filter, its degree-32
  field, and the impossibility of a fixed-modulus classification of this test.
- [Both torus square conditions](joint-torus-square-lifts.md):
  a degree-256 extension, coupled dihedral actions, and exact necessary-filter
  rejection density 213/256 without extending any offset search.

## Which bases admit a core or shell?

- [Equal nonextreme interiors](equal-interior-search.md): exact bulk
  periods and a bounded search of 159,792 one-run and two-run templates.
- [Base-26 core and outer equations](base26-core-analysis.md): a
  general-base core map, an exhaustive carry-word search, and a congruence
  obstruction to this architecture in bases congruent to one modulo three.
- [Normalized shell search](normalized-shell-search.md): exact core
  normalization, bounded cross-base experiments, and comparisons with
  direct symbolic certificates.
- [Fixed-carry rigidity](carry-skeleton-rigidity.md): replayable linear
  certificates showing why the saved layouts and carries force their bases.
- [Variable-carry search](variable-carry-search.md): Boolean carry
  constraints, an exact binary transfer, and carefully bounded exclusions.
- [Outer-shell language](outer-carry-language.md): a finite automaton
  covering every word length and a complete classification in bases 2--36.
- [Outer-base arithmetic](outer-base-arithmetic.md): an exact criterion
  for every base and an explicit infinite sequence of compatible shells.
- [Quotient shell family](quotient-outer-family.md): shortest shells
  in bases `b_0=26, b_(j+1)=4096*b_j+14490`, but a complete symbolic
  graph proves that among all bases `b=26 mod128`, only 26 admits the
  specified four-half-step returning core, at any core width;
  [independent review](quotient-outer-family-review.md).
- [Dyadic core-base sieve](dyadic-core-base-sieve.md): complete
  symbolic graphs exclude nine disjoint base progressions except base
  26, retaining every finite exceptional branch by exact singleton
  evaluation. The core-base upper asymptotic density is at most 17/192;
  [independent review](dyadic-core-base-sieve-review.md).
- [All-width core returns](core-return-automaton.md): a necessary and
  sufficient finite automaton for the two-map core return, including its
  odd and even center conditions; [additional checks](selected-outer-family-core-returns.md)
  at bases 92, 380, and 1532.
- [Base-26 core loops](base26-core-loops.md): two repeatable blocks,
  mixed cores, and infinite families with independent core and shell growth.
- [Complete base-26 core language](base26-complete-core-language.md):
  an exact recursive grammar, generating function, and representatives
  after removing core-step and shell-padding equivalences.
- [Core-base arithmetic](core-base-arithmetic.md): universal modular
  obstructions and all-width decisions for bases 2--150.
- [Symbolic base classification](parametric-core-base-classification.md):
  complete decisions through core width eleven without a base cutoff,
  and a proof that bounded core width permits only finitely many bases.
- [Symbolic carry elimination](parametric-core-layers.md): complete
  all-base classification through core width fifteen, two further core
  bases, and an explicit 9008-digit ordinary Lychrel seed in base 27026;
  [independent conceptual review](parametric-core-layers-review.md).
- [Quantitative core-base bounds](quantitative-core-base-bounds.md):
  an explicit necessary bound of order `n*2^n` on the accepting base
  at core width n, derived from dyadic center coefficients and a norm bound,
  with an [independent proof review](core-base-bound-review.md).
- [Quadratic-character obstructions](outer-quadratic-obstructions.md):
  universal shell-base restrictions, prime-factor certificates, and a
  density-zero consequence for this shell architecture.

## Repeating carry paths

- [Repeated carry paths](core-base-carry-pumping.md): actual-state
  loop rigidity and a quadratic invariant resolve 129 controlled attempts
  to generate infinitely many different bases.
- [Width-fifteen carry cycles](width15-carry-pumping.md): exact
  all-repetition conclusions for 245,307 of 245,322 insertion templates;
  norm and conic identities reduce two remaining loops to explicit
  recurrence target equations. This historical report leaves fifteen
  templates unresolved; the complete resolution is linked below;
  [independent review](width15-carry-pumping-review.md).
- [Base-27026 self-loop exclusion](base27026-self-loop.md) and
  [base-51326 self-loop exclusion](base51326-self-loop.md): complete
  modular periods and odd-prime matrix lifting solve both remaining
  target equations at these loops for every repetition count.
- [Remaining carry-loop equations](carry-pumping-remainder.md):
  seven saved forms reduce to two conics and finite recurrence targets;
  matrix lifting resolves all twelve remaining templates.
- [Complete controlled catalogue](complete-carry-pumping-catalogue.md):
  all 245,322 templates are classified at every repetition count.
  No fixed single-cycle insertion generates a different accepting base.
- [New-core excursions](new_core_excursions.md): all positive
  single-loop insertions on the new-base induced backbones reject;
  a two-anchor recurrence excludes the entire `n=1 mod3` strip.
- [Mixed carry words](mixed-carry-words.md): all mixtures of two
  through seven rooted simple cycles reject at the 1,116 frozen
  prefix/suffix/parity anchors, over every integer base. Longer words
  and changed backbones remain open.
- [Terminal core centers](terminal-core-centers.md): the exact
  streaming reduction, complete width-17 base/minimum-width table,
  unsuccessful mod-3 partition, new witnesses, and
  [independent review](terminal-core-centers-review.md).

## Explicit families and core languages

- [Base-4073906 shell family](base4073906-shell-family.md): an
  explicit 1,583,958-digit seed and an all-parameter ordinary Lychrel proof;
  [independent review](base4073906-shell-review.md).
- [Families in bases 50, 98, and 146](extended-base-shell-families.md):
  explicit outer words, cores, four-phase identities, and proved seeds.
- [A family in base 1286](base1286-shell-family.md): a seven-digit
  core, exact four-phase proof, and a fully specified 2416-digit seed.
- [A family in base 2906](base2906-smt-family.md): a variable-base
  digit-constraint discovery, a shortest width-15 returning core, and a
  fully specified 3740-digit ordinary Lychrel seed with an all-parameter
  proof; [independent review](base2906-independent-review.md).
- [Base-2906 carry structure](base2906-carry-structure.md): exact
  shared prefix with base 26, failed cross-splices with base 1010, and
  an all-repetition obstruction for a specified finite carry catalogue.
- [Universal core lifts](universal-core-lifts.md): two block extensions
  of every returning core, arbitrary palindromic mixtures, and explicit
  base-1286 families with independent core and shell parameters.
- [Run-extended core lifts](run-core-lifts.md): arbitrary internal
  zero/maximum run lengths in every accepting base, a countable alphabet
  of palindromic mixtures, and an [independent algebra review](run-core-lifts-review.md).
- [Shared complete core counts](shared-core-language.md): exact
  generating functions in bases 26, 1010, and 1106, complete grammars in
  five bases, and explicit counterexamples to a universal denominator.
- [Shared literal core grammar](shared-core-grammar.md): one complete
  seven-junction structure in three bases, unique representatives under
  core stepping, and explicit cores missed by fixed-source run lifts.
- [Universal core insertions](universal-core-insertions.md): two
  further constructions in every accepting core base, derived from the
  missing words and proved through all four intermediate phases.
- [Universal two-source wrappers](universal-core-wrappers.md):
  independently chosen same-base outer and inner cores, arbitrary run
  extensions, and eight exact polynomial identities proving closure.
- [Complete composition codes](shared-core-codec.md): a literal
  bijection between every four-step returning core in bases 26, 1010,
  and 1106 and finite words over two weighted symbols.
- [Base-146 constructor obstruction](core-constructor-obstructions.md):
  its complete eight-junction grammar and exact counting law, plus an
  infinite unbordered family that no finite seed set with the old
  constructors can generate completely.
- [Fixed core contexts](fixed-core-contexts.md): four finite checks
  certify an exterior context for every same-base inner core, with exact
  composition and a new asymmetric base-146 constructor.
- [Base-146 context shell families](base146-context-shell-families.md):
  the new cores combined with a verified outer shell give explicit
  ordinary Lychrel seeds for two independent parameters, starting with
  a fully specified 180-digit base-146 seed.
- [Complete base-146 codec](base146-core-codec.md): an all-width
  literal bijection with codes over `1,L,K` of weights 1,13,14, using
  two auxiliary languages; adding only the ordinary K context remains
  incomplete even with arbitrary finitely many seeds. An
  [independent review](base146-core-codec-review.md) checks the
  elimination and arbitrary-phase obstruction.
- [Complete branch-state codecs](branch-core-codecs.md): literal
  bijections in bases 50, 98, and 1286 using 24, 60, and 18 states,
  with a proof that unrestricted weighted free alphabets cannot suffice;
  [literal tables](branch-core-literal-tables.md) and
  [independent review](branch-core-codec-review.md).
- [Inverse lift and primitive cores](core-lift-normal-form.md):
  lift B preserves both success and failure, has a unique primitive root,
  and composes by multiplication of odd exponents.
- [Base-1286 tail separation](base1286-mixed-tail-separation.md):
  all mixed-block palindrome families have pairwise inequivalent exact
  polynomial tails, with an explicit width generating function.
- [Six additional shell families](discovered-shell-families.md):
  full reversal expansions and proved seeds in bases 950, 1010, 1106,
  1502, 1538, and 1634; the base-1634 seed has 433 digits.

## Core graphs and inverse images

- [Irreducible palindromic cores](irreducible-palindromic-core-bases.md):
  forced carry swapping classifies this subclass through width 21 over
  every integer base, finding exactly bases 2, 50, and 1286.
- [Two-successor palindrome recurrence](palindromic-core-recurrence.md):
  explicit inward equations leave at most two successors in every even
  base, with complete all-width decisions in 53 selected bases.
- [Inverse palindrome recurrence](palindromic-core-positive-search.md):
  at most two predecessors in every base, a source-state theorem, and
  complete compatible-residue scans through base ten million.
- [Local forest constraints](palindromic-forest-obstructions.md): no
  two-step mergers in even bases, a longer unreachable merger, and two
  reachable-state obstructions to proposed forest invariants.
- [Modular carry centering](modular-carry-centering.md): a four-step
  base-50 obstruction modulo seven, with verified modular invariants
  on six other complete reachable graphs.
- [Four-successor unrestricted recurrence](core-return-recurrence.md):
  a sharp local bound in every integer base and a complete classification
  of compatible four-step shells through base 2000, without a core-width cap.
- [Longer core returns](long-core-returns.md): a finite graph for any
  fixed return length, complete eight-step decisions, and a bounded
  twelve-step follow-up, with an [independent audit](long-core-return-audit.md).
- [Reduced twelve-step graphs](core-endpoint-graph-reduction.md):
  endpoint constraints and certified dead-end removal close the previously
  unresolved cases in bases 14, 20, 24, and 36 at every core width.
- [Core image language](core-image-language.md): an exact four-state
  preimage recognizer, multiplicity formula, and complete sixteen-step
  exclusions in bases 14, 20, 24, and 36 at every core width.
- [Exact normalized core images](core-exact-image-language.md):
  a 64-state subset recognizer and universal finite padding bound, yielding
  complete twenty-step exclusions in bases 14, 20, 24, and 36.
- [Repeated core images](repeated-core-image-languages.md): an exact
  finite recognizer at every fixed predecessor depth, a uniform five-state
  second-image padding graph, and strict second/third-image obstructions.
- [Core-period congruences](core-period-congruences.md): necessary
  conditions for every return radius and exact candidate progressions.
- [Core endpoint dynamics](core-endpoint-dynamics.md): a finite set
  of permitted last digits for every indefinitely surviving normalized core.
- [Period-independent core termination](normalized-core-termination.md):
  complete exclusions through initial width seven in base 14 and width six
  in bases 20, 24, and 36, allowing arbitrary periods and later widths.

## Plateau dynamics and memory

- [Short absorption phases](short-absorption-core-dynamics.md):
  logarithmically many seeds cover all cycles meeting a width-four
  absorption phase; a universal reset explains the base-26 cycle.
- [Last-digit-one plateaus](one-digit-plateaus.md): exact compressed
  dynamics and carry forcing, with arbitrary-width counterexamples to
  deciding continuation from a fixed number of exterior digits.
- [Reachable plateau carries](reachable-plateau-carries.md): an exact
  opposite-sum quotient, constant-boundary escape equations, and long
  endpoint-history counterexamples on the actual base-1634 `021` orbit.
- [Raw predecessor carry depth](raw-plateau-carry-depth.md):
  one genuine predecessor still permits arbitrarily deep carries;
  six consecutive predecessors bound the stable base-1634 boundary
  decision depth by 13, independently of word length.
- [Acceptance-aware carry depth](raw-plateau-acceptance.md):
  language-preserving pruning improves the base-1634 bound to 10 with
  six raw predecessors and to 8 with eleven, under the same endpoints.
- [Exact plateau completions](raw-plateau-completion.md): two
  eleven-predecessor witnesses disprove a depth-two bound for that image
  class and a successor rule based only on the four outer folded pairs.
- [Plateau history and seed selection](raw-plateau-history.md):
  maximal exact history plus a residue selects the seed branch in every
  even base; a twelve-predecessor counterexample and complete frontier
  audit sharpen the limits of fixed-depth history in base 1634.
- [Uniform plateau buffers](uniform-plateau-buffers.md): an exact
  constant-center insertion law constructs infinitely many depth-three
  P11 counterexamples with both width-dependent seed residues;
  [independent review](uniform-plateau-buffers-review.md).
- [Uniform-buffer arithmetic](uniform-buffer-arithmetic.md): complete
  insertion congruences, nonunit-center character obstructions, and
  necessary return-period divisors, including 628705 for unit centers
  in base 1634; a separate 128-map finite nonseed control is retained.

## Growth and period bounds

- [One-run boundary dynamics](one-run-boundary-dynamics.md): exact
  canonical boundaries, a base-four control, and monotonicity obstructions,
  with an [independent audit](one-run-boundary-audit.md).
- [Fixed-period one-run decisions](one-run-period-automaton.md): a
  carry graph covering every finite boundary width, minimum-period bounds,
  and the original period-twelve searches.
- [One-run growth obstruction](one-run-reverse-automaton.md): a
  boundary-independent congruence and complete exclusion of base-six
  period twelve, including both previously unresolved patterns.
- [Endpoint growth bounds](exterior-growth-bounds.md): thirty-state
  integer potentials exclude base-six one-run period sixteen, giving
  minimum period twenty; the surviving period-twenty patterns are saved.
- [Universal endpoint growth](universal-exterior-growth.md): explicit
  potentials give the sharp endpoint-cycle interval in every base and
  finite-path digit-growth bounds, independently of the interior structure.
- [Maximal-growth endpoint language](exterior-equality-language.md):
  an exact atom grammar for the equality case, including every remaining
  period-twenty endpoint pattern and its bulk-phase alignment.
- [Period-twenty block induction](exterior-block-period-twenty.md):
  a uniform insertion theorem for arbitrarily wide exterior blocks excludes
  base-six one-run period twenty, originally giving a lower bound of 24,
  with an [independent mathematical review](exterior-block-period-twenty-review.md).
- [Period-twenty-four frontier](exterior-block-period-twenty-four.md):
  exactly four unit-cost endpoint edges per candidate walk, and exclusion
  when both boundaries in every phase have at most 32 digits. The later
  [two frontier calculations](one-run-frontiers.md) cover all widths
  through period 44 in base six and period 42 in decimal.
- [Arbitrary-degree coefficient orbits](multi-front-coefficient-orbits.md):
  exact reversal formulas for multiple growing runs, full-tail comparisons,
  and a constant-drift obstruction with an [independent review](polynomial-drift-review.md).
- [Periodic-word coefficient orbits](periodic-polynomial-orbits.md):
  exact base-digit reversal for arbitrary fixed repeated words, rational
  carry normalization, and a 7,804-template search with four known-tail entries.
- [Periodic interior carries](periodic-bulk-dynamics.md): an all-base
  theorem forcing two-digit periodic outer interiors to become constant
  in any positive-growth return, plus a three-digit search of 9,852 templates
  and an [independent review](periodic-bulk-review.md).
- [Local periodic obstructions](periodic-local-obstructions.md):
  sixteen nonconstant width-three components are excluded at arbitrary
  boundary width; strict overflow alternation has finite duration in bases 3 and 4.
- [Periodic boundary synthesis](periodic-boundary-synthesis.md): exact
  exterior and center interfaces; bounded exterior widths exclude every
  temporal period of nonconstant three-digit bulk returns in bases 2--7.

## Binary overflow schedules

- [Binary minimum-growth boundaries](binary-minimum-growth-boundaries.md):
  an all-width six-state induction forces constant outer interiors at
  return growth rate one half, for every proposed interior word period.
- [Fixed temporal binary boundaries](binary-fixed-temporal-boundaries.md):
  complete radial carry graphs exclude period/growth pairs `(8,6)` and
  `(10,6)` at arbitrary exterior width, interior word period, and center.
- [Binary two-copy exclusions](binary-two-copy-boundaries.md):
  complete temporal graphs exclude growth 12 at periods 16, 18, 20,
  and 22, with independent reconstruction of 713,124 states.
- [Binary periodic overflow](binary-periodic-overflow-schedules.md):
  every eventually periodic overflow sequence of least period at most
  18 on an infinite trajectory must alternate, without fixing any
  temporal digit period or assuming the digits are periodic.
- [One extra binary overflow](binary-single-extra-overflow.md):
  `11(01)^k` is impossible as an eventually repeating overflow schedule
  for every k>=0, by a fixed finite seed and an arbitrary-width inverse
  carry lemma; see the [independent review](binary-single-extra-overflow-review.md).
- [Multiple extra binary overflows](binary-multiple-extra-overflows.md):
  infinitely many isolated pulses require gaps tending to infinity,
  while an infinite tail of double-pulse clusters is impossible even
  with unbounded gaps; [independent review](binary-multiple-overflow-review.md).
- [Alternating mixed pulse clusters](binary-mixed-pulse-languages.md):
  singleton and double clusters cannot alternate forever, even with
  arbitrary positive gaps; remaining nonalternating periodic schedules
  need at least four optional overflows in a repeating pair word;
  [independent review](binary-mixed-pulse-review.md).

## Experimental record

- [Experiment log](experiments.md): commands, bounded search results,
  negative results, and the next research questions.
