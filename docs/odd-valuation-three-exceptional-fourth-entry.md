# No fourth entry at the exceptional base's short boundary

## 1. Result and precise scope

Fix base b=224691, m=112345, N=449389, and the primitive stationary
word S of L=74154 pairs. Its unique critical site is A at index 74133.
No actual retained-width auxiliary trajectory starting at

    width 2L-1=148307

first acquires S at time four. In fact, the complete local three-row
P1 inverse product has no terminal edge satisfying the necessary
center conditions for such an entry.

The obstruction is a strict digit contradiction. Closing the middle
row's empty center forces its output center digit to be

    z=168506.

Every corresponding inner row has terminal first carries (1,0), so its
next first-addition middle digit would have to be

    u=2z+1=337013 > b-1=224690.

The excess is 112323. This already excludes the actual chain; imposing
outer reflection or the remaining inner center equations cannot repair
an illegal first-addition digit.

The exceptional base has a nonempty complete fourth predecessor of P1,
as established by the [frozen witness](odd-valuation-three-exceptional-depth.md).
That necessary-prefix fact does not contradict this new center
obstruction. We do not assume global four-row extinction in this base.
The present note evaluates the actual horizon-four language only. The
possible horizon-five entry from width 2L-1 is a separate calculation.
No ordinary Lychrel construction is asserted.

## 2. Why the horizon-four gate applies without a D4 theorem

Suppose there were a first-entry chain

    X0 -> X1 -> X2 -> X3 -> X4,
    width(Xj)=2L-1+j, prefix(X4)=S.

The frozen complete interval theorem places prefix(X3) in S,P1,P2,P3.
It cannot be S at first entry. The three incoming necessary rows, with
X0 centrally reflected, exclude P2 and P3 by the frozen
Pre^2(P2)=empty and Pre^3(P3)=empty statements. Hence prefix(X3)=P1.

The local center equations in the
[fourth-entry filter](odd-valuation-three-fourth-entry-center-filter.md)
now apply to this proposed chain directly. The global D4 premise in
that note was used to prove that horizon four is the only possible
entry time. It is not needed to analyze a chain already assumed to
have horizon four. This distinction is essential here, because the
exceptional base fails that global prefix premise.

Order the three inverse rows from P1 outward. Row one maps prefix(X2)
to P1, row two maps prefix(X1) to prefix(X2), and row three maps the
reflected radial word of X0 to prefix(X1). At their final boundary:

* Row two must have the empty-center form (g,g,h,h,z). The actual
  image X2 has the single middle digit z.
* Row one must have the form (a,1-a,e,f,1-e+f). Its actual middle
  first-addition digit is u=2z+a-b(1-a).
* The final outer edge must have even input and reflected target bits.

These are necessary local conditions regardless of whether all reset
states are reachable from the exterior roots. Empty continuation from
the containing reset set is therefore sufficient for exclusion.

## 3. The complete containing product

The frozen first-critical reset lemma applies to any number of coupled
inverse rows. At relative boundary -3, here absolute boundary 74130,
it places every complete three-row predecessor in the 16-element set

    each row=(0,0,e,f,14042-e+f),
    e=1 in rows one and two; outer e and every f are free.

No selected incoming path is substituted for this set. Starting from it,
the new producer follows all 24 columns through the actual returned
root at relative boundary 21. The local reference is reconstructed
from multiplication by -2 modulo 449389. Its raw pending coordinates
and every reference state are saved. If r=k+d-c is the normalized
reference value, the required P1 output is

    y_j=r_j+r_(j+1)-m*(1_(j=-1)+1_(j=0)).

For source row (a,d,e,f,p) and target carry bits (A,D,E,F), every
legal raw edge is retained using

    2x=y-p-a-D-e+b(A+d+E),
    u=x+a-bA, v=x+D-bd,
    low=u+v+e-bE, p'=u+v+F-bf.

The input of each inner row is the required output of the next row.
All digits must be in [0,b-1], and x must be in [0,2b-2]. All
sixteen target-bit choices are retained whenever legal.

The complete raw stack counts, from relative boundary -3 through 21,
are

    16,64,144,40,72,48,48,48,96,192,48,48,96,
    192,48,48,96,192,48,96,144,144,160,240,320.

There are 25 saved complete layers and 2688 raw stack records. The
last column has 928 complete coupled edges. Its source states, target
states, and all three emitted inputs are saved separately, so no
last-edge condition is inferred from terminal states alone.

## 4. The gates and the sharper terminal obstruction

Let O mean outer reflection and even input, M mean the middle row's
empty-center closure, and I mean the exact inner two-map center filter.
For the last outer source (a,d,e,f,p) and target (A,D,E,F,p'), O is

    outer input even, (A,D,E,F)=(d,a,f,e).

For the middle target (g,G,h,H,z), M is g=G and h=H. For the inner
target (a,d,e,f,p), I requires

    d=1-a, p=1-e+f,
    u=2z+a-b(1-a) odd, 1<=u<=2m-1,
    f=0 when u<m, f=1 when u>=m,
    u=m implies e=1.

The complete joint counts on the 928 last edges are:

| O | M | I | Edges |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 468 |
| 1 | 0 | 0 | 60 |
| 0 | 0 | 1 | 112 |
| 0 | 1 | 0 | 260 |
| 1 | 1 | 0 | 28 |

Every other combination has count zero. Outer reflection alone retains
88 edges, middle closure alone 288, and the inner filter alone 112.
Even the joint outer/middle gate retains 28 edges. Therefore inspecting
any one gate independently would fail to prove emptiness. Their
compatibility is the substantive issue.

A simpler explanation emerges from the complete terminal layer. Its
96 stacks satisfying M have exactly the following possibilities for
their first two rows:

    inner=(1,0,1,f,f), f in {0,1},
    middle=(0,0,h,h,168506), h in {0,1}.

The four combinations occur. In particular a=1 and z=168506 are
forced, giving the digit contradiction in Section 1. In terms of m,

    z=(3m-23)/2,
    u=3m-22,
    u-(b-1)=m-22=112323>0.

These formulas describe the terminal layer at this fixed base. They
are not asserted for an unbounded family of other bases. No proof of
prefix reachability is required because the complete containing set
already fails the center condition.

## 5. One actual pullback and the remaining horizon

Let E_4(M) denote sources of retained width M=2L-1 whose first S
entry is exactly four maps later. The result is E_4(M)=empty. Its
actual one-step preimage is consequently empty as well:

    E_5(2L-2) subset Q_b^(-1)(E_4(2L-1))=empty.

Here a proposed first entry at time five from width 148306 would give
an actual first image of width 148307 and first entry four maps later,
contradicting the theorem. There is no target language left to enumerate
for this pullback, and no actual digit witness to construct.

This implication by itself does not exclude first entry at time five
from width 148307, or the corresponding time six from width 148306.
The frozen five-row theorem leaves horizons four and five at the
short boundary; the present result removes only four. Any combination
with a separate horizon-five exclusion must cite that additional
proof rather than silently treating the D4 graph theorem as applicable.

## 6. Verification, rejected transfers, and preservation

The independent checker reconstructs the reference through the stationary
pending recurrence, rather than the producer's modular decoder. It
reconstructs every complete product layer with the frozen sum/difference
column equations, compares all 928 final edges, and recomputes center
closure using direct retained-digit addition with the prescribed carries.
It independently checks the four terminal first-two-row forms and the
strict digit excess. It never imports the new producer.

The failed shortcuts are retained explicitly: a nonempty unrestricted
fourth predecessor does not establish an actual short entry; global D4
extinction is false here; the local fourth-entry gate remains legitimate
for a fixed fourth horizon; nonempty individual gates need not have
a common path; and the terminal contradiction has only the fixed-base
scope proved by the complete product.

```sh
python3 -B scripts/certify_odd_valuation_three_exceptional_fourth_entry.py
python3 -B scripts/validate_odd_valuation_three_exceptional_fourth_entry.py
```

Artifacts: [producer](../scripts/certify_odd_valuation_three_exceptional_fourth_entry.py),
[certificate](../results/odd_valuation_three_exceptional_fourth_entry_certificate.json.gz),
[independent checker](../scripts/validate_odd_valuation_three_exceptional_fourth_entry.py),
and [validation report](../results/odd_valuation_three_exceptional_fourth_entry_validation.json).

The frozen baseline is
`results/valuation_three_five_row_checkpoint_verification.json`, SHA256
`cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439`.
All 2346 direct bindings across 2331 distinct non-overview paths are
preserved. No inherited file, overview, producer, or historical test
suite is edited or replayed.
