# A sharp three-map delay at arbitrarily large widths in base 767

## 1. Result

Use the retained-width auxiliary map Q from [the base-767 growth
proof](base767-growth.md). Its stationary radial word S has 66 pairs.
The existing theorem bounds first S entry by three maps whenever the
initial width is at least 132. That bound is sharp at every initial
width at least 133.

Define a fixed radial pair vector U of length 66 by

    381,771,373,786,343,846,223,1085,896,123,136,111,161,
    61,260,1012,1041,982,1100,865,185,12,358,817,281,969,
    1127,811,292,948,20,341,851,213,1105,856,202,1127,812,
    290,952,12,357,819,277,977,1111,843,228,1075,916,83,
    215,1102,1053,862,1053,862,96,859,104,842,139,771,91,100.

Realize its pairs by low digits a_i=min(U_i,766) and high digits
b_i=U_i-a_i. With digits listed from low to high, put

    C_m = a_0 ... a_65 (142)^m b_65 ... b_0,  m>=1.    (1)

The notation (142)^m means m repetitions of the single base-767 digit
142. The initial retained width is 132+m. For every m>=1, all three
Q maps are defined, and

    C_m, Q(C_m), Q^2(C_m) do not begin with radial S;
    Q^3(C_m) begins with radial S.                     (2)

No source of width 132 first enters S at time three. The previous
all-time threshold excludes S at every time from widths below 132.
Consequently the minimum initial width realizing this exact delay
is 133. This is an unbounded-width finite-entry theorem, not an
infinite-survival construction.

## 2. Discovery and the rejected shorter-delay explanation

The earlier necessary prefix basin in base 767 has rank three. Its
nonempty width-131 boundary does not realize S entry, so it was natural
to ask whether the third layer was also merely an artifact of
unfinished center conditions. Exact complete finite preimages at
initial widths 132 and 133 answer this differently:

| Initial width | First entry at t=0 | t=1 | t=2 | t=3 |
| ---: | ---: | ---: | ---: | ---: |
| 132 | 1 | 46116860184273879039 | 23058430092136939520 | 0 |
| 133 | 767 | 17708874310761169550976 | 15887258333482351329280 | 14720501770820222189568 |

The width-133 row is the discovery computation; its full cardinalities
are not premises of the new theorem. The least discovered third-entry
word gives U and middle digit 142 in (1). The width-132 row is separately
saved and independently rebuilt because it supplies the minimal-width
claim. An exploratory continuation to width 134 was interrupted before
completion; it supplies no conclusion at that width.

Literal tests then showed that replacing the middle digit by longer
constant runs preserved the delay. This suggested the finite-state
proof below; the tested lengths alone do not prove (2).

## 3. A three-layer outside-in carry relation

For one Q map, a carry state is q=(c,d,e,f,p). On source pair sum x,
inward carry bits C,D,E,F satisfy

    u=x+c-767*C,       v=x+D-767*d,
    low=u+v+e-767*E,   high=u+v+F-767*f,
    output=low+p,     next=(C,D,E,F,high),             (3)

with all four digits in 0..766. Both possible Q roots
(0,0,1,0,0) and (0,0,1,1,1) are included. Compose three such rows:
the first output pair feeds the next row, and its output feeds the
third. The original pair and all three emitted pairs are recorded.

Consume U from the eight choices of three roots. At phase i require
the third output to equal S_i. Keep two flags recording whether the
first and second output words have already differed from S. After all
66 pairs there are exactly eight remaining carry stacks, and both
flags are true on every stack. U itself differs from S. Thus any
valid central closure of these stacks establishes exactly the four
prefix statements in (2).

The certificate saves all 67 prefix layers, including roots and final
stacks. The checker reconstructs every legal transition with all four
inward bits, rather than trusting the saved states or flags.

## 4. The repeated center gives a finite fixed point

The center (142)^m contributes floor(m/2) further source pairs of sum
284, and an odd central digit 142 when m is odd. Let B_0 be the eight
stacks after U. Let B_(j+1) be every successor stack obtained by feeding
284 through all three rows of a stack in B_j; the output pairs are
unrestricted because they lie inside the first 66 target pairs.

The complete subset sequence is

| j | Number of stacks | Even center closes | Odd digit 142 closes |
| ---: | ---: | --- | --- |
| 0 | 8 | no | yes |
| 1 | 64 | yes | yes |
| 2 | 64 | yes | yes |
| 3 | 64 | yes | yes |
| 4 | 64 | yes | yes |
| 5 | 64 | yes | yes |

Crucially B_5=B_4 as exact sets, not just equal cardinalities. The
transition rule is independent of j, so B_j=B_4 for every j>=4.
The listed exact center closures therefore prove acceptance for
every odd m=2j+1>=1 and every even m=2j>=2. The rejected even case
j=0 is m=0, consistently outside the family.

For one row an even source closes precisely when c=d and e=f; its
new middle digit is p. An odd middle digit z closes precisely when

    a=2z+c-767*d,   low=2a+e-767*f,
    0<=a,low<767,

and produces a new final pair low+p. Those newly created middle
pairs must still pass through the remaining Q rows. The producer
advances each whole growing middle suffix through the rows. The
independent checker instead deletes the first row recursively: an
even center passes its digit to the remaining stack; an odd center
passes its new pair through that stack and then closes the updated
stack with an empty center. These are exact domain checks for all
three finite Q maps.

Every accepted path reconstructs a compatible finite radial source.
The additions depend only on radial sums and the central digit, so
the fixed digit splitting in (1) has the same domain and outputs.
This proves the all-m family without asserting realizability of
unclosed prefix paths.

## 5. Exact exclusion at width 132

For each t=0,1,2,3, form the full radial language of width 132+t
beginning with S, allowing every possible remaining pair sum and
odd middle digit. Pull it back through t exact finite Q maps to
width 132; call this language E_t. Define

    F_t = E_t minus union_(0<=j<t) E_j.                (4)

The saved canonical language roots give the width-132 row in Section
2, including F_3=empty. All targets, every intermediate preimage,
and the subtractions in (4) are independently reconstructed. Since
the earlier basin theorem bounds any first entry from width 132 by
time three, its actual maximum first-entry delay is two. Together
with (1) at m=1 and the frozen exclusion below width 132, this proves
the minimum-width statement.

## 6. A failed local monotonicity route

A separate attempt sought a simple symbol-by-symbol temporal rank to
exclude departure and recovery uniformly. Even the root symbol graph
can have a nontrivial cycle through a stationary symbol. In base nine,
the stationary first symbol is six and the necessary root relation
contains

    6 -> 5 -> 4 -> 2 -> 6.

Thus a strict rank on that single-symbol relation cannot prove a
general no-return theorem. These edges are only necessary prefix
transitions; the cycle does not establish an actual finite-center
cycle. The failure motivates keeping complete spatial correlations,
as in the separate repeated-preimage investigation.

## 7. Reproduction and scope

```sh
python3 scripts/certify_base767_sharp_delay.py
python3 scripts/validate_base767_sharp_delay.py
python3 -m unittest tests.test_base767_sharp_delay -v
```

The independent checker rebuilds every prefix/unary layer, both
center parities, the exact subset fixed point, and all minimal-width
languages. Direct digit-list controls replay m=1,2,3,4,5,6,7,8,16,31.
Tests reject a false fixed point, an incorrectly accepted empty
center, missing earlier-entry flags and an incomplete width proof.

All 1,315 non-overview bindings of the structure checkpoint remain
unchanged. No ordinary Lychrel claim, infinite Q survival claim or
novelty claim is made. The family realizes a sharp finite transient;
it does not overcome the stationary growth obstruction.
