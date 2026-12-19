# Valuation-three root survivors and a fourth-row terminal obstruction

## 1. The extinction target needs a fourth row

At valuation three, the reduced length-one double-predecessor tail need
not disappear before the first root return. The complete finite witness
already certified in base 3507 supplies both a double and a triple
predecessor of P1 through the entire stationary root word. The present
note extracts their exact terminal states and explains the different,
coupled obstruction that kills the fourth predecessor in that base.

A new affine four-row path also survives the same fixed local window
for an unbounded parameter family. This rules out extinction by relative
boundary 11 from the complete noncritical reset superset as a uniform
valuation-three strategy. It does not refute uniform fourth-predecessor
extinction over complete root words: the new path's incoming stack has
not been proved root-reachable.

All statements concern the retained-width auxiliary map Q and its
necessary radial prefix languages. They do not prove an ordinary
reverse-and-add Lychrel construction. The meanings of Q, S, P1, and
the inverse-prefix relation Pre are those of the frozen
[entry theorem](odd-higher-valuation-entries.md). Raw rows are
(a,d,e,f,p), and their normalized form is (a,d,e,rho), with
rho=p+e-f. Rows below run from the row nearest P1 to the outermost row.

## 2. Exact double and triple survivors through the root

Take b=3507, m=1753, stationary period L=696, and the unique critical
A site i=681. Relative phase j means absolute boundary i+j. The next
root is j=15. The frozen literal witness contains the full chain

    W4 -> W3 -> W2 -> P1 -> S.

Its first three raw paths, read in reverse order, therefore supply a
complete Pre^3(P1) path. Omitting the outermost path supplies Pre^2(P1).
These are actual finite-center realizable paths, not just paths from a
local incoming superset. Their full-root reachability and finite-center
closure are imported from the frozen independent validation; only the
54 affected raw columns at absolute phases 678 through 695 are checked
again here.

At relative boundary two the three normalized rows are

    (0,0,1,3505), (0,0,1,876), (0,1,0,1317).

At the first subsequent root return they are

    (1,0,0,1), (0,0,1,871), (0,0,0,826).

These agree with the exact P1 seeds from the
[local-window theorem](odd-valuation-three-local-windows.md), Section 7.
In particular the middle value at boundary two is (m-1)/2, while the
third value is 3(m+3)/4.

For the reduced second row, use the
[memory annotation](odd-valuation-three-memory-window.md)

    2rho_j = 2r_j + s_j + h_j*m,    (s_2,h_2)=(1,-3).

The exact annotation of the saved path is as follows. The final column
records the second row's first carries (a,d).

| Relative boundary j | Reference r | Second-row rho | s | h | First carries |
| ---: | ---: | ---: | ---: | ---: | :---: |
| 2 | 3505 | 876 | 1 | -3 | 00 |
| 3 | 4 | 879 | -3 | 1 | 01 |
| 4 | 3496 | 869 | 5 | -3 | 11 |
| 5 | 22 | 895 | -7 | 1 | 10 |
| 6 | 3460 | 835 | 9 | -3 | 00 |
| 7 | 94 | 965 | -11 | 1 | 01 |
| 8 | 3316 | 693 | 13 | -3 | 11 |
| 9 | 382 | 1251 | -15 | 1 | 10 |
| 10 | 2740 | 1872 | 17 | -1 | 01 |
| 11 | 1534 | 648 | -19 | -1 | 10 |
| 12 | 437 | 1323 | 19 | 1 | 00 |
| 13 | 2631 | 3499 | -17 | 1 | 01 |
| 14 | 1752 | 2636 | 15 | 1 | 10 |
| 15 | 1 | 871 | -13 | 1 | 00 |

The verifier reconstructs each update from the literal first-row output:

    s'=-s+2epsilon+4z,
    h'=2K+2beta-h+4z,
    z=E-f, beta in {0,1}.

Every z in this segment is zero, and every second-row rho is strictly
between zero and 2m. In particular the terminal identity is

    2*871 = 2*1 - 13 + 1753.

Thus neither unusual endpoint exchanges nor a merely hypothetical
memory history explain this survivor. Its carries and memory occur on
an actual complete path.

There is also a parity reason not to import an even-root barrier.
In the proved reference family N=7^a*17^d*59^c, critical A occurs at an
odd absolute phase and L is even. Its next root return is consequently
at an odd relative phase. This arithmetic fact is proved in the frozen
[family theorem](odd-higher-valuation-arithmetic-pulse-obstructions.md),
Section 2; base 3507 realizes relative phase 15.

## 3. Why the fourth row dies in base 3507

The independently validated complete Pre^4(P1) frontier at absolute
boundary 691, relative boundary 10, contains 128 raw stacks. It has
exactly eight normalized stacks, grouped into the following two branches.
In each branch a and e vary independently over {0,1} in the fourth row.

| Branch | Row one | Row two | Row three | Row four |
| :--- | :--- | :--- | :--- | :--- |
| A | (0,0,0,2740) | (0,0,1,119) | (0,1,1,580) | (a,0,e,186) |
| B | (0,0,1,2740) | (0,1,1,1872) | (0,1,1,1456) | (a,0,e,624) |

At column 691 the required P1 output is 4274. Recomputing this one
column through the first three rows gives all possible emitted triples:

    A: (767,2077,4255), (767,2077,6008),
       (2520,1200,3817), (2520,1200,5570),
       (2520,2953,4693), (2520,2953,6446).

    B: (2520,3831,4694), (2520,3831,6447).

The third entry is the output offered to the fourth row. The following
elementary capacity bound proves impossibility without inspecting a
successor frontier.

**Output-capacity lemma.** For any legal raw row its required output is
y=p+low, with 0<=low<=b-1=2m. Since p=rho-e+f and e,f are bits,

    rho-1 <= p <= rho+1,    y <= rho+2m+1.

More precisely, if the source pending digits lie in a known set P,
then y<=max(P)+2m. This follows directly from digit legality in the
raw column equations; it makes no assumption about future carries.

In branch A the actual pending set is {185,186,187}. The largest
possible fourth-row output is 187+3506=3693, while the smallest offered
output is 3817. The strict gap is 124. In branch B the pending set is
{623,624,625}; the capacity is 625+3506=4131 and the smallest offered
output is 4694, leaving gap 563. Thus all 128 stacks die at relative
boundary 11.

The preceding complete frontiers are not reconstructed here. Their
completeness is a frozen dependency; the terminal layer is decoded and
its outgoing raw columns are independently recomputed. The surviving
triple witness has third-row bit e=0 at relative boundary 10, whereas
both branches of the complete fourth-row frontier have third-row e=1.
This shows why retaining coupled carry information matters: extinction
of the fourth product cannot be inferred from extinction of the reduced
second row, which actually survives.

## 4. An unbounded four-row survivor in the same local window

Set

    m=256u+217,    b=512u+435,    u>=22.

Then v2(b+5)=3. At relative boundaries -3,-2,-1,0,1 use normalized
reference values

    (m-9)/8, (7m+5)/4, (m-1)/2, m, 0,

with respective first-carry classes A,B,C,A,A. For 2<=j<=11 put

    r_j=2m+2-3*2^(j-2)     for even j,
    r_j=3*2^(j-2)-2        for odd j.

The reference first carries are (0,1) at even j and (1,0) at odd j.
All fourteen stationary columns are legal on u>=22. The stationary
output at phase j is r_j+r_(j+1), and the P1 output is

    y_j=r_j+r_(j+1)-m*(1_{j=0}+1_{j+1=0}).

Here is a full raw four-row path for this output. Each cell lists the
bits (a,d,e,f), followed by p. Row one is nearest P1.

| Boundary | Row one | Row two | Row three | Row four |
| ---: | :--- | :--- | :--- | :--- |
| -3 | 0011, 32u+26 | 0011, 32u+26 | 0011, 32u+26 | 0000, 32u+26 |
| -2 | 0111, 448u+381 | 0110, 448u+380 | 0110, 448u+380 | 0100, 448u+381 |
| -1 | 1011, 128u+108 | 1100, 384u+325 | 1001, 256u+217 | 1000, 192u+162 |
| 0 | 1011, 0 | 1001, 128u+110 | 0011, 320u+273 | 0000, 224u+191 |
| 1 | 1011, 0 | 0011, 384u+325 | 0011, 128u+106 | 0100, 96u+79 |
| 2 | 0011, 512u+433 | 0011, 128u+108 | 0110, 192u+164 | 1000, 256u+220 |
| 3 | 0010, 3 | 0110, 128u+110 | 1100, 128u+107 | 0100, 320u+268 |
| 4 | 0001, 512u+425 | 1100, 128u+101 | 1100, 448u+378 | 1100, 416u+355 |
| 5 | 0010, 21 | 1001, 128u+128 | 1100, 128u+120 | 1000, 160u+139 |
| 6 | 0001, 512u+389 | 0011, 128u+67 | 1100, 192u+130 | 0100, 448u+360 |
| 7 | 0010, 93 | 0110, 128u+196 | 1001, 128u+186 | 1100, 128u+167 |
| 8 | 0001, 512u+245 | 1100, 128u-75 | 0110, 448u+211 | 1000, 352u+155 |
| 9 | 0010, 381 | 1001, 128u+484 | 1001, 128u+465 | 0100, 224u+512 |
| 10 | 0001, 512u-331 | 0011, 128u-649 | 0110, 192u-573 | 1000, 128u-582 |
| 11 | 0010, 1533 | 0110, 128u+1632 | 1100, 128u+1605 | 0000, 448u+1819 |

The initial stack belongs to the complete noncritical reset superset
of the local-window theorem. The first three rows have normalized
state (0,0,1,(m-9)/8) and the fourth has
(0,0,0,(m-9)/8). The reset permits these incoming high bits.

For each edge, the independent verifier solves

    u_digit+v_digit=y-p-e+bE,
    u_digit-v_digit=a-D+b*(d-A),
    x=u_digit-a+bA,
    p'=u_digit+v_digit+F-bf,

and checks the digit bounds and 0<=x<=2b-2 over the entire integer
half-line u>=22. The emitted input x is the next row's output. Every
one of the 56 row-columns has the specified target and the full domain
[22,infinity); this is an affine proof, not a finite sample. The report
saves the input, output, source, target, and complete parameter interval
for every edge.

The lower threshold is forced by the final fourth-row pending digit:
448u+1819<=b-1=512u+434 requires 64u>=1385, hence u>=22 for integer
u. The verification shows that this same threshold suffices for every
other digit inequality and column equation in the displayed path.

This construction also intersects actual stationary-positive one-critical
reference words. The frozen arithmetic theorem supplies

    N=7021^k,    k=1 modulo 256,    k>=257.

Indeed 7021=877 modulo 1024 and has order 256 modulo 1024, so these
powers satisfy N=877 modulo 1024. Hence m=(N-9)/4=217 modulo 256,
as required, and their size ensures u>=22. Also k=1 modulo eight,
so the valuation-three one-critical theorem applies. The new verifier
checks the order by 7021^256=1 and 7021^128!=1 modulo 1024;
the unit-group order divides 512, so these checks give exact order 256.

The reference family is actual, but the incoming four-row stack is only
a member of the reset superset. Its reachability from actual Q roots,
its extension to a complete root word, and its finite-center closure
are not asserted. The result refutes a fixed-window extinction claim
from that superset, not the complete-root fourth-predecessor conjecture.

## 5. Discovery record, verification, and remaining target

The affine discovery scan explored the residue m=217 modulo 256 from
u>=6. It reported nonempty final parameter domains [7,11] and
[22,infinity). That complete domain union is discovery evidence only:
this package certifies the explicit unbounded path above and does not
reconstruct the entire discovery frontier or assert the union exact.
No conclusion depends on the finite interval [7,11].

The useful next target is a coupled-row obstruction over the complete
remaining root word, or a proof that root-reachable incoming stacks
exclude the surviving local branches. A proof that every reduced
second row dies before the root is already false. A proof that every
four-row reset stack dies by relative boundary 11 is also false.

Run the new local verifier with

```sh
python3 -B scripts/verify_odd_valuation_three_terminal_row_obstruction.py
```

It writes [the exact report](../results/odd_valuation_three_terminal_row_obstruction.json).
The frozen entry certificate has SHA256
`795496f50b071761395c47a1781b02f4f6e9b248f8e88df31a951e97d12dbb7b`.
Its independently checked root witness and complete terminal frontier
are explicit dependencies, not claims of a newly repeated full proof.
No historical producer, whole-product replay, or old test suite runs.

The preserved baseline is
`results/higher_valuation_checkpoint_verification.json`, SHA256
`75d9c9640863a8f67698bb08850a07855022e2c99a33ef1bc613dc810dc3a6e7`.
The verifier checks all 2269 direct bindings across 2255 distinct
non-overview paths before and after the new calculation. The report
binds the new note, its verifier, and all cited mathematical dependencies
by SHA256. This is exact local computer-assisted verification, not a
proof-assistant formalization.
