# Exact boundary synthesis for paired periodic interiors

## 1. Result and scope

The preceding [bulk graph](periodic-bulk-dynamics.md) has nonconstant
three-digit cycles with positive growth. Matching their overflow bits
to the true endpoints still leaves many candidates. The present work
adds exact finite exterior blocks and matches their carries to the
periodic interiors.

The resulting complete finite interface graphs are acyclic at these
common exterior-boundary widths:

| Base | All widths checked | Largest retained exterior graph: states / edges |
| ---: | ---: | ---: |
| 2 | 1 through 8 | 15,300 / 30,600 |
| 3 | 1 through 7 | 91,950 / 183,900 |
| 4 | 1 through 3 | 22,962 / 45,216 |
| 5 | 1 through 4 | 33,672 / 67,104 |
| 6 | 1 through 2 | 38,880 / 73,806 |
| 7 | 1 through 2 | 21,048 / 41,076 |

Consequently no positive-growth return in the following class exists
within these boundary limits:

- Both outermost paired growing interiors have digit periods dividing
  three, and at least one is nonconstant.
- In every recurring phase, both fixed exterior boundaries fit within
  the stated common width.
- The interiors grow long enough to contain arbitrarily many periods.

There is **no temporal-period bound** and **no bound on the intervening
word** in this exclusion. Additional inner growing regions are allowed:
their effect on the outer periodic carries is already included. The
result does not exclude arbitrarily wide exterior boundaries, all
periodic words, or arbitrary Lychrel trajectories.

This advances beyond the earlier one-digit-boundary template probe.
Every boundary digit is enumerated through the declared width limits,
all positive-growth closed walks are covered, and no middle-word search
is needed to prove the negative result. No new positive family was found.

## 2. Exact outer block and periodic interface equations

Use radial coordinates from the two outside ends. Let the low and high
periodic words be \(l_i,h_i\), indexed modulo \(r\). Their raw sums are
\(s_i=l_i+h_i\). A bulk edge records periodic carry solutions

\[
u_i=s_i+c_i-bc_{i+1},\qquad
v_i=s_i+d_{i+1}-bd_i,
\]

with \(c_{i+r}=c_i\), \(d_{i+r}=d_i\). Its outside carry labels are
\((c_0,d_0)\), and its overflow bit is \(\delta\). Its successor words
are

\[
l'_i=u_i,\qquad h'_i=v_{i-\delta}.                 \tag{1}
\]

Fix a common exterior width \(m\). The low block has value
\(X\in[0,b^m)\), and the canonical high block has value
\(Y\in[b^{m-1},b^m)\). For a carry \(q\) entering the high block, put

\[
B=X+R_m(Y),\qquad S=Y+R_m(X)+q,
\qquad\delta=[S\ge b^m].                           \tag{2}
\]

The exact output blocks are

\[
X'=B\bmod b^m,\qquad
Y'=\begin{cases}S,&\delta=0,\\\lfloor S/b\rfloor,&\delta=1.
\end{cases}                                       \tag{3}
\]

The interface agrees with the prescribed periodic words precisely when

\[
\boxed{
\lfloor B/b^m\rfloor=c_m,\qquad q=d_m,
\qquad \delta=0\ \text{or}\ S\bmod b=h'_m.
}                                                 \tag{4}
\]

The first equality supplies the correct carry to the first low bulk
column. If it fails, that column's digit differs from the required one
by one, even if later columns settle to a periodic carry. The second
equality supplies the periodic high carry to the outer high block.
With overflow, the bottom digit of the \((m+1)\)-digit high sum becomes
the first high bulk output digit, giving the final condition.

Conversely these equations make every outer block and every adjacent
periodic column agree with the proposed output. They solve the two
exterior interfaces. They do not yet solve the central carry source or
the center's return equation.

The carry values \(c_m,d_m\) depend on \(m\bmod r\). They are obtained
by completing one period in the two opposite directions from
\((c_0,d_0)\). Treating the outside labels themselves as the interface
carries for every \(m\) would lose this phase dependence.

## 3. Lossless graph lifting and why interface filtering comes last

A joint state is \(((l,h),X,Y)\). An edge combines one bulk transition
and one exact block transition with the same overflow bit, retaining
all three carry labels \((q,c_0,d_0)\). At width one, enumerate every
canonical endpoint pair and every nonconstant recurrent bulk state.

Retain exactly the graph edges that lie on a closed walk containing an
overflow. This is done by finding strongly connected components and
keeping those with at least one overflow edge. Every edge in such a
component has a positive closed witness walk: use strong connectivity
to visit the positive edge and return. Repeated vertices or edges are
allowed. A fixed temporal period or a simple-cycle restriction is not
imposed.

To lift width \(m-1\) to \(m\), extend each state by every digit pair

\[
X=x+ab^{m-1},\qquad Y=by+z,
\qquad0\le a,z<b.
\]

Project source and target blocks back to width \(m-1\). The projected
high carry is

\[
\widehat q=\lfloor(a+z+q)/b\rfloor.                \tag{5}
\]

The bulk state, its carry labels, and the overflow label are unchanged
by this radial projection. Retain only edges whose complete labelled
projection belongs to the previous graph, and repeat the positive
closed-walk pruning.

Inductively this loses no positive-growth closed walk of the full
width-\(m\) exterior/bulk graph: every such walk projects to one at the
previous width. Conversely every retained edge remains a genuine
joint transition and belongs to a positive closed walk at the current
width. Thus each completed graph is exact for its stated necessary
outer-block problem.

**The interface-filtered graph must not be used as the parent of the
next lift.** A true boundary of width \(m\) can have arbitrary digits
in its innermost added layer; it need not already agree with the bulk
at width \(m-1\). Using an empty filtered graph as a lifting parent
would create a false arbitrary-width exclusion. The implementation
keeps the unrestricted exterior graph for lifting and tests (4)
separately at each completed width.

Both constant interiors form an absorbing bulk set. Therefore a
closed walk with a nonconstant interior cannot enter that set, which
justifies removing it before this search. Period-one constant-run
mechanisms are intentionally outside the negative result.

## 4. A center map for future positive boundary cycles

The exterior graph is useful for synthesis as well as exclusion. When
a compatible exterior cycle is found, the remaining middle can be
handled by an exact finite-word map.

For this construction take equal numbers \(k\) of period-\(r\) blocks
on both sides of a fixed center \(C\) of width \(n\). Both exterior
boundaries have width \(m\). Let \(a=c_m\) and \(d=d_m\) be the
periodic interface carries of the chosen edge. Put

\[
D=C+R_n(C)+a.
\]

The central carry constraint is

\[
\lfloor D/b^n\rfloor=d.                            \tag{6}
\]

When (6) holds, the successor center is

\[
\boxed{C'=D\bmod b^n+\delta h'_m b^n,
\qquad n'=n+\delta.}                               \tag{7}
\]

The outgoing central carry supplies the high periodic block. If the
whole numeral overflows, the high periodic output shifts inward by
one position. After retaining exactly \(kr\) periodic positions, its
last output digit becomes the new leading center digit. Periodicity
identifies that digit as \(h'_m\), proving (7). The empty center is
included: \(b^0=1\), its remainder is zero, and (6) requires \(a=d\).

Let \(H\) be the conventional high repeated block beginning at radial
depth \(m\), and let \(L\) be the reversed low radial block beginning
there. A closed outer cycle with total growth \(g\) must be repeated
until the growth is a multiple of \(2r\) to seek a return adding the
same number of blocks on each side. The smallest such repetition is

\[
t=\frac{2r}{\gcd(g,2r)},\qquad s=\frac{tg}{2r}.
\]

The exact center target is then

\[
C_{\mathrm{final}}=H^s C L^s.                     \tag{8}
\]

Failure of one test of (8) does not exclude a return after a larger
multiple, and a finite center-word enumeration does not cover arbitrary
center width. Neither limitation affects the present negative result,
because no compatible positive exterior cycle was found at any
completed width.

For a positive candidate, conversion to the polynomial verifier is
direct. With \(q=b^{rk}\), \(\alpha=\operatorname{val}(H)/(b^r-1)\),
and \(\beta=\operatorname{val}(L)/(b^r-1)\), the full word
\(Y H^k C L^k X\) has coefficients

\[
\boxed{
(Y+\alpha)b^{n+m}q^2
+(C-\alpha b^n+\beta)b^m q
+X-\beta b^m.
}                                                  \tag{9}
\]

The existing exact periodic-polynomial verifier then checks every
reversal, a common parameter domain, scaled closure, and
nonpalindromicity. A local center return alone is not labelled a
Lychrel certificate.

### 4.1 Positive control

For binary constant interiors, take \(m=3\) and the two exterior states

\[
A=((0),(1),0,5),\qquad B=((1),(0),5,6).
\]

There are exact interface edges
\(A\to B\) with \((\delta,q,c_0,d_0)=(0,1,0,1)\), and
\(B\to A\) with \((1,0,1,0)\). Repeating this two-edge cycle twice
maps the three-digit center \(101_2\) to \(1\,101\,0=11010_2\).
The polynomial verifier recovers the known four-step binary family.
This checks that the center mechanism can accept a valid construction;
constant interiors were excluded only from the new nonconstant search.

## 5. Complete finite exclusions and explicit caps

Each exact interface graph in this experiment has a saved integer rank
\(R\) on its vertices with

\[
R(\text{target})>R(\text{source})
\]

for every compatible edge. Summing around a purported closed walk is
impossible. These finite rank certificates give acyclicity directly;
the result is not merely a failed search for a short cycle.

The requested maximum width was eight in every base, with a cap of
300,000 candidate states for each lifted graph. Base two reaches that
width limit. The other bases stop before constructing these next layers:

| Base | Next width | Required candidates | Cap |
| ---: | ---: | ---: | ---: |
| 3 | 8 | 827,550 | 300,000 |
| 4 | 4 | 367,392 | 300,000 |
| 5 | 5 | 841,800 | 300,000 |
| 6 | 3 | 1,399,680 | 300,000 |
| 7 | 3 | 1,031,352 | 300,000 |

These are computational caps, not bounds on possible boundaries.
Unrestricted exterior graphs remain nonempty at every final frontier.
Their emptiness after interface filtering cannot be propagated to
wider boundaries without a new argument.

To apply a completed width \(m\), both exterior boundary lengths must
be at most \(m\) in **every recurring phase**. Absorb adjacent periodic
digits into shorter boundaries until both have width \(m\), retaining
the global radial phases modulo three. Choose the family parameter
large enough that both periodic regions still contain arbitrarily
many complete periods. A genuine return would give a closed walk in
the rank-certified interface graph, a contradiction.

This implication places no restriction on the middle: only the outer
periodic portions and their finite exterior boundaries were used.
The explicit center construction in Section 4 is a narrower balanced
two-block synthesis scheme; its equal-copy assumption is not needed
for the outer-boundary exclusions.

## 6. Verification, artifacts, and unresolved structure

The implementation is
[`periodic_boundary_blocks.py`](../lychrelf/periodic_boundary_blocks.py).
The compressed artifact
[`periodic_boundary_synthesis.json.gz`](../results/periodic_boundary_synthesis.json.gz)
contains all twenty-six complete retained graphs, every labelled edge,
all compatible-edge rank certificates, and the exact stopping reasons.

The independent validator imports no package implementation. It uses
Tarjan components, reconstructs every block extension, enumerates
cyclic carry-bit words directly, and checks every strict rank
inequality. It audits 1,329,798 candidate states, 2,578,500 candidate
edges, and 87,605 compatible interface edges. Its record is
[`periodic_boundary_synthesis_validation.json`](../results/periodic_boundary_synthesis_validation.json).
The complete earlier bulk graph is a previously validated dependency,
whose source hash is checked.

Four focused tests cover positive closed-walk pruning, candidate caps,
literal full-word interface and center arithmetic at periods one through
four, and the independently certified binary positive control. The
literal tests include empty centers, both overflow branches, leading
zeros in fixed-width pieces, and matching the actual high carry when
different labels can share visible endpoint blocks. A separate conceptual
review confirmed the low/center/high split and the common-width scope.

```bash
python3 scripts/synthesize_periodic_boundaries.py
python3 scripts/validate_periodic_boundary_synthesis.py
python3 -m unittest tests.test_periodic_boundary_blocks
```

The hoped-for nonconstant width-three positive construction did not
materialize: every completed exterior interface already fails, so no
center search was started. The exact center map and polynomial conversion
remain available for a later surviving graph. A useful next structural
question is whether the finite increasing ranks can be expressed by a
formula valid at every boundary width; the saved finite ranks alone do
not establish such a formula.
