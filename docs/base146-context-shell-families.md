# Ordinary base-146 Lychrel numbers from the asymmetric core context

**English** · [简体中文](base146-context-shell-families.zh-CN.md) · [Topic index](topics.md)

The asymmetric core family gives explicit **ordinary Lychrel numbers in
base 146** after insertion into the existing compatible outer shell.
For every pair of independent integers $r\ge0$ and $k\ge1$, the full word
$A_{r,k}$ below has length

```math
|A_{r,k}|=178+2r+2k
```

and satisfies $`T_{146}^4(A_{r,k})=A_{r,k+1}`$. All four intermediate
phases have unequal first and last digits, so the ordinary reverse-and-add
orbit never reaches a palindrome. The first displayed seed, $A_{0,1}$,
has exactly 180 base-146 digits.

Here $`T_b(N)=N+R_b(N)`$ uses ordinary integer digit reversal in base $b$.

This is a consequence of the established core and shell identities.
No mathematical novelty, minimum-length, decimal Lychrel, or distinct
numerical-orbit assertion is made. In particular, increasing $k$ at fixed
$r$ explicitly moves along the same orbit.

## 1. Fixed-width words and the internal family

All arrays list integer digits most significant first; every entry lies
between 0 and 145. Put $b=146$, $M=145$, and let $R_n(x)$ reverse
exactly $n$ digits, preserving internal leading zeros. Write

```math
\mathsf U_n(x)=x+bR_n(x)+M-b^n,\qquad
  \mathsf V_n(x)=x+R_n(x)+1.
```

These internal maps differ from ordinary reverse-and-add. Their domains
include the required fixed-width bounds. The shortest returning chain is

~~~text
W = [36,10,92,9,37]
Z = [36,45,102,102,46,36]
F = [72,92,59,58,91,73]
Y = [73,18,4,119,5,18,72]
~~~

Its four half-steps are $W\to Z\to F\to Y\to MW0$, with raw and
ordinary internal half-steps alternating. Padding $r$ times gives the
chain

```math
M^rW0^r\ \longrightarrow\ 0^rZM^r\;
 \longrightarrow\ M^rF0^r\ \longrightarrow\ 0^rYM^r\;
 \longrightarrow\ M^{r+1}W0^{r+1}. \qquad\text{(1)}
```

For example, the raw padding identity is
$`\mathsf U_{n+2}(Mx0)=0\,\mathsf U_n(x)\,M`$.
The following ordinary half-step gives
$`\mathsf V_{n+3}(0zM)=M\,\mathsf V_{n+1}(z)\,0`$.
Induction proves (1), with all widths preserved, for every $r\ge0$.

Let $L=(36,82,112,49,55,72)$ and $R=(72,55,50,111,81,37)$.
The [fixed-context certificate](fixed-core-contexts.md) supplies:

| Phase $i$ | Left word $L_i$ | Right word $R_i$ |
| ---: | --- | --- |
| 0 | 36 82 112 49 55 72 145 | 0 72 55 50 111 81 37 |
| 1 | 36 118 48 16 104 127 73 | 72 127 105 17 47 118 36 |
| 2 | 73 90 95 34 64 108 145 | 0 109 63 33 96 90 73 |
| 3 | 73 18 40 128 98 27 109 | 109 27 97 129 41 18 72 |
| 4 | 145 36 82 112 49 55 72 | 72 55 50 111 81 37 0 |

Applying this certificate to (1) gives the exact four core words

```math
\begin{aligned}
C_r&=L_0M^rW0^rR_0=LM^{r+1}W0^{r+1}R,\\
Z_r&=L_1 0^r ZM^rR_1,\\
F_r&=L_2M^rF0^rR_2,\\
Y_r&=L_3 0^r YM^rR_3.
\end{aligned} \qquad\text{(2)}
```

Their widths are $\ell,\ell+1,\ell+1,\ell+2$, where $\ell=19+2r$,
and their next half-step is $MC_r0$. To see the final closure directly,

```math
L_4(M^{r+1}W0^{r+1})R_4
 =(ML)(M^{r+1}W0^{r+1})(R0)=MC_r0.
```

The [complete core-language proof](core-constructor-obstructions.md)
independently proves that every $C_r$ is an unbordered primitive
returning core. The shell consequence here requires the exact returning
chain, rather than unborderedness.

## 2. The compatible outer shell

Use the same base-146 exterior as
[Extended base shell families, Sections 2 and 4](extended-base-shell-families.md).
Its prefix $U$ has width $a=80$ and is

~~~text
[
  1,143,5,134,23,98,93,104,82,126,40,66,13,117,57,
  32,79,131,30,84,121,50,46,53,39,67,11,121,49,48,
  49,47,51,43,59,27,89,111,70,6,131,29,86,117,58,
  30,83,123,46,54,37,71,3,137,17,110,71,4,135,21,
  102,85,120,52,42,61,23,97,95,100,90,110,72,2,139,
  13,118,55,36,72
]
~~~

This one array determines the remaining shell words exactly. Put
$`u=[U]_b`$, $D=b^{80}$, $H=b^{79}$, and define

```math
p=D+H-1-u,\qquad
  v=R_{79}\left(\frac{p-u-1}{b}\right),\qquad
  t=v+R_{80}(u). \qquad\text{(3)}
```

Represent $v,p,t$ at widths $79,80,80$ as $V,P,Q$. The quotient in
(3) is integral and belongs to $`[0,H)`$. Direct independent integer
checks give all four exterior identities

```math
\begin{aligned}
p&=u+1+bR_{79}(v),\\
t&=v+R_{80}(u),\\
p+R_{80}(t)+1&=b(u+1),\\
R_{80}(p)+R_{80}(u)&=D.
\end{aligned} \qquad\text{(4)}
```

All four shell words have legal digits, and their fixed endpoint pairs
are

```math
\bigl(U_{\mathrm{first}},V_{\mathrm{last}}\bigr)=(1,143),\qquad
  \bigl(P_{\mathrm{first}},Q_{\mathrm{last}}\bigr)=(145,144). \qquad\text{(5)}
```

The new artifact copies all four complete arrays and exact integer
values from the earlier certificate, then rechecks (4). No outer-shell
search is repeated.

## 3. Two universal shell transitions

For an arbitrary width-$`n`$ internal word $X$ of value $x$, define

```math
\mathsf E_k(X)=UM^kX0^kV,\qquad
  \mathsf O_k(Z')=P0^{k-1}Z'M^{k-1}Q,\qquad k\ge1.
```

Assume $Z'=\mathsf U_n(X)$ has width $n+1$, and put
$F'=\mathsf V_{n+1}(Z')$, also at width $n+1$.
Let their values be $z,f$, and put $q=b^k$. Concatenation gives

```math
\begin{aligned}
[\mathsf E_k(X)]_b
 &=(u+1)b^nHq^2+(x-b^n)Hq+v,\\
{}[\mathsf O_k(Z')]_b
 &=p b^nHq^2+(z+1)Hq+t-D.
\end{aligned}
\qquad\text{(6)}
```

The reversals of these full words are

```math
\begin{aligned}
R(\mathsf E_k(X))
 &=R_{79}(v)b^{n+80}q^2+(R_n(x)+1)Dq+R_{80}(u)-D,\\
R(\mathsf O_k(Z'))
 &=(R_{80}(t)+1)b^nHq^2
   +(R_{n+1}(z)-b^{n+1})Hq+R_{80}(p).
\end{aligned}
\qquad\text{(7)}
```

The outermost digits are nonzero, so these fixed-width reversals equal
ordinary integer reversal. Adding the first line of (6) to the first
line of (7), the quadratic coefficient becomes $p b^nH$ by (4).
The linear coefficient becomes
$H(x+bR_n(x)+b-b^n)=H(z+1)$, and the constant becomes $t-D$.
Thus

```math
T_b(\mathsf E_k(X))=\mathsf O_k(\mathsf U_n(X)). \qquad\text{(8)}
```

Adding the second lines, the quadratic coefficient becomes
$(u+1)b^{n+1}H$; the linear coefficient becomes
$H(z+R_{n+1}(z)+1-b^{n+1})=H(f-b^{n+1})$; and the constant
is $t-D+R_{80}(p)=v$. Therefore

```math
T_b(\mathsf O_k(Z'))=\mathsf E_k(\mathsf V_{n+1}(Z')). \qquad\text{(9)}
```

These are exact identities for every $k\ge1$ and every width-valid
inner half-step. Empty runs at $k=1$ cause no exception. Neither identity
restricts the internal parameter $r$.

## 4. Four full phases and the infinite nonpalindrome conclusion

Insert (2) into (8)--(9). The four full integer words are

```math
\begin{aligned}
A_{r,k}&=UM^kC_r0^kV,\\
H_{r,k}&=P0^{k-1}Z_rM^{k-1}Q,\\
B_{r,k}&=UM^kF_r0^kV,\\
J_{r,k}&=P0^{k-1}Y_rM^{k-1}Q.
\end{aligned} \qquad\text{(10)}
```

Their exact ordinary reverse-and-add transitions are

```math
A_{r,k}\longrightarrow H_{r,k}\longrightarrow B_{r,k}
 \longrightarrow J_{r,k}\longrightarrow A_{r,k+1}. \qquad\text{(11)}
```

For the last equality, the core becomes $MC_r0$, and

```math
UM^k(MC_r0)0^kV=UM^{k+1}C_r0^{k+1}V.
```

The first two phase lengths are $178+2r+2k$ and the next two are
$179+2r+2k$; the next seed has length $180+2r+2k$.
The endpoint pairs alternate between $(1,143)$ and $(145,144)$.
Both pairs are unequal, so **every phase is nonpalindromic**.

For any starting $r\ge0,k\ge1$, induction in the number of four-step
blocks applies (11) at $k,k+1,k+2,\ldots$. It covers every ordinary
iteration, proving that $A_{r,k}$ is a Lychrel number in base 146.
The parameter $r$ controls the internal core padding before context
application; $k$ controls the independent outer shell. No relation
between them is required.

## 5. An exact 180-digit seed

Here is $A_{0,1}$, with **one base-146 digit per array entry**:

~~~text
[
  1,143,5,134,23,98,93,104,82,126,40,66,13,117,57,
  32,79,131,30,84,121,50,46,53,39,67,11,121,49,48,
  49,47,51,43,59,27,89,111,70,6,131,29,86,117,58,
  30,83,123,46,54,37,71,3,137,17,110,71,4,135,21,
  102,85,120,52,42,61,23,97,95,100,90,110,72,2,139,
  13,118,55,36,72,145,36,82,112,49,55,72,145,36,10,
  92,9,37,0,72,55,50,111,81,37,0,73,35,55,118,
  13,140,1,71,110,90,100,96,98,23,61,41,51,120,86,
  102,21,136,3,71,110,17,138,3,71,37,53,45,124,84,
  29,57,118,86,29,132,5,69,112,90,27,59,43,51,47,
  49,47,49,122,11,67,39,53,45,49,122,84,29,132,80,
  31,57,118,13,65,39,126,82,104,94,98,23,134,5,143
]
~~~

The first 80 entries are $U$, followed by one 145, the 19-digit core

~~~text
[36,82,112,49,55,72,145,36,10,92,9,37,0,72,55,50,111,81,37]
~~~

one zero, and the final 79 entries $V$. This specifies the ordinary
integer exactly. The JSON artifact also stores its decimal encoding,
which does not change the base in which its Lychrel property is proved.

## 6. Reproduction and independent checks

- [Generator](../scripts/certify_base146_context_shells.py).
- [Complete arrays and parameter samples](../results/base146_context_shell_families.json).
- [Independent validator](../scripts/validate_base146_context_shells.py).
- [Saved independent audit](../results/base146_context_shell_validation.json).
- [Certificate corruption tests](../tests/test_base146_context_shells.py).

The generator uses ordinary integer arithmetic and fixed-width integer
reversal. The validator imports no production context, shell, or core
arithmetic helper. It separately checks the four outer identities,
eight scalar context-update identities and context closure, then
reconstructs the source chain and sampled transitions by digit-column
arithmetic.

The audit uses every pair in

```math
r\in\{0,1,2,5,20\},\qquad k\in\{1,2,7\}.
```

It verifies four shortest-source transitions, 20 family-core transitions,
and 60 full ordinary transitions. Another 120 checks compare the full
word values and reversals against the polynomial expressions (6)--(7).
Every sampled phase is checked for
its precise length and nonpalindrome endpoints, and all 180 first-seed
digits and the decimal encoding are checked. These finite audits support
the transcription and implementation; the proof for arbitrary independent
parameters is (1)--(11).

~~~sh
python3 scripts/certify_base146_context_shells.py
python3 scripts/validate_base146_context_shells.py
python3 -m unittest discover -s tests -p 'test_base146_context_shells.py'
~~~

The previous shell and core artifacts remain unchanged and SHA256 bound
to this consequence. No additional base search or trajectory search is
used.
