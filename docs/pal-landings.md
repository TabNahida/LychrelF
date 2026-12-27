# When does one addition produce a palindrome?

**English** · [简体中文](pal-landings.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Among the nine billion ten-digit decimal inputs, **411,778,125** produce a ten-digit palindrome. Another **52,488** produce an eleven-digit palindrome. All 52,488 map to just **16 different outputs**. Of the first group, 2,500 already start at a palindrome.

## The column test

Take a positive $d$-digit input in base $b$. Let $q_i$ be the sum of the digits at positions $i$ from opposite ends, starting at zero. Double the center digit if there is just one. The following conditions are necessary and sufficient.

* At the same width in any base, all $q_i<b$.
* For a palindrome one digit longer in base $b\ge3$, every $q_i$ is either $0$ or $b+1$.
* For a palindrome one digit longer in binary, form the adjacent sums of a $(d-1)$-bit palindrome $u$ with every run of length at least two, padding with one zero at each end. The resulting list must be exactly the $q_i$. The output is $3u$.

For example, `23032` in decimal has opposite sums `4, 6, 0, 6, 4` and doubles to `46064`. In `2929 + 9292 = 12221` both sums are 11. Changing the inner 2 to zero gives `2909 + 9092 = 12001`, where the second sum is only 9.

## Why growth is restrictive

Write $c_i$ for the carry entering the low column and $h_i$ for the carry leaving the high column at depth $i$. Without growth, equal output digits give $h_{i+1}+bc_{i+1}=0$ whenever $c_i=h_i=0$. Start at the outside and repeat. For growth the output of low column $i$ matches the previous high column. In bases at least three the invariant is

```math
y_i=c_i+h_i,\qquad q_i=bc_{i+1}+h_i,\qquad c_{i+1}=h_i .
```

Initially $y_0=1,c_0=0,h_0=1$. The low column gives the second equality. If $h_i=0$ then $q_i<b$, and if $h_i=1$ then $q_i\ge b-1>1$. This forces the third equality. The high column gives the first equality for the next depth. Conversely, replace each sum $b+1$ by a 1 and each zero by a 0 to get a palindromic word $C$. The output $(b+1)C$ has palindromic digits given by adjacent sums. See the [column proof](../formal/PalColumns.lean).

In binary $q_0=1,c_1=0$. The invariant becomes $q_i=c_{i+1}+h_i$ and $c_{i+2}=h_i$ wherever both columns exist. Indeed comparison with the next low column gives $q_{i+1}=2c_{i+2}+h_{i+1}-h_i$. Unequal $c_{i+2},h_i$ would require either a carry from a zero sum or no carry from a sum of two. Thus the first $d-1$ high carries form a palindrome $u$ and the sums are its adjacent sums. This is exactly the input pattern of $2u$ with output $3u$. The [two-step test](pal-spacing.md) for growth requires all runs of $u$ to have length at least two. The [binary proof](../formal/PalLanding.lean) covers both directions.

## Exact counts

Let $N_0,N_1$ count inputs landing on palindromes with zero or one digit of growth, and $I_0,I_1$ the corresponding counts of distinct outputs. These are the four fields after the width in each `W` row of the [table](../results/pal_chains.txt). For $d\ge2$ put $m=\lfloor d/2\rfloor-1$, $e=d\bmod2$ and $a=\lceil b/2\rceil$. At fixed width [different opposite sums give different outputs](quinary-fibers.md).

```math
N_0=\frac{b(b-1)}{2}\left(\frac{b(b+1)}{2}\right)^m a^e,\qquad
I_0=(b-1)b^m a^e.
```

An outer sum $q$ below the base has $q$ orientations since the leading digit is positive. Each inner pair admits $q+1$. For growth in $b\ge3$ put $f=1+e(b\bmod2)$. A sum $b+1$ has $b-2$ orientations and the center can realize that sum only in an odd base.

```math
N_1=(b-2)(b-1)^m f,\qquad I_1=2^m f.
```

For $d=1$, $N_0=I_0=\lfloor(b-1)/2\rfloor$ and $N_1=I_1=b\bmod2$. For binary growth put $k=\lfloor(d-1)/2\rfloor$ and use the recurrence

```math
F_0(w)=0,\quad F_1(w)=1,\quad F_{k+2}(w)=F_{k+1}(w)+wF_k(w),
\qquad N_1=F_k(2),\quad I_1=F_k(1).
```

In fact $u$ has $2j+1$ runs, whose lengths are symmetric and at least two. Reserve two digits in the center run for even length and three for odd length. The number of choices is $\binom{k-1-j}{j}$ by distributing the remaining pairs. At each of the $j$ mirrored pairs of internal run boundaries, a sum of one admits two orientations. This gives the weighted recurrence.

## Which palindromes can have parents at both widths?

A same-width parent exists exactly when there is no unpaired center digit or that digit is even. Every palindrome obtained with growth in $b\ge3$ satisfies this automatically since it comes from adjacent sums of a symmetric mask. In binary the only exception is an odd-length output whose central bit is one. Its central bit agrees with that of $u$ because the central run of $u$ has length at least three. Thus for such odd lengths retain just the terms with odd $j$ in the sum for $I_1$ to count targets with both widths.

[Lean and Nanoda for general columns](../results/pal_chains_lean.json) · [Binary replay](../results/pal_spacing_lean.json) · [Counting code](../scripts/pal_chains.py) · [Reproduction](pal-chains.md)
