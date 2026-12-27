# The mark that prevents one extra pair

**English** · [简体中文](binary-marks.zh-CN.md) · [Topic index](topics.md)

Here is the proof of the [two-period bound](binary-ceiling.md). Use the [binary column equations](binary-phases.md) and put $w=uv$. Let $X_i,Y_i$ be the low and high output bits in the same inward order. Write $S_i=2c_i+d_i$ for the pair of carries. For $0\le i<w$, compare columns $i$ and $i+w$.

```math
S_i+S_{i+1}\equiv Y_i-X_i\pmod3,\qquad
\Delta_i=S_i-S_{i+w}\equiv(-1)^i\Delta_0\pmod3.
```

If the initial difference vanishes modulo three, the states either agree or are 0 and 3. Agreement closes a walk, hence [the coprime classification](binary-strips.md) applies. In the other case, the [transition table](../formal/BitDelta.lean) forces both states to stay fixed and both bits to agree throughout a joint period. Coprimality then forces constant words.

## 1. Why an alternating side is necessary

If both periods are odd, choose a high potential of period $v$ and match its initial difference with the low potential to the initial carry. The low potential then has period dividing $2u$. Since $2u$ and $v$ are coprime, the $2uv$ columns include every pair of potential phases. This contradicts the [independent phase lemma](../formal/BitPhases.lean) for two nonconstant words. [BitBothOdd](../formal/BitBothOdd.lean) needs no closing transition.

Reverse the walk if necessary so $u$ is even and $v$ is odd. Assume $\Delta_0$ is nonzero modulo three. For two distinct residues reading the same aligned columns, the [local table](../formal/BitPairs.lean) gives three rules, also valid after complementing both bits.

1. `00` cannot face `00`.
2. `00?` facing `011` forces `000`.
3. `000` requires the opposite triple to start with `01`.

Suppose `00` starts at a low position $i$ with $i+2<u$. Coprimality aligns it with every high triple before the joint period ends. Rule 1 excludes cyclic high `00`. The high period is odd and nonconstant, so it has `011`. Rule 2 forces a low triple of zeros. Align this with the high triple starting one column later. Now rule 3 fails.

So the first $u-1$ bits alternate. If the final bit breaks the pattern, a constant cyclic triple starts at $u-2$. Align it with high starts $0$ and $v-1$. Neither alignment loses its third column since $v\ge3$ and the third high phase is nonzero. Rule 3 now prescribes opposite values for the same high bit. This proves [alternation](../formal/BitInterior.lean) and hence $u=2$.

## 2. The forbidden extra column

Mark column $i$ when $(X_i,S_i)$ equals $(0,3)$ or $(1,0)$. Let $M_i$ count marks at $i,i+v,i+2v,i+3v$. A direct check of the [four states](../formal/BitMarks.lean) shows that in two copies separated by $2v$, the marks at a column and the next total one if its two output bits agree, zero otherwise. Shifting by $v$ flips only the low bit. Consequently

```math
M_i+M_{i+1}=1\quad(0\le i<v),\qquad M_0+M_v=1.
```

The second equality uses odd $v$. If column $4v$ also exists, then $S_0,S_{2v},S_{4v}$ all admit the initial bit pair and have equally spaced residues modulo three. The same table forces the first and last marks to agree. The two counts at the seam share the three interior columns, giving $M_0=M_v$, impossible for integer counts. The [explicit walks](binary-ceiling.md) attain the preceding length.
