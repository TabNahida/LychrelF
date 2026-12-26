# Strict digit growth in the single-run model

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

For every decimal [fixed-ends return](../appendix-decimal/README.md) of period $p$ and total digit growth $g$,
```math
p < 4g .
```

The Lean result [`FourPhase.Shape.strict`](DecimalStrict.lean) places no bound on the period or the width. The [orbit appendix](../appendix-orbit/README.md) gives the complementary inequality $2g\le p$. Strictness below is specific to the return model.

## Why the graph is sufficient

Suppose $p=4g$. The exterior phase pattern must repeat 0001, where 1 denotes an overflow. The middle digit advances by multiplication by 2 modulo 9 at each addition. Over four steps this is multiplication by 7. The [earlier obstruction](../appendix-decimal/DecimalObstruction.lean) eliminates the fixed digits 3 and 6 of this four-step map. The two remaining cycles are $(1,7,4)$ and $(8,2,5)$. [DecimalDual](DecimalDual.lean) interchanges them by complementing digits, carries and the adjusted delayed digit. [DecimalWalk](DecimalWalk.lean) formalizes this reduction.

A [finite graph](DecimalGraph.lean) represents possible bi-infinite sequences of cut labels. Our certificate contains 746 vertices and 5,320 arcs. A triangle on vertices 172, 237, 720 carries the three starting labels 960, 655, 252. We check two assertions.

* Whenever the current labels occur on a graph walk, any one-layer predecessor also occurs on a graph walk.
* Neither exterior label 128 nor its complement 1279 can occur twice consecutively on a walk. Three individual exterior-labelled arcs are present. An isolated occurrence cannot realize a constant exterior sequence.

For the first assertion each graph vertex stores a 12-bit tag for each of 19 possible opposite digit sums. A tag below 1024 denotes a projected graph vertex. Larger tags certify deletion. An even deletion tag requires a strictly smaller even deletion tag to its right. An odd one requires a strictly smaller odd deletion tag to its left. Both descents are impossible along a two-sided walk. For two surviving tags the projected arc with the required new label must be in the graph. The finite checks cover every inverse local transition for each arc.

Iterating this closure starts at the triangle and covers arbitrarily many layers. A finite end would have to reach the constant exterior. This proves the contradiction.

## Construction and audit

[The C++20 search](decimal_graph.cpp) builds the graph using successive products with the local transition relation and deletion of dead ends. After twelve layers the next trimmed product projects back by dropping the oldest digit sum and retaining the phase. The projection and descent tags in [certificate.txt](certificate.txt) make closure independently checkable. The proof uses these checks directly, without inferring stability from equality of counts.

[The Python verifier](verify_graph.py) compares GCC and Clang builds, checks 26,720 local transitions by inverse arithmetic, recomputes the layers, verifies the certificate and exercises damaged cases. [DecimalChart](DecimalChart.lean) stores the finite data. [DecimalBound](DecimalBound.lean) checks the graph in 64 parts with `decide +kernel`. The graph search has no authority to introduce a theorem.

~~~sh
python3 -I -B appendix-strict/verify_graph.py
python3 -I -B appendix-strict/verify_strict.py --saved
python3 -I -B appendix-strict/verify_strict.py
~~~

[Graph audit](graph.json) · [Signatures](statements.txt) · [14 results](formal_audit.json) · [Source replay](../strict-source.log) · [Saved replay](../strict-saved.log)
