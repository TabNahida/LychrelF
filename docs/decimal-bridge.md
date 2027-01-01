# From a 62 million checkpoint to smaller starting widths

**English** · [简体中文](decimal-bridge.zh-CN.md) · [Topic index](topics.md)

Let $x_t=T^t(196)$ in decimal, with $T(x)=x+R_{10}(x)$. At time 62,000,000 the orbit has 25,662,446 digits. Use the **entire** list of opposite sums at this point, even though it passes through the centre.

**Result.** Every positive integer with at least 51,324,892 digits whose outer 25,662,446 sums agree with this list avoids palindromes for the **next 38,000,000 additions**. It finishes with at least **18,700,073** outer sums matching $x_{100000000}$. Its centre can be arbitrary. The claim begins with the first addition.

This transfers the [200 million guarantee](decimal-checkpoint.md) to the [nine-step families](decimal-moment.md) at **every length $L\ge25662450$**, down from the sufficient length 41,388,550 for a direct restart at 100 million.

A **root** is a positive integer with no positive predecessor under $T$. At length 25,662,450 at least $2.6\times10^{15794460}$ roots avoid palindromes from time zero through step 200,000,000. Among **all** starts of that length avoiding palindromes over this interval, at most a fraction $10^{-3382904}$ have a positive predecessor.

## 1. Why the input can be shorter than the protected word

Write $W=25662446$. For $d\ge W$ the [separated copies lemma](../formal/SeparatedCopies.lean) gives

```math
T^{62000000}\bigl(196(10^d+1)\bigr)=x_{62000000}(10^d+1).
```

The two copies on the right have disjoint digits, with room for all $W$ outer pairs. They provide the exact sum list of the single copy in order, including the part past its centre. The [100 million proof](decimal-guard.md) already checks the first 62 million palindrome tests of the reference. From that point on the guarded pairs suffice.

Set $d=L-3-(L\bmod2)$. Then $L\ge25662450$ suffices for both parities. The [nine-step merger](decimal-nine.md) reaches exactly the same ninth integer as the two copies. The bounds for all starts surviving the entire period follow from [the root estimate](../formal/MomentNine.lean) and the [restart lemma](../formal/SeparatedCheckpoint.lean). The 38 million steps take the orbit from step 62 million to step 100 million. The endpoint of the complete argument stays at 200 million.

## 2. What the overlap check verifies

Only the short reference is read past its middle. In [the pair program](../scripts/cuda_pairs.cu), `--reference` permits a requested depth up to the full width. Each input covered by the inference must still have twice the initial depth in digits. All these inputs have disjoint ends. At every cut the [CPU checker](../scripts/audit_decimal_guard.cpp) considers both possible incoming carries, just as in the [original guard](decimal-guard.md). The real short reference determines the cut schedule. It does not supply a guessed carry for another integer.

The [19 segments](../results/decimal_bridge.json) of two million additions agree with the earlier [full reference run](../results/decimal_guard_100m.json) on every transcript digest and endpoint digest. The independently replayed [digit program](../scripts/cuda_orbit.cu) matched the paired output byte for byte. The CPU checked 68,513,149,900 tail states. The longest leading agreement on the reference was 38 pairs. At time 100 million this leaves 200,073 pairs beyond the 18,500,000 required for the next 100 million additions. Thus the 38 million steps to this checkpoint and the next 100 million cover 138 million steps after the initial 62 million.

## 3. Where Lean enters

The [Lean proof](../formal/MomentNine.lean) expresses the condition at the join as `DecimalMoment.transfers`. For **every** allowed input it requires the output after 38 million additions to have room for 18,500,000 disjoint pairs and to match the required sums. The width condition holds because the inputs already have at least 51,324,892 digits and reverse-and-add cannot decrease width. The sum condition follows from the carry audit. The original reference at 62 million is too short to qualify as one of those inputs.

`DecimalMoment.compose_guards` joins the two guarantees for 138 million additions. `DecimalMoment.at200` uses this result in the root estimate. Its conclusion for 196 itself needs only the first 100 million tests, the width there and the second guard. Both conclusions are conditional on the corresponding finite checks.

## 4. Reproduction

The [driver](../scripts/decimal_bridge.py) requires a local file containing the full reference integer on one line. The first two runtime commands below regenerate that file. Omit them if the file is already available. Use a fresh directory for a full run, or pass `--resume` to a generation stage to reuse completed segments. Running without arguments only checks the summary against the previous digests.

```sh
xmake -b cuda_pairs
xmake -b cuda_orbit
xmake -b audit_decimal_guard
build/native/cuda_orbit 196 62000000 > build/orbit62.txt
sed -n 's/^last //p' build/orbit62.txt > build/point62.dec
python3 -I -B scripts/decimal_bridge.py --pairs build/bridge62 --endpoint build/point62.dec
python3 -I -B scripts/decimal_bridge.py --digits build/bridge62 --endpoint build/point62.dec
python3 -I -B scripts/decimal_bridge.py --verify build/bridge62 --endpoint build/point62.dec --jobs 12
```

The carry checks and long integer calculations are finite computations. Lean checks the implication from the stated orbit and guard hypotheses. No infinite decimal trajectory is certified here.
