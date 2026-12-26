# 任意进制下一步得到回文和的判据

[English](README.md) · **简体中文** · [专题索引](../../topics.zh-CN.md)

[研究导航](../../README.zh-CN.md) · [全部附录](../README.zh-CN.md#成果索引) · [复算前先还原证明包](../README.zh-CN.md#还原可运行的副本)

将 `n > 0` 写成标准的 `b` 进制表示，其中 `b ≥ 2`。从右向左读出的数位记为 `x_j`，从左向右读出的数位记为 `y_j`。两列数位读完后都继续补零。令 `q_j = x_j + y_j`。若总位数为奇数，中间一项为中心数位的两倍。反转相加的结果为 `T(n) = n + reverse_b(n)`。

## 判据

当 $b\ge3$ 时，和为回文数的充要条件是下列两种互斥情形之一成立。

* **位数不变。** 所有数位对都满足 $`q_j<b`$，相加时没有进位。
* **位数增加一位。** 每个 $q_j$ 均为 0 或 $b+1$，且最外侧的数位对之和必须是 $b+1$。输出的每个数位只能是 0、1 或 2。

[Ando 的定理 3.7](https://github.com/nkc-daiki/196-carry-asymmetry#readme) 给出了针对 $b\ge3$ 的这一准则。本附录提供了 Lean 的证明以及一个 [二进制的单独测试](#二进制)。

例如 `56 + 65 = 121` 属于第二条规则。在十进制下， `196 + 691 = 887` 未能通过两个测试。一步说明不了 196 的其余无限轨道情况。

证明见 `PairRule.quiet`、 `overflow`、 `one_step` 和 `output_bound` 在 [PairRule.lean](PairRule.lean) 中。对于一个正起点项，正时间意义下的避让等价于在轨道上（包括起点项） **每一个** 输入处满足以下条件。某些 `q_i ≥ b` 和某些 `q_j` 位于 `{0,b+1}` 之外。这两个位置可能重合。严格的谓词还要求起点项是非回文的。参见 `PairRule.positive` 和 `PairRule.strict`。

## 为何进位规则成立

设 `c_j` 为输入端的进位， `h_j` 为相反端的输出进位。连续的数对从 `(0,g)` 开始，其中 `g` 表示长度变化。若输出为回文数，则其低位数字 `p_j` 满足

```math
\begin{aligned}
q_j+c_j &= b c_{j+1}+p_j,\\
q_j+h_{j+1} &= b h_j+p_{j+g}.
\end{aligned}
```

对于 `g = 0`，两个零进位会传播。对于 `g = 1`，外侧数位为一。对 `p_j = c_j + h_j` 进行归纳。第一个方程给出 `q_j = b c_{j+1} + h_j`。第二个方程迫使 `c_{j+1} = h_j`，因为进位是比特， `0 ≤ p_{j+1} < b` 和 `b > 2`。随后它给出了下一个位置的归纳步骤。反之，设定 `a_j = [q_j ≠ 0]` 和 `a_{−1} = 0`。在增长情形下，输出为 `a_{j−1}+a_j`。这与外侧数位为一的情况对称。填充以及长度的变化在 [PairWidth.lean](PairWidth.lean) 中得到合理化。

## 二进制

不变长度规则仍然成立。增长情况需要单独测试。在 `110₂ + 011₂ = 1001₂` 中，数对的和为 `1,2,1`。一个状态 `s = 4c + 2h + p` 由三个比特组成。在 `d = q_j` 中，当且仅当从 `s` 转移到 `v = 4c' + 2h' + p'` 时。

```math
d+c=2c'+p,\qquad d+h'=2h+p'.
```

从 3 开始，要求路径最终在填充流上停留在状态 0。通过向前恢复低位进位、向后恢复高位进位来证明充分性。参见 [PairBinary.lean](PairBinary.lean) 中的 `PairRule.Binary.all` 和 `PairRule.Binary.exception`。对于有限检查，八列填充足以通过删除环路实现。

## 从本目录复算

~~~sh
python3 -I -B verify_hit.py --saved
python3 -I -B verify_hit.py
python3 -I -B verify_hits.py
python3 -I -B verify_hits.py --compiler clang++ --sanitize
~~~

前两条命令检查 24 个命名的 Lean 结果和损坏的控制项。其余两条命令测试所有完整位宽 `k` 与 `b^k ≤ 1,100,000` 对应的所有正输入 `2 ≤ b ≤ 64`。C++将规则与普通整数反转进行对比，用于 20,093,034 输入。Python 直接验证这些 1,215,802 情况，包括所有二进制情形。它独立验证所有 272 个位宽计数，使用这些基本计数进行 `b ≥ 3`。

对于 `k = 2m + r`、 `m ≥ 1`、 `r ∈ {0,1}`，输入的数量为

```math
\begin{aligned}
\text{Unchanged length}\quad &\frac{b(b-1)}{2}
  \left(\frac{b(b+1)}{2}\right)^{m-1}\left\lceil\frac b2\right\rceil^r,\\
\text{One extra digit}\quad &(b-2)(b-1)^{m-1}(1+(b\bmod 2))^r.
\end{aligned}
```

因数计数包括外侧具有非零首位数字的数对、自由的内层数对以及可能的中心数位。在宽度为一的情况下，计数值为 `floor((b−1)/2)` 和 `b mod 2`。这些计数值属于额外验证，不在正式陈述之内。详见 [hits.json](hits.json) 中的所有行。
