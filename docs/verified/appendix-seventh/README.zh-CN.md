# 十进制回文出现密度的统一上界 1/7

[English](README.md) · **简体中文** · [专题索引](../../topics.zh-CN.md)

[研究导航](../../README.zh-CN.md) · [全部附录](../README.zh-CN.md#成果索引) · [复算前先还原证明包](../README.zh-CN.md#还原可运行的副本)

沿用 [计数约定和前缀模型](../appendix-density/README.zh-CN.md)。每次出现回文后都继续迭代，后续出现的回文照常计数。对任意十进制正整数输入和任意非负步数，以下各界均成立。

| 约定 | 界 | 达到等式的例子 |
|---|---|---|
| Times 1 到 $t$ | $7H(n,t)\le t+59$ | $n=10000$, $t=18$, $H=11$ |
| 0 到 $t$ | $7H_0(n,t)\le t+60$ | $n=10001$, $t=17$, $H_0=11$ |

第一个界限也适用于每个 `t` 个连续输出的段。这些例子使得 **加法常数** 最优。除以 `t` 并取上极限得到至多 `1/7`。某些轨道是否达到这一极限密度是一个独立的问题。

## 所陈述范围内的所有线性界限

对于非负整数 `a,b,c` 且满足 `b ≤ 7a` 的情形，不等式 `b H(n,t) ≤ a t + c` 对所有正整数 `n` 和所有 `t` 成立，等价于

```math
4b\le4a+c,\qquad 9b\le12a+c,\qquad 11b\le18a+c.
```

对于 `H₀`，等价条件是

```math
b\le c,\qquad 4b\le3a+c,\qquad 9b\le11a+c,\qquad 11b\le17a+c.
```

见 `FourPhase.Prefix.Numeric.classification7` 在 [DecimalSeventh.lean](DecimalSeventh.lean) 中。包容性证明可以将起始回文数的数位作为前缀转移的虚拟数对和，其进位为零。这实现了额外的初始回文，即使没有任何整数以该回文数作为其直接输出。其他不等式通过展开和对所得线性包络进行边界估计来证明。无需关于远离两端的数位的任何假设。

对于 **196**， `Numeric.decimal196` 在每一个正的 $t$ 上证明了 $`7H(196,t)<t`$，并在 $t\ge100$ 时证明了 $7H(196,t)+82\le t$。该证明检查了前 100 次加法，在那里得到价格 18，然后应用相同的望远镜法。这仍然允许未来出现回文数。

## 证据与复算

`seventh.txt` 将深度为九的 305,704,134,738 前缀压缩为 5,081,166 叶节点。在每一个叶节点处均检查两种可能的输入进位，从而得到 10,162,332 的局部测试。Lean 表根据 18 种可能的首位和被分割。 [CheckSeven.lean](CheckSeven.lean) 将各部分合并。原生生成器与密度附录共享。Lean 证书独立于搜索过程进行验证。

从该目录出发，其余提取的捆绑包已就位，

~~~sh
python3 -I -B verify_certificates.py --saved
python3 -I -B verify_certificates.py --parallel
python3 -I -B verify_seventh.py --saved
python3 -I -B build_table.py stage --jobs 4
python3 -I -B verify_seventh.py --work stage --use-table
~~~

最后两条命令是完整的分阶段构建。从一个全新的目录名开始。保存的复算跳过编译，但仍会在 Lean 和 Nanoda 中检查整个导出内容。大型项可能需要数小时。
