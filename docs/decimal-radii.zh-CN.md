# 任意十进制轨道的一步合流下界，指数提高到 12/19

[English](decimal-radii.md) · **简体中文** · [专题索引](topics.zh-CN.md)

从**任意**一个位数 $D$ 充分大的十进制正整数出发，做 $5D$ 次反转相加，其中必有一项能由至少 $2^{cD^{12/19}}$ 个不同的非回文根一步到达， $c>0$ 为绝对常数。根指没有正整数前驱的正整数。相加遇到回文仍然继续。

[5/8 的证明](decimal-renewal.zh-CN.md)在回看的每个位宽上都要求相同的最短窗口长度。这里让中间一带的位宽可以采用较短窗口。[下一份证明](decimal-lifespan.zh-CN.md)进一步利用每段的存活信息，把指数提高到 **25/39**。

## 1. 整数判据

用 $T$ 表示一次相加，记 $x_t=T^t(x)$。设 $x>0$ 至少有 $2N+2$ 位，且 $14\le K<N$。假定

```math
(128K)^{12}(K-13)^7 < (3N)^{12}.
```

则存在 $t\le10N+2$，至少有 $2^{K-3}$ 个互异的非回文根 $y$ 与 $x_t$ 等长且满足 $T(y)=x_{t+1}$。[Lean 证明](../formal/DecimalRadii.lean)允许对任意整数 $s\ge2$ 取 $K=s^{12}$ 和 $N=43s^{19}$。若 $x$ 在所有正步都避开回文，每个这样的根从第零步起就避开回文。十进制下是否存在满足此前提的轨道仍是开放问题。

## 2. 短窗口能回看多远

沿用[原有计数](decimal-renewal.zh-CN.md)，考察 $10N$ 步中最外侧的 $N$ 对数位。数位和从 1 到 17 的对称列称为活跃列。一个窗口若在来源行全是活跃列，下一行全为 0 或全为 18，就称它在这一步新生。长度 $11+i$ 的新生窗口总数记作 $C_i$，从段首开始的个数是 $J_i=C_i-C_{i+1}$，并记 $F(k)=\sum_{i<k}C_i$。

令 $R_i=\lceil3i/7\rceil$。若早先某行比来源行少 $h$ 位，其中 $1\le h\le R_k$，位于列区间 $[a,b]$ 的新生窗口可以在该位宽上标记下列闭区间内的列。

```math
a+\lfloor2h/3\rfloor+2\le j\le b-\lfloor5h/3\rfloor-5.
```

允许选取任何满足 **$R_i+h\ge R_k$** 的 $i\le k$。若两个来源占用同一个标记，从较早的来源到较晚的来源至多增位 $R_k-h$ 次。早先新生的段能存活到足以碰到后来全活跃窗口的时刻。[排斥论证](../formal/CrowdSurvival.lean)只需要早先那一段的长度。因此[不同来源时刻不会共用标记](../formal/CrowdAllocation.lean)。同一来源行内只计并集。

## 3. 整数配对

记标记总数为 $S$。将每个距离复制七份，再为每个 $s=0,\ldots,k-1$ 分配三份。具体对 $0\le j<3k$ 取

```math
h=1+\lfloor j/7\rfloor,\qquad s=\lfloor j/3\rfloor,\qquad i=\max(s,k-s).
```

这些选择[满足两侧余量要求](../formal/CrowdRadii.lean)，每个段首窗口还能多标至少 $i-s$ 列。令 $B_s=C_i+(i-s)J_i$，则 $7S\ge3\sum_{s<k}B_s$。取 $m=\lfloor k/2\rfloor$ 和 $a=k-m$。对 $0\le r<m$，把 $s=m-r-1$ 与 $s=a+r$ 配成一对。每对至少贡献

```math
2C_{a+r+1}+2(r+1)J_{a+r+1}.
```

[将各对求和](../formal/CrowdPairing.lean)得到 $4(F(k+1)-F(a+1))-2mC_{k+1}$。保留 $F(k+1)$ 中的 $C_k$，可把斜率项的系数减去四。对 $k\ge4$，有

```math
12F(k)\le7S+12F(a+1)+3(k-4)C_k.
```

假设这一范围内每行至多有 $K$ 个活跃列。令 $G$ 为增位次数， $Y(k)=F(k)+12GK$。[已有的标记上界](decimal-renewal.zh-CN.md)仍然成立，因为该上界只用到两侧余量和回看范围。合并得到

```math
69Y(k)\le48Y(a+1)+49Y(R_k)+12(k-4)C_k.
```

## 4. 最大值与端点

在 $4\le k\le K-10$ 上最大化 $Y(k)^{12}/(k-3)^7$。若 $k\ge8$，则 $2(a+1-3)\le k-3$ 且 $7(R_k-3)\le3(k-3)$。两个较小尺度上的 $Y$ 值分别至多为 $0.6675Y(k)$ 和 $0.6101Y(k)$。这两个有限小数都是向上取整得到的有理上界。

令 $u=k-3$，由右邻项和[多项式不等式](../formal/CrowdTwelfth.lean) $(12u+7)^{12}\ge12^{12}u^5(u+1)^7$ 得 $12uC_k\le7Y(k)$。最大尺度处 $C_{K-10}=0$，所以同样成立。然而 $48\cdot6675+49\cdot6101+70000=689349<690000$，与递推式矛盾。因此[最大值](../formal/CrowdCrest.lean)只能在四到七之间取得。

在这四个尺度上使用 $Y(k)\le(12+5k)GK$，即可得到最大值上界。将上界用于 $K-10$，再用 $3GN\le4Y(K-10)$ 就与整数判据矛盾。最后的[根构造](decimal-roots.zh-CN.md)至多再用两步。

## 5. 复核

[Python](../scripts/decimal_radii.py)在[八条轨道](../results/decimal_radii.json)上分别计算两种标记数。[Lean 与 Nanoda 报告](../results/decimal_radii_lean.json)列出导出的定理以及用于测试拒绝篡改的定理名。

```sh
python3 -I -B scripts/decimal_radii.py
python3 -B -m unittest tests.test_decimal_radii
python3 -I -B scripts/decimal_radii.py --lean
```
