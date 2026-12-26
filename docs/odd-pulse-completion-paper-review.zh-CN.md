# 对脉冲与平稳增长完整论文的独立复核

[English](odd-pulse-completion-paper-review.md) · **简体中文** · [专题索引](topics.zh-CN.md)

## 结论与适用范围

[完成论文](odd-pulse-completion-research-continuation.zh-CN.md) 经过数学审查。其三路脉冲组合是完备的，由此产生的二临界定理提供了在单独审查的所有宽度增长推导中所使用的精确消失前提。第 7 节中的零临界扩展在每一个定义的时间点均成立，包括时间零和时间一。将其与冻结的一临界结果及新的二临界结果结合，可证明所述共同赋值为二的界限。不存在任何阻塞的数学问题。

这是一次对书面推导和存档证据的回顾，而非一次新的有限搜索，也并非 producer/checker 程序的重新运行。先前关于两个临界证书的审查保持不变。结论涉及保留位数辅助映射中的平稳块；它们既未证明任意辅助终止，也未构造出一个新的普通利克瑞尔种子。

## 1. 穷举脉冲组合

解析前提涵盖了每一个符合条件的 N>=2^28，其根奇偶性及所有先前的边界历史。半特征审查明确通过 J-1 提供了消亡，包括终末阶段的审计；该论文并未从渐近记忆估计中推导出这一终点。

对于 L<=8004，奇数和偶数的比值对数分支是互不相交且完备的。偶数生成器由（ 3/5)^(2h)=-1 和 4^h=-1，其中 L=4h 和 h 为奇数）得出。仅使用最大公约数进行候选生成。精确阶、一个共同的全局比值对数以及正性仍需进行必要检查，包括在合数模数情况下的检查。保存的独立重构与所有已报道的计数一致： 1001 的最大公约数，626 个非平凡最大公约数， 5037 的因数出现次数， 1052 的同余候选，431 个精确阶情形，83 个奇数对数，27 个合格项，以及 202 个不同的因子素数。26 个直接窗口和中心化的 N=1781 证书覆盖了全部 27 种情形。除该例外外，全历史预算 293 低于必要的中心存活内存 439，且灭绝由 91 引起并早于 J-1=99。

保存的 奇偶 并集包含 36 个不同的模数，其中恰好有 21 个低于 24037，且最小值为 1781。任何满足条件的 N<24037 均满足 L<N/3<8012 和 L=4 对八的同余关系，因此满足 L<=8004。因此，最小主张源于完整的有序分类，而非未经支持的模数扫描。

剩余区间满足 24037 <= N<2^28 且 L>=8012。其完整的必要模运算序列包含 16775714 个成员。每一个偶数测试阶段 t<=3998 都满足 t<=P-8，因此四列见证在 J-1 之前结束。独立报告记录了两个完整见证流中每个字节的相等性、 16775697 次命中，以及完整的十七元素失败列表。局部定理及全历史预算均不要求奇根奇偶性。十六次失败违反与 30 的互素性；最后一次在模 43 下具有七阶约简，无法满足所需的反向恒等式。未通过充分性测试的样本绝不会被称为幸存者。因此，大小与阶的划分均在无间隙的情况下闭合。

## 2. 双临界增长界面

所给的消亡前提涉及的是完整的首个位置输入全集，而非选定的可达轨道。它终止于绝对的 i1+(P-3)=i2-3，早于列 i2-2 中首次可能发生的第二个位置修改。因此，无论其第二个区间如何，每一个首个位置长度为一的区间词都具有空的双重前驱语言。这一更强的断言排除了 P_(1,1)，而仅靠终端奇偶性无法实现这一排除。被冻结的长度为二的排除项仅留下 P_(0,1)，其三重前驱语言为空。

这些无限制语言在早期词等于 S 时仍能得出四边结论。这就是平稳自边填充、无损失随后恢复以及反射短源论证所必需的假设。该论文随后正确地涵盖了从宽度 2L-1 出发的所有四种可能的入口边界。其第三边界矛盾利用了进入 P_(0,1) 的每条路径的终端首进位奇偶性，以及在源宽度 2L 处的实际中心闭合 a_L=d_L。

三个保存的控制基及其完整的语言证书支持实现。它们不用于建立无界消失前提，也不用于通过采样推导全宽度定理。冻结的独立增长审查已经验证了该蕴含关系以及每一个保存的必要且有限中心的语言。

## 3. 零临界增长，包括时间零和一

取一个静态正奇数 b>=51，其无临界位点，令 L=len(S) 为其原始普通静态根数位串。区间定理适用，因为 b>5。当 q=0 时，其完整的中间分类仅包含 S，所以

    W2 -> W1 -> S implies W1=S.

每一个实际的宽度至少为 2L 的映射都提供了一条完整的必要边。在任何时间至少为二时的首次进入之前的最后两条边会违背该进入。因此，若存在进入，则其发生时间在 j=0 或 j=1。一个出发与首次恢复会违背相同的两条边结论；平稳的自边在需要时允许填充。对前驱语言没有避免条件。

对于一个宽度为 2L-1) 的源，其第一个像 Y 的宽度为 2L。从 Y 的条件性进入仅保留短源的水平一和水平二。在水平一， Y=S 和平稳自边将 Y 置于 Pre(S)。在水平二，实际的下一条边将 Y 置于 Pre(S)。两者都与普遍有限 Pre_(2L-1)(Pre(S)) 空集引理相矛盾。较小的源必须在嵌入 S 块之前跨越宽度 2L-1，同样也被排除。

现在选择任意一个定义良好的迭代点，该点位于初始宽度 n 的外部 S-深度 d>=1 中，前述段落给出了 n>=2L。在 j<=1 处剥离 S 的首次进入，明确允许 j=0。没有恢复机制确保直到所选迭代点之前的持久性，而精确的平稳填充则在整个区间内提供了实际的定义残差映射。残差从

    n'=n+j-2L<=n-(2L-1)<n.

对于 d>=2，其选定的迭代具有至少 d-1 的深度。对初始位数进行强归纳法可得

    n'>=2L+(2L-1)(d-2),
    n>=2L+(2L-1)(d-1).

d=1 情况使用已证明的位数阈值。如果所选时间是零，则 j=0 以及残差仅仅是时间零中心。如果所选时间是 one，则为 j=0 或 j=1；相同的归纳法适用，包括持续时间为零的残差轨道。空中心不会引发异常。因此，较早的非临界定理限制在 t>=2 范围内，未被应用于其声明范围之外。

## 4. 统一范围与独立可读性

平稳分类至多包含一个临界 A 点和一个临界 D 点。其 q=0,1,2 情形穷尽了附则中所有进制。 q=0 系数 2L-1 蕴含较弱的公共系数 2L-3；冻结的 q=1 和复审的 q=2 定理直接提供了该公共系数。相同的案例划分在三个映射内给出条件入口、窄宽度排除，以及不存在兼容的正平稳块增长循环。这些断言均不假设每条轨道进入 S。

对于独立阅读，最终论文在定理陈述之前定义了平稳正、v2、临界点以及 S 深度之外的区域。第 7 节明确重置其一般假设集和 L=len(S)。特别是， q=2 公式 L=ord_N(-2) 不是一个一般的 q=0 前提：当 5 整除 N 时，平稳根坐标不是一个单位，其周期可以更小。评审的最终论文纳入了这些澄清，并将区间、有限中心和填充前提联系起来。

## 5. 精确审查的来源及保存

以下的 SHA256 表将本文与所使用的数学前提及保存的证据联系起来。只读检查验证了六个审查报告和单一关键证书中跨越 77 条不同路径的 106 个源绑定，以及该证书与其验证报告之间的绑定关系。未更改或重新运行任何继承源、历史测试、原始前沿或生产者。前驱检查保留了所有 2216 直接绑定在 2201 条不同非概览路径上的情况。综合核查和集成检查器是独立的交付成果；它们的最终生成不涉及上述数学推导。

| 文件 | SHA256 |
| --- | --- |
| `docs/odd-pulse-completion-research-continuation.md` | `a5dfaf00a80f36e2b1514be619edd1a5263cb4e7458ecd79e882cb61272e2742` |
| `docs/auxiliary-stationary-rays.md` | `b979f50838b8b710d67a726af8649f0e495f04a4dc5d7e974fa650388063ec72` |
| `docs/odd-stationary-preimages.md` | `72321629faa78de141c82d49c3e061b860c00a83cd4c022fd594631cf6bc9dea` |
| `docs/odd-interval-pulses.md` | `0e38e2fe44cbe2b3535854394cbb3168b7f0a4a2daf6b5814ef1e69bd96f14c9` |
| `docs/odd-interval-centers.md` | `5bd16a2c42e441e725ada3cb71b1be78eef0e37534629c950e9d6a3318688e6e` |
| `docs/odd-single-critical-growth.md` | `24ef2d2936ea50b4e7e9d3d5ca0ade1d539d27484686640e28ce8e29e2a4fcc6` |
| `results/odd_single_critical_growth_validation.json` | `30017d59f6e9a3bd8a5ef1e5a3c785500fd7e3daf4d98ac9c5b603ec3b1d644a` |
| `docs/odd-two-critical-growth-completion.md` | `659a9ebeabda111ac899f7c3b7125549d90f0dc39fb3d37fd8b510463476b436` |
| `docs/odd-two-critical-growth-completion-review.md` | `27ab66ab69fc5f2e7a661ace8d8d9ae36039f5bed871364a113e691d901f00ed` |
| `results/odd_two_critical_growth_completion_validation.json` | `ecf2ebee5822ccdf21e8562e388454f03530191728962de2833f87c862e1ccb4` |
| `docs/odd-pulse-residual-research-continuation.md` | `0f6cbaaa9ed06a402cc1f7872588152abf9d47bea48ca886e09161b23259e842` |
| `docs/odd-pulse-adaptive-memory-half-character.md` | `13c0ee37de797a41323a313884554f2310695aad848a404cd0609202b45401f0` |
| `docs/odd-pulse-budget-memory-review-half.md` | `e4c4528fefc98d5f75e3a5540cf5840e22d6adca8fcfd008f1dee8093c5a235e` |
| `results/odd-pulse-budget-memory-review-half.json` | `61771af4165098feca6044b72eccec5d272f3b5ae2f68c46729c58e5cdc54032` |
| `docs/odd-pulse-residual-arithmetic.md` | `81b0d3c0b43ee4b69565f615265931f1883623f56569fafe3d94b708cd28c6cc` |
| `docs/odd-pulse-residual-arithmetic-review.md` | `eee646a1d58507768eb83a558487ccf5d0756bb838fe42d3fb382829f1cddf67` |
| `results/odd_pulse_residual_arithmetic_independent_review.json` | `f29b2a28e046bedc02558dbc2deaafca1a8281500b87b7c4e57432c8972a8722` |
| `docs/odd-pulse-residual-arithmetic-bridge-review.md` | `7320c878b4997f82e55bbdc8eaa77b275c93867b759ab1e42cab8ed633ded365` |
| `results/odd-pulse-residual-arithmetic-bridge-review.json` | `3e258f5cb783601b1da7bb69ad637e3ec517596e983c8268c8cf55094877d583` |
| `docs/odd-pulse-finite-arithmetic-even-orders.md` | `dfaac032c0c5631f71813a72f382faffb13930d5b2a697941f2586f6c92cfcea` |
| `docs/odd-pulse-finite-arithmetic-even-orders-review.md` | `e62c8ff5c3d2ae0098a15244892157c9e2b8275e74f74211972872e6edc5d566` |
| `results/odd_pulse_finite_arithmetic_even_orders.json` | `f504df8eec45709691d916bf81e2c8764b9e2a98d72ceb5df865551d85040d88` |
| `results/odd_pulse_finite_arithmetic_even_orders_independent_review.json` | `55c6af6e0c7b601613d30b33159322fbdbdf95affceff15f676dfda2f7f5f3f3` |
| `docs/odd-pulse-finite-cover-scan.md` | `28cd0e2d6d6861f789468fccbb51807fb7bcb88cfc2ffd457be57b8724905d78` |
| `results/odd-pulse-finite-cover-scan.json` | `a86d622c4d0e08dfcdcb15fc91531c4fe44e13f7fd781c36023276fbb70b577a` |
| `docs/odd-pulse-finite-cover-review.md` | `d945128c2c41e52f6057f7ea17378cb66c3c2629239efe6fad5d6de0889967ba` |
| `results/odd-pulse-finite-cover-review.json` | `844988ec1d35c74382c50dbae8512149f44d7b3624758561340332c7f1d88700` |
| `results/odd-pulse-finite-cover-phases.u16.gz` | `802397131369ed3a0942a84bab775e58b669e87c04ccc449be73741f351559da` |
| `results/residual_pulse_checkpoint_verification.json` | `b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84` |
