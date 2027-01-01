# LychrelF topic index

**English** · [简体中文](topics.zh-CN.md) · [Research guide](README.md) · [Results and proofs](results.md)

Browse 764 derivations, research notes, independent reviews and proof appendices in 23 topics. The two titles in each row open the English and Simplified Chinese editions of the same article.

Start with [seven questions that grew out of the search](related-research.md) or browse the [selected notes](research-notes.md) by method. The [research history](research-history.md) preserves the conclusions at each checkpoint. Use the [base index](bases.md) for proved examples.

Codex and a locally run Qwen3-4B-Instruct-2507-FP8 assisted with the translations. We checked the formulas, code and links against the originals. Consult the English texts and the corresponding proof files for precise hypotheses and scope. Some originals must retain their archived checksums. Their Chinese editions are linked here.

## Browse by topic

1. [Research notes and historical summaries](#topic-1--research-notes-and-historical-summaries) (2)
2. [Lean, reference examples and earlier work](#topic-2--lean-reference-examples-and-earlier-work) (5)
3. [Verification appendices](#topic-3--verification-appendices) (87)
4. [Concrete seeds and families by base](#topic-4--concrete-seeds-and-families-by-base) (38)
5. [Inverse paths and powers of two](#topic-5--inverse-paths-and-powers-of-two) (44)
6. [Tensor ranks and entropy](#topic-6--tensor-ranks-and-entropy) (12)
7. [Periodic words, growth and period bounds](#topic-7--periodic-words-growth-and-period-bounds) (101)
8. [One growing run and overflow schedules](#topic-8--one-growing-run-and-overflow-schedules) (22)
9. [Symbolic families and carry equations](#topic-9--symbolic-families-and-carry-equations) (17)
10. [Core words, coding and return graphs](#topic-10--core-words-coding-and-return-graphs) (36)
11. [Outer digits, centers and compatibility](#topic-11--outer-digits-centers-and-compatibility) (47)
12. [Base 122](#topic-12--base-122) (18)
13. [Binary trajectories and waiting times](#topic-13--binary-trajectories-and-waiting-times) (44)
14. [Base four and joint core conditions](#topic-14--base-four-and-joint-core-conditions) (24)
15. [Dyadic arguments and suffixes](#topic-15--dyadic-arguments-and-suffixes) (24)
16. [Plateaus, buffers and absorption](#topic-16--plateaus-buffers-and-absorption) (16)
17. [Auxiliary maps and stationary carries](#topic-17--auxiliary-maps-and-stationary-carries) (31)
18. [Critical prefixes and ancestry](#topic-18--critical-prefixes-and-ancestry) (28)
19. [Valuation three and finite centers](#topic-19--valuation-three-and-finite-centers) (46)
20. [Higher valuations and odd bases](#topic-20--higher-valuations-and-odd-bases) (26)
21. [Pulse memory, roots and contacts](#topic-21--pulse-memory-roots-and-contacts) (32)
22. [Character sums, conductors and orbits](#topic-22--character-sums-conductors-and-orbits) (34)
23. [Pulse extinction and finite covers](#topic-23--pulse-extinction-and-finite-covers) (30)

## Topic 1 · Research notes and historical summaries

| English | 简体中文 |
|---|---|
| [Research history](research-history.md) | [研究历程](research-history.zh-CN.md) |
| [Selected research notes](research-notes.md) | [研究笔记选编](research-notes.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 2 · Lean, reference examples and earlier work

| English | 简体中文 |
|---|---|
| [Machine-checked examples in 209 bases](catalogue-lean.md) | [209 个进制中经机器核验的实例](catalogue-lean.zh-CN.md) |
| [Formal checks for ordinary reverse-and-add](formal-suite.md) | [普通反转相加的形式化核验](formal-suite.zh-CN.md) |
| [Mutations of the published base-11 and base-17 families](known-family-mutations.md) | [已发表的 11 和 17 进制数族的变体](known-family-mutations.zh-CN.md) |
| [Reference proofs and reproduced constructions](reference-proofs.md) | [参考证明与复现的构造](reference-proofs.zh-CN.md) |
| [Ordinary Lychrel numbers in bases three and six](release-evidence.md) | [三进制和六进制中的普通利克瑞尔数](release-evidence.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 3 · Verification appendices

| English | 简体中文 |
|---|---|
| [How often can a decimal orbit hit a palindrome?](decimal-window.md) | [十进制轨道中，回文能出现多频繁？](decimal-window.zh-CN.md) |
| [A strict improvement in decimal palindrome frequency](decimal-frequency.md) | [十进制回文频率严格低于十一分之一](decimal-frequency.zh-CN.md) |
| [Which decimal palindrome records can occur?](decimal-language.md) | [十进制回文能在哪些时刻出现？](decimal-language.zh-CN.md) |
| [The first ten million additions from 196 and 701 forced steps](decimal-orbit.md) | [196 的前一千万次反转相加及随后必然无回文的 701 步](decimal-orbit.zh-CN.md) |
| [Two ways to propagate decimal carries four columns at a time](decimal-bytes.md) | [一次处理四列的两种十进制进位算法](decimal-bytes.zh-CN.md) |
| [An arbitrary middle with 100,733,730 palindrome-free additions](decimal-guard.md) | [中部任意，前 100,733,730 步没有回文](decimal-guard.zh-CN.md) |
| [How 75 sums rule out palindromes for 353 additions](decimal-reach.md) | [用 75 对数位和排除随后 353 步的回文](decimal-reach.zh-CN.md) |
| [From 100 million additions to a certificate with 104 sums](decimal-chain.md) | [从一亿步到只需 104 对数位和的证书](decimal-chain.zh-CN.md) |
| [Removing false palindrome times by looking back](decimal-refine.md) | [从可疑回文倒推，排除误报](decimal-refine.zh-CN.md) |
| [When do outer sums recover every possible palindrome time?](decimal-horizon.md) | [只看两端的和，何时能精确恢复回文时刻？](decimal-horizon.zh-CN.md) |
| [The exact zero buffer for 196 through 139 additions](decimal-padded.md) | [196 两侧各补多少个零才能保证前 139 步不出现回文](decimal-padded.zh-CN.md) |
| [All third preimages of two copies of 7436](decimal-pell.md) | [两份 7436 的全部三步前像](decimal-pell.zh-CN.md) |
| [Replacing zeros while preserving the orbit after three additions](decimal-pell-lift.md) | [替换补零而保持第三步以后的轨道](decimal-pell-lift.zh-CN.md) |
| [Exponentially many inputs meet two copies of 196 after nine additions](decimal-nine.md) | [九步后与两份 196 汇合的起点有指数多个](decimal-nine.zh-CN.md) |
| [A nine-step construction for every middle length](decimal-nine-open.md) | [覆盖所有中段长度的九步构造](decimal-nine-open.zh-CN.md) |
| [How long do the first four opposite sums rule out a palindrome?](decimal-delay.md) | [只看最外四对数位和，能排除多少步的回文？](decimal-delay.zh-CN.md) |
| [Five decimal pairs can rule out the first 29 additions](decimal-quints.md) | [十进制最外五对可以排除前 29 步的回文](decimal-quints.zh-CN.md) |
| [Six decimal pairs can exclude the first 38 additions](decimal-six.md) | [十进制最外六对可以排除前 38 步的回文](decimal-six.zh-CN.md) |
| [Seven decimal pairs can exclude exactly 46 additions](decimal-seven-pairs.md) | [十进制最外七对最多能保证前 46 步没有回文](decimal-seven-pairs.zh-CN.md) |
| [First palindromes on step 47 at every width from 61 onward](decimal-separated.md) | [从 61 位起每个位数都有第 47 步首次出现回文的起点](decimal-separated.zh-CN.md) |
| [A false palindrome at step seven can be arbitrarily early](decimal-gap.md) | [第七步的回文误报可以任意早](decimal-gap.zh-CN.md) |
| [Counting decimal blocks that preserve the step-seven error](decimal-gap-blocks.md) | [保留第七步误报的十进制数字块有多少](decimal-gap-blocks.zh-CN.md) |
| [A longer wait for random decimal inputs](decimal-typical.md) | [随机十进制整数首次回文时间的下界](decimal-typical.zh-CN.md) |
| [A logarithmic lower bound with coefficient four for decimal waiting times](decimal-samples.md) | [随机十进制整数的首次回文时间下界提高到四倍对数](decimal-samples.zh-CN.md) |
| [How many different decimal parents can have parents of their own?](decimal-ancestry.md) | [十进制中，同一整数的多少个前驱还能再向前追溯？](decimal-ancestry.zh-CN.md) |
| [Many roots merge in one step at every large decimal scale](decimal-roots.md) | [十进制每个足够大的尺度都有大批根一步合流](decimal-roots.zh-CN.md) |
| [A stronger exponent for one-step mergers into any decimal orbit](decimal-crowds.md) | [十进制任意轨道的一步合流下界，指数提高到 11/21](decimal-crowds.zh-CN.md) |
| [A three-fifths exponent for one-step mergers into every decimal orbit](decimal-surge.md) | [十进制任意轨道的一步合流下界，指数提高到 3/5](decimal-surge.zh-CN.md) |
| [A five-eighths exponent for roots joining any decimal orbit](decimal-renewal.md) | [任意十进制轨道的一步合流下界，指数提高到 5/8](decimal-renewal.zh-CN.md) |
| [A twelve-nineteenths exponent for roots entering any decimal orbit](decimal-radii.md) | [任意十进制轨道的一步合流下界，指数提高到 12/19](decimal-radii.zh-CN.md) |
| [How the lifetime of a decimal run gives an exponent of 25/39](decimal-lifespan.md) | [利用数位段的存活时间，把十进制一步合流指数提高到 25/39](decimal-lifespan.zh-CN.md) |
| [How many decimal roots can join by a given time?](decimal-envelope.md) | [给定时间内能有多少个十进制根汇入同一轨道？](decimal-envelope.zh-CN.md) |
| [Which decimal middles exclude every predecessor?](decimal-obstruction.md) | [哪些十进制中段能排除一切前驱](decimal-obstruction.zh-CN.md) |
| [How many roots share the next term of 196?](decimal-middle-roots.md) | [有多少个无前驱起点与 196 的轨道一步汇合](decimal-middle-roots.zh-CN.md) |
| [Most parents of a decimal integer with many parents are roots](decimal-proportion.md) | [十进制整数的前驱越多，其中无前驱的比例越接近一](decimal-proportion.zh-CN.md) |
| [Root counts for the nine-step merger and for any prescribed future](decimal-moment.md) | [九步汇合族及任意给定后续条件下的根数](decimal-moment.zh-CN.md) |
| [From a 62 million checkpoint to smaller starting widths](decimal-bridge.md) | [从第 6,200 万步接入长程计算，降低起始位数](decimal-bridge.zh-CN.md) |
| [The first 200 million additions from 196](decimal-checkpoint.md) | [196 的前两亿步](decimal-checkpoint.zh-CN.md) |
| [Exactly when almost all starts must have no predecessor](decimal-threshold.md) | [起点族多大才能保证几乎全是无前驱数](decimal-threshold.zh-CN.md) |
| [Nine observations determine a decimal orbit from step two](decimal-strip.md) | [九次观测确定十进制轨道从第二步起的所有项](decimal-strip.zh-CN.md) |
| [Exact sizes of decimal classes with the same carry observations](decimal-grid.md) | [十进制进位观测相同的整数有多少](decimal-grid.zh-CN.md) |
| [How many decimal starts can merge in two steps?](decimal-keys.md) | [十进制下两步最多能汇合多少个起点？](decimal-keys.zh-CN.md) |
| [All two-step sources at two points on the orbit of 196](decimal-lineage.md) | [196 轨道上两个目标的全部两步前驱](decimal-lineage.zh-CN.md) |
| [Six-step windows characterize a complete decimal orbit](decimal-panel.md) | [用六步窗口刻画完整的十进制轨道](decimal-panel.zh-CN.md) |
| [Nine width changes determine the outer digit sum](decimal-gauge.md) | [九次增位观测确定首尾数字和](decimal-gauge.zh-CN.md) |
| [What ten width changes say about the first palindrome test](decimal-outlook.md) | [十次增位观测能否排除第一步回文](decimal-outlook.zh-CN.md) |
| [The sharp 29-step threshold for a growing decimal palindrome](decimal-dawn.md) | [十进制增位回文的精确门槛是第 29 步](decimal-dawn.zh-CN.md) |
| [Gaps between growing decimal palindromes](decimal-growing.md) | [十进制增位回文之间的间隔](decimal-growing.zh-CN.md) |
| [Which short periods survive 41 decimal additions?](decimal-short-period.md) | [十进制的增位记录经过 41 步还可能有哪些短周期？](decimal-short-period.zh-CN.md) |
| [Every finite growth record has a palindrome-free realization](decimal-echo.md) | [每种有限增位记录都能由全程无回文的轨道段实现](decimal-echo.zh-CN.md) |
| [Long spatial periods recur on every orbit in bases at least three](decimal-spatial.md) | [三进制及以上的每条轨道都会反复出现长空间周期](decimal-spatial.zh-CN.md) |
| [When finite carry records give one infinite decimal orbit](decimal-extension.md) | [有限进位记录何时能给出同一条无限十进制轨道](decimal-extension.zh-CN.md) |
| [Integer gluing for arbitrary histories of 53-step blocks](decimal-projection.md) | [任意多段 53 步记录的整数拼接判据](decimal-projection.zh-CN.md) |
| [Synthetic arithmetic cohomology of a decimal carry system](decimal-synthetic.md) | [十进制进位系统的合成算术上同调](decimal-synthetic.zh-CN.md) |
| [A fixed neutral cut determines its own future](decimal-lock.md) | [固定中性切口怎样决定自己的未来](decimal-lock.zh-CN.md) |
| [A short decimal carry pattern forces a sum of nine](decimal-reset.md) | [一段短进位记录如何迫使配对和变成九](decimal-reset.zh-CN.md) |
| [Seventeen readings recover a decimal digit sum](decimal-seventeen.md) | [十七次读数确定一对十进制数字的和](decimal-seventeen.zh-CN.md) |
| [A column test can cross the end of a decimal integer](decimal-padding.md) | [逐列检验可以越过十进制整数的末端](decimal-padding.zh-CN.md) |
| [Counting carry records that keep a digit sum away from nine](decimal-entropy.md) | [数一数能让数位和避开九的进位串](decimal-entropy.zh-CN.md) |
| [Reading a decimal carry record on a circle](decimal-coding.md) | [把十进制进位记录读成圆周上的点](decimal-coding.zh-CN.md) |
| [Seven columns separate decimal carry records](decimal-collision.md) | [七列恰能区分十进制进位记录](decimal-collision.zh-CN.md) |
| [The last active step of a decimal carry record](decimal-forcing.md) | [十进制进位记录能避开九到哪一步](decimal-forcing.zh-CN.md) |
| [One free carry bit, three different outcomes](decimal-switch.md) | [一个自由进位，三种不同结局](decimal-switch.zh-CN.md) |
| [Reading the phase from the high carry on flat steps](decimal-alignment.md) | [从未增位时的高位进位读出相位](decimal-alignment.zh-CN.md) |
| [Sixty-eight low carries determine the growth phase](decimal-timing.md) | [六十八次低位进位确定增位相位](decimal-timing.zh-CN.md) |
| [Exactly how many neutral histories a congruence can miss](decimal-hidden.md) | [同余检查会把多少条中性记录混在一起](decimal-hidden.zh-CN.md) |
| [Real decimal inputs that separate old and new carry tests](decimal-packed.md) | [真实十进制整数如何区分新旧进位检查](decimal-packed.zh-CN.md) |
| [The exact number of non-root parents at a fixed decimal width](decimal-parents.md) | [固定十进制目标位数时非根前驱数的精确上限](decimal-parents.zh-CN.md) |
| [Base four, seed 290, through 4,194,304 additions](verified/appendix-290/README.md) | [四进制起点 290 的 4194304 步核验](verified/appendix-290/README.zh-CN.md) |
| [Exact matrix ranks for a marked closed walk](verified/appendix-atg/README.md) | [带标记闭游走的精确矩阵秩](verified/appendix-atg/README.zh-CN.md) |
| [Counting the difference between the two conventions at any cutoff](verified/appendix-conventions/README.md) | [任意截断上限下两种定义的计数差](verified/appendix-conventions/README.zh-CN.md) |
| [Decimal returns with fixed ends](verified/appendix-decimal/README.md) | [固定首尾的十进制返回](verified/appendix-decimal/README.zh-CN.md) |
| [Decimal visit bounds by adaptive prefixes](verified/appendix-density/README.md) | [用自适应前缀估计十进制回文出现次数的上界](verified/appendix-density/README.zh-CN.md) |
| [Forced schedules at the early decimal records](verified/appendix-early/README.md) | [十进制早期纪录所要求的时序](verified/appendix-early/README.zh-CN.md) |
| [All the decimal records with twelve visits in the first 53 steps](verified/appendix-equality/README.md) | [前 53 步中出现 12 次回文的全部十进制纪录](verified/appendix-equality/README.zh-CN.md) |
| [The twelfth decimal record, with all certificate hypotheses discharged](verified/appendix-exact/README.md) | [第十二项十进制纪录及证书全部前提的证明](verified/appendix-exact/README.zh-CN.md) |
| [Exclusions for a single growing constant run](verified/appendix-frontier/README.md) | [单个常值段增长模型的排除结果](verified/appendix-frontier/README.zh-CN.md) |
| [A test for a palindromic sum in every base](verified/appendix-hit/README.md) | [任意进制下一步得到回文和的判据](verified/appendix-hit/README.zh-CN.md) |
| [Replicating a finite trace at a prescribed width](verified/appendix-lift/README.md) | [在指定位数复现有限轨道](verified/appendix-lift/README.zh-CN.md) |
| [Which inputs attain the first twelve decimal records?](verified/appendix-middle/README.md) | [哪些起点达到前十二项十进制纪录](verified/appendix-middle/README.zh-CN.md) |
| [Growth and visits on every decimal orbit](verified/appendix-orbit/README.md) | [每条十进制轨道的位数增长与回文出现次数](verified/appendix-orbit/README.zh-CN.md) |
| [Digit order and the tensor of record inputs](verified/appendix-paired/README.md) | [数位顺序与纪录起点的张量](verified/appendix-paired/README.zh-CN.md) |
| [Earliest possible times of the first twelve decimal visits](verified/appendix-peaks/README.md) | [十进制前十二次回文出现的最早时刻](verified/appendix-peaks/README.zh-CN.md) |
| [A uniform upper bound of one seventh on decimal visit density](verified/appendix-seventh/README.md) | [十进制回文出现密度的统一上界 1/7](verified/appendix-seventh/README.zh-CN.md) |
| [Strict digit growth in the single-run model](verified/appendix-strict/README.md) | [单段增长模型中位数的严格增长](verified/appendix-strict/README.zh-CN.md) |
| [A spatial proof of the 10001 pattern](verified/appendix-strip/README.md) | [对 10001 模式的空间证明](verified/appendix-strip/README.zh-CN.md) |
| [The first seven offsets after a binary scale](verified/appendix-window/README.md) | [二进尺度之后的前七个偏移量](verified/appendix-window/README.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 4 · Concrete seeds and families by base

| English | 简体中文 |
|---|---|
| [A Lychrel number in base five](quinary.md) | [一个五进制利克瑞尔数](quinary.zh-CN.md) |
| [Counting base-five trajectories that never meet](quinary-orbits.md) | [五进制中永不相遇的轨道有多少条](quinary-orbits.zh-CN.md) |
| [How many base-five starts merge in one addition?](quinary-fibers.md) | [五进制中有多少个起点会在第一步汇合？](quinary-fibers.zh-CN.md) |
| [The full ancestry of a 1,598-digit quinary target](quinary-basin.md) | [一个 1,598 位五进制目标的全部祖先](quinary-basin.zh-CN.md) |
| [Quinary roots and first images at every length](quinary-mass.md) | [五进制每个位数的无前驱起点与一步像](quinary-mass.zh-CN.md) |
| [Palindromic Lychrel numbers in base five](quinary-palindromes.md) | [五进制利克瑞尔数的起点可以是回文](quinary-palindromes.zh-CN.md) |
| [Counting disjoint Lychrel trajectories in base nine](nine-word.md) | [九进制下互不相交的利克瑞尔轨道计数](nine-word.zh-CN.md) |
| [From one paired return to exponentially many disjoint trajectories](switch-codes.md) | [从一次成对返回构造指数多条互不相交的轨道](switch-codes.zh-CN.md) |
| [Mixing centers of different lengths](mixed-centers.md) | [混用不同长度的中心](mixed-centers.zh-CN.md) |
| [Pairwise separation and counting of the base-1286 mixed core families](base1286-mixed-tail-separation.md) | [1286 进制混合核心族的两两分离与计数](base1286-mixed-tail-separation.zh-CN.md) |
| [A certified infinite shell family in base 1286](base1286-shell-family.md) | [1286 进制中经验证的无穷外壳族](base1286-shell-family.zh-CN.md) |
| [Four two-parameter Lychrel families in base thirteen](base13-one-run.md) | [十三进制的四个双参数利克瑞尔数族](base13-one-run.zh-CN.md) |
| [Ordinary base-146 Lychrel numbers from the asymmetric core context](base146-context-shell-families.md) | [从非对称核心及其两侧数位构造 146 进制利克瑞尔数](base146-context-shell-families.zh-CN.md) |
| [Independent conceptual review of the base-146 three-symbol codec](base146-core-codec-review.md) | [对 146 进制三符号编解码方法的独立复核](base146-core-codec-review.zh-CN.md) |
| [A complete three-symbol literal codec in base 146](base146-core-codec.md) | [146 进制完整的三符号数位串编解码方法](base146-core-codec.zh-CN.md) |
| [A binary language of ordinary Lychrel numbers in base 197](base197-one-run.md) | [197 进制利克瑞尔数的二元编码语言](base197-one-run.zh-CN.md) |
| [A nonconstant three-digit return in base 197](triple-197.md) | [197 进制中真正的三位块回归](triple-197.zh-CN.md) |
| [Eight bases with six- or eight-step returns](short-cycles.md) | [八个进制的六步或八步回归](short-cycles.zh-CN.md) |
| [Shortest returns in bases 1446, 1794 and 3702](center-powers.md) | [1446、1794 和 3702 进制的最短回归](center-powers.zh-CN.md) |
| [Disjoint eight-step pairs in bases 1045 and 2889](eight-examples.md) | [1045 与 2889 进制中互不相交的八步轨道对](eight-examples.zh-CN.md) |
| [Two disjoint trajectories in base 5954 from 6,155 digits](deep-centers.md) | [5954 进制从 6155 位起的两条不相交轨道](deep-centers.zh-CN.md) |
| [Base 17666 and four disjoint trajectories in base 5954](center-branches.md) | [17666 进制实例与 5954 进制的四条不相交轨道](center-branches.zh-CN.md) |
| [Six more bases with an eight-step return](broad-centers.md) | [再有六个进制得到八步回归](broad-centers.zh-CN.md) |
| [The complete base-26 language of exact returning cores](base26-complete-core-language.md) | [26 进制中精确返回核心的完整语言](base26-complete-core-language.zh-CN.md) |
| [The base-26 core map and its outer carry constraints](base26-core-analysis.md) | [26 进制核心映射及其外围进位约束](base26-core-analysis.zh-CN.md) |
| [Repeatable base-26 core loops with an independent core parameter](base26-core-loops.md) | [26 进制中带独立核心参数的可重复核心环](base26-core-loops.zh-CN.md) |
| [Base-26 recurrent exterior constraints and an exact center reduction](base26-recurrent-centers.md) | [26 进制中常返外围的约束与中心问题的精确化简](base26-recurrent-centers.zh-CN.md) |
| [All-index exclusion for the unresolved base-27026 self-loop](base27026-self-loop.md) | [27026 进制未决自环在所有下标上的排除](base27026-self-loop.zh-CN.md) |
| [Carry structure of the base-2906 core](base2906-carry-structure.md) | [2906 进制核心的进位结构](base2906-carry-structure.zh-CN.md) |
| [Independent review of the base-2906 family and bounded SMT encoding](base2906-independent-review.md) | [对 2906 进制构造和有界 SMT 编码的独立复核](base2906-independent-review.zh-CN.md) |
| [A certified base-2906 family from variable-base digit constraints](base2906-smt-family.md) | [由可变进制数位约束验证的 2906 进制构造](base2906-smt-family.zh-CN.md) |
| [An ordinary Lychrel family in base 4073906](base4073906-shell-family.md) | [4073906 进制的一族利克瑞尔数](base4073906-shell-family.zh-CN.md) |
| [Independent review of the ordinary base-4073906 Lychrel family](base4073906-shell-review.md) | [对 4073906 进制利克瑞尔数族的独立复核](base4073906-shell-review.zh-CN.md) |
| [Exact exclusion of positive repetitions of the base-51326 terminal self-loop](base51326-self-loop.md) | [51326 进制终止自环不能重复正整数次的证明](base51326-self-loop.zh-CN.md) |
| [Arbitrary coded orbits in base six](base6-orbits.md) | [六进制中的任意编码轨道](base6-orbits.zh-CN.md) |
| [Six additional certified shell families](discovered-shell-families.md) | [另外六族经验证的外壳构造](discovered-shell-families.zh-CN.md) |
| [Complete four-phase shell families in bases 50, 98, and 146](extended-base-shell-families.md) | [50、98 和 146 进制中完整的四阶段外壳族](extended-base-shell-families.zh-CN.md) |
| [Two hundred bases with ordinary Lychrel families](ordinary-one-run-families.md) | [有普通利克瑞尔数族的 200 个进制](ordinary-one-run-families.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 5 · Inverse paths and powers of two

| English | 简体中文 |
|---|---|
| [Lychrel numbers with no predecessor](root-images.md) | [没有前驱的利克瑞尔数](root-images.zh-CN.md) |
| [Depth-one Lychrel targets in 210 bases](alternating-roots.md) | [210 个进制中的深度一利克瑞尔目标](alternating-roots.zh-CN.md) |
| [Which integers can reverse-and-add produce?](two-widths.md) | [哪些整数能由反转相加得到？](two-widths.zh-CN.md) |
| [When does one addition produce a palindrome?](pal-landings.md) | [一次反转相加何时得到回文？](pal-landings.zh-CN.md) |
| [How many consecutive terms can be palindromes?](pal-chains.md) | [连续多少项可以都是回文？](pal-chains.zh-CN.md) |
| [Four binary palindromes two additions apart](pal-spacing.md) | [二进制隔一步最多连续四个回文](pal-spacing.zh-CN.md) |
| [Exact radix shifts and Lychrel targets with two input widths](radix-shift.md) | [精确移位与有两种前驱位数的利克瑞尔目标](radix-shift.zh-CN.md) |
| [Moving cuts in every power-of-two base](power-cuts.md) | [任意二次幂进制中的分段演化](power-cuts.zh-CN.md) |
| [When do two moving-cut trajectories first meet?](cut-meetings.md) | [两条分段轨道何时首次会合？](cut-meetings.zh-CN.md) |
| [Counting moving-cut seeds, intermediate values and disjoint trajectories](cut-counts.md) | [分段起点、各步数值与互不相交轨道的计数](cut-counts.zh-CN.md) |
| [Binary palindromes that gain three trailing zeros in three additions](triple-pal.md) | [三步后恰好追加三个零的二进制回文](triple-pal.zh-CN.md) |
| [One exact shift certifies a strict Lychrel number](shift-certificate.md) | [一次精确补零即可证明严格利克瑞尔性质](shift-certificate.zh-CN.md) |
| [When can two successive shifts have different delays?](shift-rigidity.md) | [两次连续补零的间隔何时可以不同？](shift-rigidity.zh-CN.md) |
| [The first possible palindrome after a one-step shift](one-shift.md) | [一步补零后，最早何时出现回文？](one-shift.zh-CN.md) |
| [How long the doubling formula lasts](shift-duration.md) | [倍数公式能维持多少步？](shift-duration.zh-CN.md) |
| [All one-digit shifts in Mersenne bases](mersenne-shifts.md) | [梅森进制的全部单零移位](mersenne-shifts.zh-CN.md) |
| [Which shifts start at a palindrome?](pal-shift.md) | [哪些补零轨道从回文出发？](pal-shift.zh-CN.md) |
| [Palindromes on the way to a one-digit shift](shift-visits.md) | [补零之前的回文时刻](shift-visits.zh-CN.md) |
| [Arbitrarily many consecutive palindromes before a shift](visit-chain.md) | [补零前的连续回文可以任意长](visit-chain.zh-CN.md) |
| [Checking every width for intermediate palindromes](visit-search.md) | [如何穷尽补零前的全部回文时刻](visit-search.zh-CN.md) |
| [Recovering an unknown base from the carries](carry-inversion.md) | [从进位记录反推出未知进制](carry-inversion.zh-CN.md) |
| [How short can a shift be?](short-shifts.md) | [移位起点最短可以有几位？](short-shifts.zh-CN.md) |
| [Every delay at every width from seven onward](nonzero-shifts.md) | [从七位起每个长度都能实现任意步数](nonzero-shifts.zh-CN.md) |
| [An all-base census of short shifts](carry-census.md) | [短移位的全进制枚举](carry-census.zh-CN.md) |
| [All shifts in three families of bases](shift-languages.md) | [三族进制的全部定步补零解](shift-languages.zh-CN.md) |
| [Fibonacci counts and sharp ranks for the three shift families](shift-rank.md) | [三族补零解的斐波那契计数与精确秩](shift-rank.zh-CN.md) |
| [Symmetric packets preserve every palindrome time before a shift](complement-packets.md) | [对称拼接保留移位前的每个回文时刻](complement-packets.zh-CN.md) |
| [One equality that proves an orbit avoids palindromes](slow-returns.md) | [用一个等式证明整条轨道避开回文](slow-returns.zh-CN.md) |
| [Counting all two-round certificates in every power-of-two base](slow-graph.md) | [二的幂次进制中所有两轮证书的计数](slow-graph.zh-CN.md) |
| [Why one graph works for all powers of two beyond binary](slow-bits.md) | [四进制的计数图为什么适用于更高的二次幂进制](slow-bits.zh-CN.md) |
| [The least affine return index is invariant along samples](slow-periods.md) | [仿射回归的最小指标在轮首保持不变](slow-periods.zh-CN.md) |
| [Seven affine tests give exactly the same starts](slow-rings.md) | [七档仿射回归判据给出完全相同的起点](slow-rings.zh-CN.md) |
| [Complete ancestor counts in power-of-two bases](power-roots.md) | [二次幂进制中的完整祖先计数](power-roots.zh-CN.md) |
| [Counts of ancestors and of clear incoming paths](ancestor-counts.md) | [前驱总数与无回文进入路径的计数](ancestor-counts.zh-CN.md) |
| [First palindromes on the way to the seven-digit target](entrance-times.md) | [进入七位目标的路径上首次出现的回文](entrance-times.zh-CN.md) |
| [When does the entire inverse orbit avoid palindromes?](even-entrance.md) | [整条反向轨道何时避开回文](even-entrance.zh-CN.md) |
| [A doubling coordinate for five-digit ancestors](five-chains.md) | [五位前驱的倍增坐标](five-chains.zh-CN.md) |
| [Base-five critical growth: a delayed stripping obstruction](five-critical-growth.md) | [五进制临界增长中的延迟剥离障碍](five-critical-growth.zh-CN.md) |
| [Three- and four-digit ancestors characterize Mersenne bases](mersenne-ancestors.md) | [用三位与四位前驱刻画梅森进制](mersenne-ancestors.zh-CN.md) |
| [Complete finite reverse trees for particular ordinary targets](ordinary-ancestry.md) | [特定普通目标的完整有限反向树](ordinary-ancestry.zh-CN.md) |
| [An exact entrance and its full inverse orbit in every power-of-two base](power-entrance.md) | [各个 2 的幂进制中的精确入口及其完整反向轨道](power-entrance.zh-CN.md) |
| [An explicit infinite family in every power-of-two base](power-of-two-family.md) | [每个 2 的幂进制中的显式无穷族](power-of-two-family.zh-CN.md) |
| [A binomial tree for inverse steps in power-of-two bases](power-of-two-preimages.md) | [用二项树描述 2 的幂进制中的逆向步骤](power-of-two-preimages.zh-CN.md) |
| [Six-digit ancestors in every base](six-ancestors.md) | [任意进制中的六位前驱](six-ancestors.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 6 · Tensor ranks and entropy

| English | 简体中文 |
|---|---|
| [Memory needed to detect a palindrome within a time limit](guarded-comparison.md) | [在时限内检测回文，需要多少内存？](guarded-comparison.zh-CN.md) |
| [How many zeros keep two copies in step?](copy-budget.md) | [两端的副本保持同步需要多少个零？](copy-budget.zh-CN.md) |
| [Copying the full orbit of 196 through ten million steps](decimal-copy.md) | [完整复制 196 的一千万步轨道](decimal-copy.zh-CN.md) |
| [Can a finite automaton recognize Lychrel numbers?](lychrel-intersection.md) | [有限自动机能识别利克瑞尔数吗？](lychrel-intersection.zh-CN.md) |
| [Arithmetic tensor geometry of a family of ordinary Lychrel seeds](atg-carry-cuts.md) | [一族利克瑞尔数起点的算术张量几何](atg-carry-cuts.zh-CN.md) |
| [Entropy of a typical carry cut in the digit-pair alphabet](atg-digit-entropy.md) | [数位对字母表下典型进位切分的熵](atg-digit-entropy.zh-CN.md) |
| [The cost of approximating the full carry table](atg-entropy.md) | [近似完整进位表的代价](atg-entropy.zh-CN.md) |
| [An exact and approximate rank separation for five-digit ancestors](entrance-tensor.md) | [五位前驱的精确秩与近似秩分离](entrance-tensor.zh-CN.md) |
| [Approximation of literal orbit membership](orbit-entropy.md) | [近似判定给定数位串是否属于轨道](orbit-entropy.zh-CN.md) |
| [Exact arithmetic tensor geometry for the literal orbit codes](orbit-tensor.md) | [具体轨道编码的精确算术张量几何](orbit-tensor.zh-CN.md) |
| [All ten balanced cuts of the six-digit ancestor tensor](six-cuts.md) | [六位前驱张量的全部十种平衡切分](six-cuts.zh-CN.md) |
| [Two digit orders for the decimal shift tensor](tenfold-rank.md) | [十进制补零张量的两种数位顺序](tenfold-rank.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 7 · Periodic words, growth and period bounds

| English | 简体中文 |
|---|---|
| [Least bases for a return with any number of growing blocks](word-returns.md) | [任意多个数块同时增长时，返回所需的最小进制](word-returns.zh-CN.md) |
| [Six-step returns in exactly 16 bases through 100,001](six-returns.md) | [到 100001 进制为止，恰好 16 个进制有六步回归](six-returns.zh-CN.md) |
| [Four-step returns in 289 bases through 250,001](four-survey.md) | [到 250001 进制为止，恰好 289 个进制有四步返回](four-survey.zh-CN.md) |
| [Four-step returns in 419 bases through 500,001](four-extension.md) | [到 500001 进制为止，恰好 419 个进制有四步返回](four-extension.zh-CN.md) |
| [Four-step returns in 595 of the first million bases](four-million.md) | [前一百万个进制中有 595 个存在四步返回](four-million.zh-CN.md) |
| [Reversing packed digits in the Lean kernel](packed-digits.md) | [在 Lean 内核中反转打包数位](packed-digits.zh-CN.md) |
| [Which bases allow a three-digit interior in six steps?](triple-spectrum.md) | [哪些进制允许六步回归的三位块内部结构？](triple-spectrum.zh-CN.md) |
| [Which bases allow a four-digit interior in eight alternating steps?](quad-spectrum.md) | [哪些进制允许八步交替回归的四位块内部结构？](quad-spectrum.zh-CN.md) |
| [Which bases through 8191 admit an eight-step return?](eight-returns.md) | [8191 以内哪些进制允许八步回归？](eight-returns.zh-CN.md) |
| [Minimum return lengths in small bases](word-exterior.md) | [小进制下的最短返回步数](word-exterior.zh-CN.md) |
| [Short returns with two growing blocks](paired-short.md) | [两段等长增长时的短周期回归](paired-short.zh-CN.md) |
| [How common can a four-step return be?](neutral-sieve.md) | [四步回归能出现在多大比例的进制中](neutral-sieve.zh-CN.md) |
| [Alternating overflows in bases five and seven](alternating-strips.md) | [五进制与七进制的交替溢出](alternating-strips.zh-CN.md) |
| [Five obstructions at every multiple of a joint pattern](neutral-windows.md) | [五种联合模式在任意正整数倍周期下的障碍](neutral-windows.zh-CN.md) |
| [When can both ends of a decimal number return?](decimal-ends.md) | [十进制数的首尾何时能同时重现？](decimal-ends.zh-CN.md) |
| [When do long end matches repeat?](end-recurrence.md) | [很长的首尾重合何时能反复出现？](end-recurrence.zh-CN.md) |
| [Reading the base of an alternating return from carry counts](rim-radix.md) | [从进位计数读出交替增位回归的进制](rim-radix.zh-CN.md) |
| [How many layers identify the base?](rim-prefix.md) | [读多少层就能确定进制？](rim-prefix.zh-CN.md) |
| [Adjacent bases with the same carry counts](rim-neighbors.md) | [进位计数相同的相邻进制](rim-neighbors.zh-CN.md) |
| [Recovering a base when the growth steps do not alternate](cadence-radix.md) | [非交替增位时如何反推回归进制](cadence-radix.zh-CN.md) |
| [How far apart are bases sharing the same carries?](cadence-spacing.md) | [相同进位记录能对应相距多远的进制？](cadence-spacing.zh-CN.md) |
| [Bounding the base without bounding the middle](cadence-limit.md) | [不限制中间段长度时的进制上界](cadence-limit.zh-CN.md) |
| [A sharp gap of 3ᵈ from d layers of carries](primitive-spacing.md) | [由 d 层进位得到最优间距 3ᵈ](primitive-spacing.zh-CN.md) |
| [When the carry gap is attained by actual integers](spacing-construction.md) | [实际整数如何达到进位间距下界](spacing-construction.zh-CN.md) |
| [Closing two carry fronts with one middle digit](spacing-middle.md) | [用一个中心位接合两端的进位](spacing-middle.zh-CN.md) |
| [The exact base gap for any number of equal growth intervals](uniform-spacing.md) | [等间隔增长重复任意次时的最小进制差](uniform-spacing.zh-CN.md) |
| [How a longer time period forces a larger denominator](uniform-period.md) | [更长的时间周期为什么会放大分母](uniform-period.zh-CN.md) |
| [When disagreement at a carry can change the period](uniform-carries.md) | [两端进位不一致能否改变周期](uniform-carries.zh-CN.md) |
| [The smallest gap when the carry record changes between rounds](uniform-varying.md) | [进位记录随轮次改变时的最小间距](uniform-varying.zh-CN.md) |
| [One central digit attains both spacing bounds](uniform-examples.md) | [用一个中央数位达到两种间距界](uniform-examples.zh-CN.md) |
| [A sharp end-match threshold in base seven](seven-matches.md) | [七进制首尾重合的精确阈值](seven-matches.zh-CN.md) |
| [A 21,145-pair threshold for decimal end matches](decimal-depth.md) | [十进制首尾重合的 21145 对精确阈值](decimal-depth.zh-CN.md) |
| [Sharp decimal end matches through 52 steps](decimal-exterior.md) | [十进制前 52 步首尾重现的精确上限](decimal-exterior.zh-CN.md) |
| [Three digit sums identify the decimal growth phase](decimal-phase.md) | [三对数位和确定十进制位数增长的相位](decimal-phase.zh-CN.md) |
| [Reading nine decimal growth patterns from three sums](decimal-compass.md) | [三对数位和识别九种十进制增位模式](decimal-compass.zh-CN.md) |
| [Five possible starts of a decimal palindrome](decimal-templates.md) | [十进制回文的五种可能开头](decimal-templates.zh-CN.md) |
| [How often must we inspect a decimal orbit?](decimal-sampling.md) | [十进制轨道每隔几步检查一次？](decimal-sampling.zh-CN.md) |
| [Twelve-step sampling leaves at most one palindrome](decimal-diamonds.md) | [每隔至多十二步抽查，最多漏掉一个回文](decimal-diamonds.zh-CN.md) |
| [Palindrome visits when decimal width gains alternate](decimal-alternation.md) | [十进制位数交替增长时的回文分布](decimal-alternation.zh-CN.md) |
| [Why repeating decimal ends do not give a growing return through 47 steps](decimal-circuits.md) | [十进制首尾重现为何在 47 步以内无法形成增长族](decimal-circuits.zh-CN.md) |
| [A sharp 28-pair test for decimal palindromes](decimal-palindrome.md) | [十进制回文的 28 对精确判据](decimal-palindrome.zh-CN.md) |
| [A palindrome inside a 51-step decimal end match](decimal-51.md) | [十进制 51 步首尾重现中的回文](decimal-51.zh-CN.md) |
| [Four decimal end matches share one palindrome](decimal-four.md) | [四次十进制首尾重现共用一个回文](decimal-four.zh-CN.md) |
| [All widths of the 27-pair decimal exception](decimal-spacing.md) | [十进制 27 对反例的全部位数](decimal-spacing.zh-CN.md) |
| [Eight-step decimal returns and the 560 possible insertions](decimal-insertions.md) | [十进制八步回归与 560 种中央插入串](decimal-insertions.zh-CN.md) |
| [How many decimal ends can repeat every eight steps?](decimal-streams.md) | [十进制中有多少种两端能每八步重现？](decimal-streams.zh-CN.md) |
| [Longer palindrome-free intervals from eight-step decimal ends](decimal-tails.md) | [用十进制八步外层延长无回文区间](decimal-tails.zh-CN.md) |
| [Each 32 extra decimal pairs can protect 228 more steps](decimal-wave.md) | [每多固定 32 对十进制数位，可再排除 228 步回文](decimal-wave.zh-CN.md) |
| [How long can decimal ends repeat every eleven steps?](decimal-lifetime.md) | [十进制首尾每十一步能连续重现多少轮？](decimal-lifetime.zh-CN.md) |
| [The shortest decimal middles through four neutral rounds](decimal-neutral.md) | [十进制中性型连续四轮的最短中段](decimal-neutral.zh-CN.md) |
| [Five returns of the same neutral decimal ends](decimal-fifth.md) | [十进制中性型首尾连续五轮重现](decimal-fifth.zh-CN.md) |
| [What the last four decimal returns force](decimal-terminal.md) | [十进制最后四轮回返能给出什么限制？](decimal-terminal.zh-CN.md) |
| [Nine decimal returns at a fixed depth](decimal-fixed.md) | [十进制固定深度的九轮回返](decimal-fixed.zh-CN.md) |
| [Sharp eleven-step bounds from 54 decimal pairs](decimal-watch.md) | [十进制从 54 对起的十一步精确上界](decimal-watch.zh-CN.md) |
| [A 53-step decimal return with 21,276 digits at each end](decimal-53.md) | [十进制 53 步后首尾各重现 21,276 位](decimal-53.zh-CN.md) |
| [A 53-step decimal return with 55,143 matching digits at each end](decimal-53-record.md) | [十进制反转相加 53 步后首尾各重现 55,143 位](decimal-53-record.zh-CN.md) |
| [A 945-step decimal growth record rules out a palindrome at its center](decimal-exclusion.md) | [只看 945 步增位记录就能排除正中的回文](decimal-exclusion.zh-CN.md) |
| [Periodic decimal growth through period 53](decimal-periods.md) | [十进制增位周期普查，最小周期不超过 53](decimal-periods.zh-CN.md) |
| [Decimal growth within one step of the half-rate bound](decimal-deficit.md) | [十进制增位达到一半或只差一步时](decimal-deficit.zh-CN.md) |
| [Decimal periods with two more flat steps than gains](decimal-pairs.md) | [十进制周期中不增位比增位多两次的情形](decimal-pairs.zh-CN.md) |
| [A sharp bound for decimal growth and palindrome visits](decimal-trade.md) | [十进制增位次数与回文次数的最优常数](decimal-trade.zh-CN.md) |
| [Decimal growth near one new digit every four steps](decimal-quarter.md) | [每四步约增一位时的十进制轨道](decimal-quarter.zh-CN.md) |
| [How far apart must decimal palindrome visits be?](decimal-recurrence.md) | [十进制轨道上两次回文至少隔多少步？](decimal-recurrence.zh-CN.md) |
| [How much middle is needed for two or three 53-step returns?](decimal-centers.md) | [每隔 53 步重现两轮或三轮，最少要留几位？](decimal-centers.zh-CN.md) |
| [Exactly 3,946 eight-digit middles meet after three additions](decimal-fibre.md) | [恰有 3,946 个八位中段在三次相加后会合](decimal-fibre.zh-CN.md) |
| [Three steps or eleven to the same decimal target?](decimal-history.md) | [同一个十进制目标，往前能追三步还是十一步？](decimal-history.zh-CN.md) |
| [How many 53-step returns can the same decimal ends support?](decimal-laps.md) | [同一组十进制首尾每隔 53 步最多能重现几轮？](decimal-laps.zh-CN.md) |
| [How long can the 53-step decimal boundary repeat?](decimal-seam53.md) | [十进制 53 步返回的边界能重复多久？](decimal-seam53.zh-CN.md) |
| [Which middle lengths allow two full 53-step returns?](decimal-widths.md) | [哪些中段长度能让完整首尾连续重现两轮？](decimal-widths.zh-CN.md) |
| [196 at 100 million steps and a sharp 53-step test](decimal-100m.md) | [196 的一亿步计算与 53 步判据的精确边界](decimal-100m.zh-CN.md) |
| [Four digit sums identify seven decimal growth patterns](decimal-identify.md) | [用四对数位和识别十进制的七种增位节奏](decimal-identify.zh-CN.md) |
| [How much of a decimal integer can return every twelve steps?](decimal-tracking.md) | [十进制数每十二步能重现多长的首尾？](decimal-tracking.zh-CN.md) |
| [A ceiling on recurring decimal depth](decimal-ceiling.md) | [十进制回返深度的上界](decimal-ceiling.zh-CN.md) |
| [How deep can the best decimal match be?](decimal-peaks.md) | [十进制最深的一轮能匹配多少对？](decimal-peaks.zh-CN.md) |
| [How small can the largest gap be in seven decimal returns?](decimal-caps.md) | [十进制连续七轮回返，最大空隙最小是多少？](decimal-caps.zh-CN.md) |
| [When both original halves reappear within twelve steps](decimal-halves.md) | [前十二步内，原数的左右两半何时重现？](decimal-halves.zh-CN.md) |
| [All decimal inputs that ever reach ten times their value](decimal-tenfold.md) | [哪些十进制起点会走到自身的十倍？](decimal-tenfold.zh-CN.md) |
| [Palindrome avoidance for every two-step decimal shift](tenfold-steps.md) | [所有两步补零起点的无回文步数下界](tenfold-steps.zh-CN.md) |
| [No growing-word return through 42 steps in base seven](seven-returns.md) | [七进制在 42 步内没有增长串返回](seven-returns.zh-CN.md) |
| [How long can a constant middle persist in base seven?](seven-window.md) | [七进制的同数字中段能持续多久？](seven-window.zh-CN.md) |
| [A necessary base congruence for alternating neutral returns](alternating-groups.md) | [交替中性返回对进制的必要同余条件](alternating-groups.zh-CN.md) |
| [Digit growth in a positive proportion of bases](dyadic-growth.md) | [正比例的进制中存在数位增长](dyadic-growth.zh-CN.md) |
| [Certified local growth bounds for unrestricted trajectories](growth-means.md) | [无限制轨道经验证的局部增长界](growth-means.zh-CN.md) |
| [More disjoint forward orbits by inserting closed walks](paired-orbits.md) | [通过插入闭游走构造更多互不相交的正向轨道](paired-orbits.zh-CN.md) |
| [Two equally growing periodic words at unrestricted finite widths](paired-periods.md) | [任意有限位数下等速增长的两个周期串](paired-periods.zh-CN.md) |
| [Counting ordinary Lychrel integers by several inverse steps](paired-preimages.md) | [通过多步逆推计数普通利克瑞尔数](paired-preimages.zh-CN.md) |
| [All period-four bases through 100,001](period-four.md) | [直至 100001 的所有周期 4 进制](period-four.zh-CN.md) |
| [The least base at period seven](period-seven.md) | [周期 7 对应的最小进制](period-seven.zh-CN.md) |
| [Least bases for one growing run at periods three through six](short-period-minima.md) | [周期 3 至 6 中单段增长的最小进制](short-period-minima.zh-CN.md) |
| [Center obstructions at every multiple of a schedule](temporal-center.md) | [给定时序的任意倍数下的中心障碍](temporal-center.zh-CN.md) |
| [A growth bound for every trajectory in infinitely many bases](two-pair-growth.md) | [无穷多个进制中适用于所有轨道的增长界](two-pair-growth.zh-CN.md) |
| [Digit growth from two pairs and the four exceptional distances](dyadic-rates.md) | [从两对数位得到的增位下界与四类例外](dyadic-rates.zh-CN.md) |
| [Proof of the two-pair growth thresholds](dyadic-cycles.md) | [两对数位增位阈值的证明](dyadic-cycles.zh-CN.md) |
| [Why four pairs improve growth in bases just below a power of two](four-pairs.md) | [为什么多看一对数位能提高一族进制的增位下界](four-pairs.zh-CN.md) |
| [Five consecutive tight gaps and no sixth](five-gaps.md) | [取等间隔可以连续五次，但不能连续六次](five-gaps.zh-CN.md) |
| [A five-pair obstruction in Mersenne bases](five-pairs.md) | [梅森进制的五对数位障碍](five-pairs.zh-CN.md) |
| [Exact slow streaks in Mersenne bases and the exception at seven](mersenne-streaks.md) | [梅森进制的最慢增位纪录与七进制例外](mersenne-streaks.zh-CN.md) |
| [Exact tight streaks before and after a digit increase](mersenne-caps.md) | [所有梅森进制在增位前后的连续取等上限](mersenne-caps.zh-CN.md) |
| [How 54 finite automata cover every exponent](bit-coverage.md) | [54 个有限自动机怎样覆盖所有指数](bit-coverage.zh-CN.md) |
| [Eight tight gaps and a one-digit palindrome switch](scale-digits.md) | [连续八次取等，只改一位就能决定回文](scale-digits.zh-CN.md) |
| [Seventy fixed digits force eight increases](isolated-centers.md) | [固定七十位，控制八次增位](isolated-centers.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 8 · One growing run and overflow schedules

| English | 简体中文 |
|---|---|
| [Least bases for returns in eight, nine and ten steps](return-minima.md) | [八步、九步、十步返回的最小进制](return-minima.zh-CN.md) |
| [A density theorem independent of the overflow gaps](active-prime-density.md) | [与溢出间隔无关的密度定理](active-prime-density.zh-CN.md) |
| [Entire return languages and fifty binary orbit codes](lifted-languages.md) | [完整的返回语言与五十种二进制轨道编码](lifted-languages.zh-CN.md) |
| [A billion-base census at periods three and five](lifted-one-overflow.md) | [对十亿个进制中周期 3 和周期 5 的普查](lifted-one-overflow.zh-CN.md) |
| [Exact polynomial orbits with any number of growing blocks](multi-front-coefficient-orbits.md) | [任意多个增长块的精确多项式轨道](multi-front-coefficient-orbits.zh-CN.md) |
| [Zero density for two overflows at odd periods](multiple-overflow-density.md) | [奇周期两次溢出的零密度定理](multiple-overflow-density.zh-CN.md) |
| [The least base at one digit of growth, with arbitrary period](one-overflow-census.md) | [任意周期中增长一位的最小进制](one-overflow-census.zh-CN.md) |
| [A second congruence for one digit of growth](one-overflow-congruence.md) | [增长一位的第二个同余条件](one-overflow-congruence.zh-CN.md) |
| [Zero density of bases with one digit of growth per return](one-overflow-density.md) | [每次返回增长一位的进制集合的零密度](one-overflow-density.zh-CN.md) |
| [Exact end lengths with one overflow](one-overflow-ends.md) | [一次溢出时两端的精确长度](one-overflow-ends.zh-CN.md) |
| [An all-period obstruction for alternating middle digits](one-run-alternating-obstruction.md) | [交替中间数位在所有周期下的障碍](one-run-alternating-obstruction.zh-CN.md) |
| [A finite bound on the base at fixed period and width](one-run-base-bound.md) | [固定周期和位数时进制的有限上界](one-run-base-bound.zh-CN.md) |
| [Independent review of the one-run boundary argument](one-run-boundary-audit.md) | [对单段增长边界论证的独立复核](one-run-boundary-audit.zh-CN.md) |
| [Exact boundary dynamics for one growing constant-digit run](one-run-boundary-dynamics.md) | [单个常值段增长的精确边界动力学](one-run-boundary-dynamics.zh-CN.md) |
| [Arbitrary-width exclusions in base six and base ten](one-run-frontiers.md) | [六进制和十进制中任意位数下的排除结果](one-run-frontiers.zh-CN.md) |
| [Counting ordinary Lychrel integers from one growing run](one-run-multiplicity.md) | [由单段增长计数普通利克瑞尔数](one-run-multiplicity.zh-CN.md) |
| [Deciding a fixed one-run period at every boundary width](one-run-period-automaton.md) | [任意边界位数下固定单段增长周期的判定](one-run-period-automaton.zh-CN.md) |
| [Period three is attainable and optimal over all bases](one-run-period-three.md) | [周期 3 可达且在所有进制中最优](one-run-period-three.zh-CN.md) |
| [Reverse carry exploration and a digit-sum growth obstruction](one-run-reverse-automaton.md) | [反向进位分析与数位和对增长的限制](one-run-reverse-automaton.zh-CN.md) |
| [A second digit-sum condition for arbitrary schedules](one-run-transport.md) | [任意时序下数位和的第二个条件](one-run-transport.zh-CN.md) |
| [Two digits of growth at every fixed period above four](two-overflow-density.md) | [每个大于 4 的固定周期下的两位增长](two-overflow-density.zh-CN.md) |
| [Two coprime sieves for one digit of growth](two-sided-density.md) | [增长一位的两种互素筛法](two-sided-density.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 9 · Symbolic families and carry equations

| English | 简体中文 |
|---|---|
| [Carry structure and modular constraints](carry-and-modular-analysis.md) | [进位结构与模约束](carry-and-modular-analysis.zh-CN.md) |
| [Exact resolution of the remaining base-two and base-1106 carry loops](carry-pumping-remainder.md) | [二进制和 1106 进制剩余进位环的精确判定](carry-pumping-remainder.zh-CN.md) |
| [Necessary equations for transferring a fixed carry layout](carry-skeleton-rigidity.md) | [转移固定进位布局的必要方程](carry-skeleton-rigidity.zh-CN.md) |
| [Independent audit of the coefficient-orbit method](coefficient-orbit-audit.md) | [对系数轨道方法的独立复核](coefficient-orbit-audit.zh-CN.md) |
| [Exact coefficient-orbit exploration and certificates](coefficient-orbit-method.md) | [系数轨道的精确分析与证书](coefficient-orbit-method.zh-CN.md) |
| [Complete all-repetition classification of the controlled carry catalogue](complete-carry-pumping-catalogue.md) | [受控进位目录在所有重复次数下的完整分类](complete-carry-pumping-catalogue.zh-CN.md) |
| [Mixed simple-cycle words in the frozen carry catalogue](mixed-carry-words.md) | [固定进位目录中的混合简单环数位串](mixed-carry-words.zh-CN.md) |
| [Modular carry centering: a four-step obstruction and finite positive cases](modular-carry-centering.md) | [模进位居中法的四步障碍与有限正例](modular-carry-centering.zh-CN.md) |
| [Exact core-base classification with a bounded width and no base cutoff](parametric-core-base-classification.md) | [限定位数且不限进制的精确核心进制分类](parametric-core-base-classification.zh-CN.md) |
| [Independent conceptual review of the symbolic layers and base-27026 family](parametric-core-layers-review.md) | [对符号分层和 27026 进制数族的独立概念复核](parametric-core-layers-review.zh-CN.md) |
| [Symbolic carry elimination, complete width-15 classification, and base 27026](parametric-core-layers.md) | [符号进位消元、十五位完整分类与 27026 进制](parametric-core-layers.zh-CN.md) |
| [Independent review of polynomial reversal and constant drift](polynomial-drift-review.md) | [对多项式反转与恒定漂移的独立复核](polynomial-drift-review.zh-CN.md) |
| [Exact symbolic certificates for growing digit families](symbolic-method.md) | [数位增长族的精确符号证书](symbolic-method.zh-CN.md) |
| [Direct exploration of symbolic orbits](symbolic-orbits.md) | [符号轨道的直接分析](symbolic-orbits.zh-CN.md) |
| [Searching every internal carry of a fixed phase layout](variable-carry-search.md) | [固定阶段布局下全部内部进位的搜索](variable-carry-search.zh-CN.md) |
| [Independent review of the width-fifteen carry-pumping reductions](width15-carry-pumping-review.md) | [对十五位进位泵引理约化的独立复核](width15-carry-pumping-review.zh-CN.md) |
| [Repeating carry cycles in the width-fifteen catalogue](width15-carry-pumping.md) | [十五位目录中进位环的重复](width15-carry-pumping.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 10 · Core words, coding and return graphs

| English | 简体中文 |
|---|---|
| [Binary codes for trajectories that never meet](return-codes.md) | [用二进制编码构造永不相遇的轨道](return-codes.zh-CN.md) |
| [Independent review of the three branch-state codecs](branch-core-codec-review.md) | [对三种分支状态编解码器的独立复核](branch-core-codec-review.zh-CN.md) |
| [Complete finite-state core codecs in bases 50, 98, and 1286](branch-core-codecs.md) | [50、98 和 1286 进制的完整有限状态核心编解码器](branch-core-codecs.zh-CN.md) |
| [Complete branch-core literal tables](branch-core-literal-tables.md) | [分支核心的完整字面值表](branch-core-literal-tables.zh-CN.md) |
| [Arithmetic obstructions and stable graph regimes for exact core returns](core-base-arithmetic.md) | [核心精确返回的算术障碍与稳定图结构](core-base-arithmetic.zh-CN.md) |
| [Independent review of the quantitative accepting-base bound](core-base-bound-review.md) | [对可接受进制数量界的独立复核](core-base-bound-review.zh-CN.md) |
| [What repeated carry paths can and cannot do across bases](core-base-carry-pumping.md) | [重复进位路径在不同进制中的能力与局限](core-base-carry-pumping.zh-CN.md) |
| [Why finitely many source cores do not suffice in base 146](core-constructor-obstructions.md) | [为什么有限多个源核心不足以覆盖 146 进制](core-constructor-obstructions.zh-CN.md) |
| [Endpoint restrictions for arbitrary normalized core periods](core-endpoint-dynamics.md) | [任意归一化核心周期的端点限制](core-endpoint-dynamics.zh-CN.md) |
| [All-width radius-three exclusions from endpoint and carry reductions](core-endpoint-graph-reduction.md) | [利用端点与进位约化排除所有位数下半径为 3 的情形](core-endpoint-graph-reduction.zh-CN.md) |
| [Exact normalized core images and a finite padding bound](core-exact-image-language.md) | [归一化核心的精确像与有限填充上界](core-exact-image-language.zh-CN.md) |
| [A four-state preimage language and the radius-four core exclusions](core-image-language.md) | [四状态原像语言与半径为 4 的核心排除结果](core-image-language.zh-CN.md) |
| [An inverse theorem and unique normal form for universal lift B](core-lift-normal-form.md) | [通用提升 B 的逆定理与唯一标准形](core-lift-normal-form.zh-CN.md) |
| [Modular restrictions on every normalized core return period](core-period-congruences.md) | [归一化核心所有返回周期的模约束](core-period-congruences.zh-CN.md) |
| [A folded finite-state decision procedure for exact core returns](core-return-automaton.md) | [核心精确返回的折叠有限状态判定法](core-return-automaton.zh-CN.md) |
| [A sharp four-successor recurrence for unrestricted returning cores](core-return-recurrence.md) | [无限制返回核心的四后继递推及其最优性](core-return-recurrence.zh-CN.md) |
| [Equal nonextreme growing digits: exact periods and a bounded search](equal-interior-search.md) | [相同非极端数位增长时的精确周期与有界搜索](equal-interior-search.zh-CN.md) |
| [Finite certificates for fixed contexts around returning cores](fixed-core-contexts.md) | [返回核心两侧固定上下文的有限证书](fixed-core-contexts.zh-CN.md) |
| [Independent review of padding and the longer-return center conditions](long-core-return-audit.md) | [对填充和较长返回中心条件的独立复核](long-core-return-audit.zh-CN.md) |
| [Longer core returns as finite folded carry graphs](long-core-returns.md) | [用有限折叠进位图描述较长的核心返回](long-core-returns.zh-CN.md) |
| [Carry excursions on the new width-seventeen backbones](new_core_excursions.md) | [新的十七位骨架上的进位偏移](new_core_excursions.zh-CN.md) |
| [Period-independent termination from bounded initial core widths](normalized-core-termination.md) | [初始核心位数有界时与周期无关的终止性](normalized-core-termination.zh-CN.md) |
| [Searching normalized cores with fixed outer words](normalized-shell-search.md) | [固定外层数位串的归一化核心搜索](normalized-shell-search.zh-CN.md) |
| [An explicit all-width upper bound on the accepting base](quantitative-core-base-bounds.md) | [所有位数下可接受进制的显式上界](quantitative-core-base-bounds.zh-CN.md) |
| [Repeated normalized core images](repeated-core-image-languages.md) | [重复出现的归一化核心像](repeated-core-image-languages.zh-CN.md) |
| [Independent algebra review of run-extended core lifts](run-core-lifts-review.md) | [对连续段延长下核心提升的独立代数复核](run-core-lifts-review.zh-CN.md) |
| [Universal core lifts with arbitrary internal run lengths](run-core-lifts.md) | [内部连续段长度任意时的通用核心提升](run-core-lifts.zh-CN.md) |
| [Core-return checks at three additional outer-shell bases](selected-outer-family-core-returns.md) | [另外三个外壳进制中的核心返回核验](selected-outer-family-core-returns.zh-CN.md) |
| [Complete constructive core codes in three bases](shared-core-codec.md) | [三个进制中的完整构造性核心编码](shared-core-codec.zh-CN.md) |
| [One literal-word grammar behind three complete core languages](shared-core-grammar.md) | [三种完整核心语言共有的数位串文法](shared-core-grammar.zh-CN.md) |
| [A shared exact counting law for three complete core languages](shared-core-language.md) | [三种完整核心语言共有的精确计数规律](shared-core-language.zh-CN.md) |
| [Independent review of streamed terminal core centers](terminal-core-centers-review.md) | [对流式处理终端核心中心的独立复核](terminal-core-centers-review.zh-CN.md) |
| [Streaming the final core-center equations](terminal-core-centers.md) | [末端核心中心方程的流式处理](terminal-core-centers.zh-CN.md) |
| [Two universal insertions suggested by the complete core grammar](universal-core-insertions.md) | [完整核心文法提示的两种通用插入](universal-core-insertions.zh-CN.md) |
| [Two universal block lifts of every returning core](universal-core-lifts.md) | [所有返回核心的两种通用分块提升](universal-core-lifts.zh-CN.md) |
| [Universal wrappers with two independent returning cores](universal-core-wrappers.md) | [带两个独立返回核心的通用包裹结构](universal-core-wrappers.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 11 · Outer digits, centers and compatibility

| English | 简体中文 |
|---|---|
| [When must the central digits stop agreeing?](centre-split.md) | [中央数位何时必然出现差异？](centre-split.zh-CN.md) |
| [Can a string of nines reach another palindrome?](maximal-repdigits.md) | [一串 9 何时可能再遇到回文？](maximal-repdigits.zh-CN.md) |
| [How long do most integers avoid palindromes?](typical-delay.md) | [大多数整数在多长时间内不会出现回文？](typical-delay.zh-CN.md) |
| [Both terminal carries in the base-26 center problem](compatible-center-returns.md) | [26 进制中心问题中的两种末端进位](compatible-center-returns.zh-CN.md) |
| [Period four opens a new base-122 center route](compatible-higher-periods.md) | [周期 4 带来的 122 进制中心新构造](compatible-higher-periods.zh-CN.md) |
| [Temporal prefix returns in compatible bases 122 and 26](compatible-temporal-heads.md) | [相容进制 122 和 26 中前缀的时间返回](compatible-temporal-heads.zh-CN.md) |
| [A growth-exact period-twenty-four frontier in base six](exterior-block-period-twenty-four.md) | [六进制周期 24 下按增长量精确划定的搜索边界](exterior-block-period-twenty-four.zh-CN.md) |
| [Independent mathematical review of the period-twenty block induction](exterior-block-period-twenty-review.md) | [对周期 20 分块归纳法的独立数学复核](exterior-block-period-twenty-review.zh-CN.md) |
| [A block-lift induction excluding the base-six period-twenty one-run cycle](exterior-block-period-twenty.md) | [用分块提升归纳法排除六进制周期 20 的单段环](exterior-block-period-twenty.zh-CN.md) |
| [Exact endpoint language at the maximal base-six growth rate](exterior-equality-language.md) | [六进制最大增长率下的精确端点语言](exterior-equality-language.zh-CN.md) |
| [Endpoint potentials and the base-six period-sixteen exclusion](exterior-growth-bounds.md) | [端点势函数与六进制周期 16 的排除](exterior-growth-bounds.zh-CN.md) |
| [Exact classification of affine run-length families](family-classification.md) | [连续段长度为仿射函数的数族的精确分类](family-classification.zh-CN.md) |
| [A lift-irreducible core search over all bases through width 21](irreducible-palindromic-core-bases.md) | [各进制中位数不超过 21 的提升不可约核心搜索](irreducible-palindromic-core-bases.zh-CN.md) |
| [Exact continuation beyond the power-of-two boundary](nonpower-boundaries.md) | [越过 2 的幂边界后的精确延续](nonpower-boundaries.zh-CN.md) |
| [An arithmetic classification of the outer-shell bases](outer-base-arithmetic.md) | [外壳进制的算术分类](outer-base-arithmetic.zh-CN.md) |
| [A finite automaton for outer-shell words at every width](outer-carry-language.md) | [任意位数下外壳数位串的有限自动机](outer-carry-language.zh-CN.md) |
| [Quadratic characters restrict the compatible shell bases](outer-quadratic-obstructions.md) | [二次特征标对相容外壳进制的限制](outer-quadratic-obstructions.zh-CN.md) |
| [Exact obstructions from the two outermost layers](outer-residue-obstructions.md) | [最外两层给出的精确障碍](outer-residue-obstructions.zh-CN.md) |
| [Positive search and the inverse palindromic recurrence](palindromic-core-positive-search.md) | [正向搜索与回文逆递推](palindromic-core-positive-search.zh-CN.md) |
| [A two-successor recurrence for palindromic exact-return cores](palindromic-core-recurrence.md) | [回文精确返回核心的双后继递推](palindromic-core-recurrence.zh-CN.md) |
| [Local separation and failed invariants for palindromic forests](palindromic-forest-obstructions.md) | [回文森林的局部分离与失效的不变量](palindromic-forest-obstructions.zh-CN.md) |
| [Exact boundary synthesis for paired periodic interiors](periodic-boundary-synthesis.md) | [成对周期内部段的精确边界构造](periodic-boundary-synthesis.zh-CN.md) |
| [Periodic interior carries and the two-digit collapse theorem](periodic-bulk-dynamics.md) | [周期内部进位与两位坍缩定理](periodic-bulk-dynamics.zh-CN.md) |
| [A coprimality obstruction for unequal growing words](coprime-overlap.md) | [不等长增长字的互素障碍](coprime-overlap.zh-CN.md) |
| [Which two least periods can face each other after one addition?](strip-periods.md) | [反转相加一次后，两侧可以有哪些最小周期？](strip-periods.zh-CN.md) |
| [Why coprime output periods fail from base three onward](strip-obstruction.md) | [为什么从三进制起互素输出周期不能共存](strip-obstruction.zh-CN.md) |
| [Exact lengths of two periodic output strips](strip-limits.md) | [两段周期输出的精确长度](strip-limits.zh-CN.md) |
| [Why the parity of the periods changes the ceiling](strip-parity.md) | [周期的奇偶性为何会改变上限](strip-parity.zh-CN.md) |
| [When one output alternates](strip-two.md) | [当输出的一侧交替变化时](strip-two.zh-CN.md) |
| [All pairs attaining the period limit](strip-shapes.md) | [达到周期上限的全部数位模式](strip-shapes.zh-CN.md) |
| [The last two positions in the ternary extremal case](strip-edge.md) | [三进制极值情形的最后两个位置](strip-edge.zh-CN.md) |
| [Counting pairs with one alternating output](strip-alternating.md) | [一侧交替时的极值模式数](strip-alternating.zh-CN.md) |
| [Four carry states for the alternating count](strip-states.md) | [用四个进位状态推导交替模式数](strip-states.zh-CN.md) |
| [Six rows for all ternary alternating matches](ternary-strips.md) | [六行写出全部三进制交替极值模式](ternary-strips.zh-CN.md) |
| [The exact binary exception for coprime periods](binary-strips.md) | [互素周期在二进制中的全部例外](binary-strips.zh-CN.md) |
| [Why modulo three governs the binary exception](binary-phases.md) | [为什么模三决定二进制例外](binary-phases.zh-CN.md) |
| [Two joint periods in a binary sum](binary-ceiling.md) | [二进制反转相加能排满两个共同周期吗？](binary-ceiling.zh-CN.md) |
| [The mark that prevents one extra pair](binary-marks.md) | [为什么连一对也不能再加](binary-marks.zh-CN.md) |
| [All patterns at the binary alternating limit](binary-patterns.md) | [二进制交替上界的全部取等模式](binary-patterns.zh-CN.md) |
| [How many binary patterns repeat at every depth?](binary-loops.md) | [二进制中有多少种模式能延伸到任意深度？](binary-loops.zh-CN.md) |
| [The last possible pair before binary repetition is forced](binary-finite.md) | [二进制中迫使无限延伸的精确门槛](binary-finite.zh-CN.md) |
| [Independent review of the periodic bulk obstruction](periodic-bulk-review.md) | [对周期主体障碍的独立复核](periodic-bulk-review.zh-CN.md) |
| [Local overflow obstructions with arbitrary exterior boundaries](periodic-local-obstructions.md) | [任意外层边界下的局部溢出障碍](periodic-local-obstructions.zh-CN.md) |
| [Exact polynomial reversal for periodic digit blocks](periodic-polynomial-orbits.md) | [周期数位块的精确多项式反转](periodic-polynomial-orbits.zh-CN.md) |
| [Independent review of the quotient outer family and core obstruction](quotient-outer-family-review.md) | [对商外层族与核心障碍的独立复核](quotient-outer-family-review.zh-CN.md) |
| [An infinite quotient shell family and an all-width core obstruction](quotient-outer-family.md) | [无穷商外壳族与所有位数下的核心障碍](quotient-outer-family.zh-CN.md) |
| [Sharp endpoint growth bounds in every base](universal-exterior-growth.md) | [每个进制中的最优端点增长界](universal-exterior-growth.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 12 · Base 122

| English | 简体中文 |
|---|---|
| [Deeper ancestry and a smaller base-122 recurrent prefix region](base122-ancestral-region.md) | [122 进制的更深层前驱与缩小的常返前缀区域](base122-ancestral-region.zh-CN.md) |
| [Strict branch-density bounds from incompatible extremal exteriors](base122-branch-density.md) | [由极端外围条件不相容得到的严格分支密度界](base122-branch-density.zh-CN.md) |
| [Finite branch-run bounds and the role of padding rank](base122-branch-runs.md) | [连续分支长度的有限上界与填充秩的作用](base122-branch-runs.zh-CN.md) |
| [Exact carry normalization beyond a bounded temporal-period census](base122-carry-normal-form.md) | [有限时间周期普查之外的精确进位规范化](base122-carry-normal-form.zh-CN.md) |
| [Exact finite images after a base-122 twisted block](base122-center-images.md) | [122 进制扭转块之后的精确有限像](base122-center-images.zh-CN.md) |
| [Modular filters for the base-122 center-return problem](base122-center-return-residues.md) | [122 进制中心返回问题的模筛选](base122-center-return-residues.zh-CN.md) |
| [Finite base-122 center searches and an actual twisted return edge](base122-center-search.md) | [122 进制的有限中心搜索与实际扭转返回边](base122-center-search.zh-CN.md) |
| [Combining exact exterior forcing with the filtered center census](base122-combined-bounds.md) | [结合精确的外围约束与筛选后的中心普查](base122-combined-bounds.zh-CN.md) |
| [Base 122: delayed critical-head entry is possible, but return after departure is impossible](base122-head-basin.md) | [122 进制可延迟进入临界首段，离开后无法返回](base122-head-basin.zh-CN.md) |
| [Exact ancestry depth and the noncritical period-four obstruction](base122-image-depths.md) | [精确前驱深度与非临界的周期四障碍](base122-image-depths.zh-CN.md) |
| [Exact-image-compatible finite base-122 returns](base122-image-returns.md) | [122 进制中与精确像相容的有限返回](base122-image-returns.zh-CN.md) |
| [A sharp 24-step narrow-run bound in base 122](base122-narrow-sharp.md) | [122 进制连续窄段长度的最优 24 步上界](base122-narrow-sharp.zh-CN.md) |
| [An image-conditioned rank excludes every positive half-block return cycle](base122-padding-rank.md) | [附加像条件的秩如何排除所有正长度半块返回环](base122-padding-rank.zh-CN.md) |
| [Completing the period-ten spatial graph](base122-period-ten.md) | [补全周期十的空间图](base122-period-ten.zh-CN.md) |
| [Temporal periods through nine in the base-122 broad center map](base122-periodic-interfaces.md) | [122 进制宽中心映射中不超过九的时间周期](base122-periodic-interfaces.zh-CN.md) |
| [A recurrent prefix region for base-122 rank-zero centers](base122-rank-zero.md) | [122 进制零秩中心的常返前缀区域](base122-rank-zero.zh-CN.md) |
| [Base-122 recurrent exteriors, half-block stripping, and finite escape](base122-recurrent-centers.md) | [122 进制中的常返外围、半块剥离与有限步逃逸](base122-recurrent-centers.zh-CN.md) |
| [A lossless spatial carry quotient and two further temporal periods](base122-spatial-normalization.md) | [空间进位的无损商图和另外两个时间周期](base122-spatial-normalization.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 13 · Binary trajectories and waiting times

| English | 简体中文 |
|---|---|
| [Exact backward languages prove padding after every finite wait](binary-backward-padding.md) | [用精确反向语言证明任意有限等待后的填充](binary-backward-padding.zh-CN.md) |
| [Independent review of all-width binary exterior returns](binary-buffer-return-review.md) | [对二进制任意位数下外围返回的独立复核](binary-buffer-return-review.zh-CN.md) |
| [All-width finite exterior returns and the limit of graph emptiness](binary-buffer-return.md) | [任意位数下的有限外围返回与空图判据的局限](binary-buffer-return.zh-CN.md) |
| [Actual completed binary returns and a core reinjection interface](binary-completed-returns.md) | [二进制中实际完成的返回与核心重新注入条件](binary-completed-returns.zh-CN.md) |
| [Binary cores with two independent parameters](binary-core-dynamics.md) | [带两个独立参数的二进制核心](binary-core-dynamics.zh-CN.md) |
| [Which binary Lychrel numbers have parents of two widths?](binary-overlap.md) | [哪些位数有能从两种前驱位数到达的二进制利克瑞尔数？](binary-overlap.zh-CN.md) |
| [How large can both binary parent sets be?](binary-peak.md) | [二进制两种位数的前驱能同时有多少？](binary-peak.zh-CN.md) |
| [Fixed temporal carry constraints exclude the first binary periodic targets](binary-fixed-temporal-boundaries.md) | [用固定的时间进位约束排除首批二进制周期目标](binary-fixed-temporal-boundaries.zh-CN.md) |
| [A finite obstruction for visible binary returns with flexible carries](binary-flexible-returns.md) | [允许进位变化时二进制可见返回的有限障碍](binary-flexible-returns.zh-CN.md) |
| [Guarded returns and component-specific finite path bounds](binary-guarded-return-bounds.md) | [带限制条件的返回与各分量的有限路径界](binary-guarded-return-bounds.zh-CN.md) |
| [Long waiting gaps force successful binary reinjection](binary-long-gap-reinjection.md) | [足够长的等待间隔保证二进制重新注入成功](binary-long-gap-reinjection.zh-CN.md) |
| [An all-length obstruction to repeating one binary return](binary-middle-recurrence.md) | [在任意长度下排除一种二进制返回的重复](binary-middle-recurrence.zh-CN.md) |
| [Binary minimum-growth returns force constant outer interiors](binary-minimum-growth-boundaries.md) | [二进制最小增长返回迫使外围内部为常值](binary-minimum-growth-boundaries.zh-CN.md) |
| [Alternating singleton and double binary pulse clusters](binary-mixed-pulse-languages.md) | [二进制单脉冲簇与双脉冲簇的交替](binary-mixed-pulse-languages.zh-CN.md) |
| [Independent conceptual review of alternating binary pulse clusters](binary-mixed-pulse-review.md) | [对二进制交替脉冲簇的独立复核](binary-mixed-pulse-review.zh-CN.md) |
| [Binary pulse languages with unbounded spacings and pulse counts](binary-multiple-extra-overflows.md) | [脉冲间距与个数均无界的二进制脉冲语言](binary-multiple-extra-overflows.zh-CN.md) |
| [Independent review of the binary multiple-overflow argument](binary-multiple-overflow-review.md) | [对二进制多次溢出论证的独立复核](binary-multiple-overflow-review.zh-CN.md) |
| [Exact output languages and a counterexample to the four-phase closure](binary-output-language.md) | [精确输出语言与四阶段闭合的反例](binary-output-language.zh-CN.md) |
| [Binary periodic overflow: a restriction independent of digit return period](binary-periodic-overflow-schedules.md) | [二进制周期性溢出的约束与数位返回周期无关](binary-periodic-overflow-schedules.zh-CN.md) |
| [Exact recovery images and tighter consecutive-return bounds](binary-recovery-image.md) | [精确恢复像与更紧的连续返回界](binary-recovery-image.zh-CN.md) |
| [Actual binary reinjection: a modular invariant and an exact center test](binary-reinjection-structure.md) | [二进制实际重新注入的模不变量与精确中心判据](binary-reinjection-structure.zh-CN.md) |
| [An arbitrary-gap carry language for completed binary returns](binary-return-carry-language.md) | [二进制完整返回中允许任意间隔的进位语言](binary-return-carry-language.zh-CN.md) |
| [Independent review of finite-middle binary compatibility](binary-return-compatibility-review.md) | [对二进制有限中间段相容性的独立复核](binary-return-compatibility-review.zh-CN.md) |
| [Exact finite-middle compatibility for binary exterior returns](binary-return-compatibility.md) | [二进制外围返回与有限中间段的精确相容性](binary-return-compatibility.zh-CN.md) |
| [Three zero pairs after zero through three waiting loops](binary-short-wait-padding.md) | [等待零至三个循环后的三对零](binary-short-wait-padding.zh-CN.md) |
| [Independent review of the single-extra binary overflow theorem](binary-single-extra-overflow-review.md) | [对二进制单次额外溢出定理的独立复核](binary-single-extra-overflow-review.zh-CN.md) |
| [One extra binary overflow: a parameterized exclusion](binary-single-extra-overflow.md) | [二进制中恰多一次溢出的参数化排除](binary-single-extra-overflow.zh-CN.md) |
| [A necessary normal form for the binary cluster order (1,1,2)](binary-three-cluster-normal-form.md) | [二进制脉冲簇次序（1、1、2）的必要标准形](binary-three-cluster-normal-form.zh-CN.md) |
| [Binary growth-twelve returns: complete temporal exclusions](binary-two-copy-boundaries.md) | [二进制增长量为 12 的返回在时间维度上的完全排除](binary-two-copy-boundaries.zh-CN.md) |
| [Variable binary return gaps: exact closure and a projection barrier](binary-variable-returns.md) | [二进制可变返回间隔的精确闭包与投影障碍](binary-variable-returns.zh-CN.md) |
| [Universal absorption of padding during binary waiting](binary-waiting-absorption.md) | [二进制等待过程中填充段的普遍吸收](binary-waiting-absorption.zh-CN.md) |
| [A complete two-cycle waiting language and exponentially many cycles](binary-waiting-attractor.md) | [完整的双环等待语言与指数级增长的环数](binary-waiting-attractor.zh-CN.md) |
| [Half-rate padding and finite normalized binary waiting dynamics](binary-waiting-half-rate.md) | [半速填充与有限的归一化二进制等待动力学](binary-waiting-half-rate.zh-CN.md) |
| [Actual binary waiting loops: infinite families and reset compatibility](binary-waiting-loops.md) | [二进制实际等待环的无穷族与重置兼容性](binary-waiting-loops.zh-CN.md) |
| [Three-width cycle bands and exclusion of primitive period six](binary-waiting-periods.md) | [跨三种位数的环带与本原周期 6 的排除](binary-waiting-periods.zh-CN.md) |
| [Every infinite binary wait settles into a two-cycle](half-cycles.md) | [二进制无限等待必定进入二循环](half-cycles.zh-CN.md) |
| [An exact four-step criterion for minimum binary growth](binary-rate.md) | [二进制最慢增长的四步充要判据](binary-rate.zh-CN.md) |
| [A shorter decision time for the binary minimum-growth phase](half-limits.md) | [缩短二进制最慢增长相位的判定时间](half-limits.zh-CN.md) |
| [Four questions decide all binary inputs below 65,536](binary-frontier.md) | [四个问题决定 65,536 以下的二进制起点](binary-frontier.zh-CN.md) |
| [Independent review of the binary zero-buffer barrier](binary-zero-buffer-barrier-review.md) | [对二进制零缓冲障碍的独立复核](binary-zero-buffer-barrier-review.zh-CN.md) |
| [A conditional zero-buffer barrier for the binary normal form](binary-zero-buffer-barrier.md) | [二进制标准形在特定条件下的零缓冲障碍](binary-zero-buffer-barrier.zh-CN.md) |
| [Three zero guards force the binary prefix carry](binary-zero-guard-prefix.md) | [三个保护零位如何强制二进制前缀进位](binary-zero-guard-prefix.zh-CN.md) |
| [Independent review of guarded radial dynamics](guarded-radial-dynamics-review.md) | [对带保护条件的径向动力学的独立复核](guarded-radial-dynamics-review.zh-CN.md) |
| [Exact local radial dynamics when neutral carry sums are absent](guarded-radial-dynamics.md) | [无中性进位和时的精确局部径向动力学](guarded-radial-dynamics.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 14 · Base four and joint core conditions

| English | 简体中文 |
|---|---|
| [Every positive joint diagonal is excluded](joint-core-diagonals.md) | [所有正的联合对角情形均可排除](joint-core-diagonals.zh-CN.md) |
| [Three infinite exclusions for joint core-loop insertions](joint-core-insertions.md) | [联合核心环插入的三类无穷排除结果](joint-core-insertions.zh-CN.md) |
| [Fixed-offset joint insertions: a uniform reduction and four exclusions](joint-core-offsets.md) | [固定偏移的联合插入、统一约化与四项排除结果](joint-core-offsets.zh-CN.md) |
| [All-depth five-adic classification of joint centers](joint-five-adic-centers.md) | [联合中心在任意深度的 5 进分类](joint-five-adic-centers.zh-CN.md) |
| [A joint quadratic-character obstruction of prime density 25/32](joint-galois-characters.md) | [素数密度为 25/32 的联合二次特征标障碍](joint-galois-characters.zh-CN.md) |
| [Arithmetic restrictions on every joint offset](joint-offset-arithmetic.md) | [所有联合偏移的算术限制](joint-offset-arithmetic.zh-CN.md) |
| [Removing projection factors from every joint-offset resultant](joint-offset-resultants.md) | [从各联合偏移的结式中消去投影因子](joint-offset-resultants.zh-CN.md) |
| [Uniform joint-prime obstructions from a norm-one torus](joint-torus-annihilators.md) | [由范数为 1 的环面得到的统一联合素数障碍](joint-torus-annihilators.zh-CN.md) |
| [Both torus square conditions: an exact prime obstruction of density 213/256](joint-torus-square-lifts.md) | [环面的两个平方条件与密度恰为 213/256 的素数障碍](joint-torus-square-lifts.zh-CN.md) |
| [Persistent nonpalindromic defects in the base-four auxiliary map](quaternary-auxiliary-defects.md) | [四进制辅助映射中持续存在的非回文缺陷](quaternary-auxiliary-defects.zh-CN.md) |
| [No periodic finite head embeds the quaternary all-twos auxiliary center](quaternary-auxiliary-embedding-obstruction.md) | [周期有限首段无法嵌入四进制全 2 辅助中心](quaternary-auxiliary-embedding-obstruction.zh-CN.md) |
| [Every infinite quaternary Q orbit eventually has periodic growth](quaternary-auxiliary-normalization.md) | [每条无限四进制 Q 轨道最终都呈周期增长](quaternary-auxiliary-normalization.zh-CN.md) |
| [Finite defects terminate the explicit quaternary buffer family](quaternary-buffer-fronts.md) | [有限缺陷使显式四进制缓冲族终止](quaternary-buffer-fronts.zh-CN.md) |
| [An exact quaternary core embedding and stationary-wrapper exits](quaternary-core-embedding.md) | [精确四进制核心嵌入与平稳包裹结构的退出](quaternary-core-embedding.zh-CN.md) |
| [Nine rounds for the first stable quaternary layer](quad-delay.md) | [四进制第一层稳定数位的九轮上界](quad-delay.zh-CN.md) |
| [The first three quaternary layers take at most 9, 11 and 14 rounds](quad-layers.md) | [四进制前三层的最迟出现轮数为 9、11 和 14](quad-layers.zh-CN.md) |
| [Sharp quaternary arrival times through seven layers](quad-sweeps.md) | [四进制前七层稳定数位的精确到达时间](quad-sweeps.zh-CN.md) |
| [The exact normalized-image language for quaternary Q](quaternary-normalized-images.md) | [四进制 Q 的精确归一化像语言](quaternary-normalized-images.zh-CN.md) |
| [Every infinite quaternary Q orbit eventually has two-map growth](quaternary-period-collapse.md) | [每条无限四进制 Q 轨道最终都呈两映射增长](quaternary-period-collapse.zh-CN.md) |
| [Quaternary Q has no normalized cycles of least period two or three](quaternary-period-exclusions.md) | [四进制 Q 没有最小周期为 2 或 3 的归一化环](quaternary-period-exclusions.zh-CN.md) |
| [Uncertified quaternary Q period-five scout](quaternary-period-five-scout.md) | [四进制 Q 周期 5 的初探（未经认证）](quaternary-period-five-scout.zh-CN.md) |
| [Quaternary Q has no normalized cycle of least period four](quaternary-period-four.md) | [四进制 Q 没有最小周期为 4 的归一化环](quaternary-period-four.zh-CN.md) |
| [Temporal limits obstruct every bounded-head complementary Q embedding](quaternary-temporal-limits.md) | [时间限制阻碍所有有界首段的互补 Q 嵌入](quaternary-temporal-limits.zh-CN.md) |
| [A quantitative prefix potential for quaternary plateau dynamics](quaternary-temporal-potential.md) | [四进制平台段动力学的定量前缀势函数](quaternary-temporal-potential.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 15 · Dyadic arguments and suffixes

| English | 简体中文 |
|---|---|
| [Exact stopping times and acceleration of the dyadic carry chain](dyadic-chain-acceleration.md) | [二进进位链的精确停止时间与加速](dyadic-chain-acceleration.zh-CN.md) |
| [Independent review of the dyadic returning-core sieve](dyadic-core-base-sieve-review.md) | [对返回核心二进筛法的独立复核](dyadic-core-base-sieve-review.zh-CN.md) |
| [A dyadic sieve for four-half-step returning-core bases](dyadic-core-base-sieve.md) | [筛选四个半步后核心返回的进制](dyadic-core-base-sieve.zh-CN.md) |
| [All carry exits from the 2-adic prefix hierarchy](dyadic-exits.md) | [2 进前缀层级中所有可能的进位出口](dyadic-exits.zh-CN.md) |
| [Five-edge suffix classification over every base and hierarchy index](dyadic-five-suffixes.md) | [各进制和层级下标下五边后缀的分类](dyadic-five-suffixes.zh-CN.md) |
| [Four-edge suffix classification and a sharp nonbinary lower bound](dyadic-four-suffixes.md) | [四边后缀的分类与非二进制的最优下界](dyadic-four-suffixes.zh-CN.md) |
| [Independent review of the dyadic carry-prefix hierarchy](dyadic-hierarchy-review.md) | [对二进进位前缀层级的独立复核](dyadic-hierarchy-review.zh-CN.md) |
| [A 2-adic carry-prefix hierarchy and a barrier to finite graph closure](dyadic-hierarchy.md) | [2 进进位前缀层级与有限图闭合的障碍](dyadic-hierarchy.zh-CN.md) |
| [A universal exact index sieve for fixed carry suffixes](dyadic-index-isometry.md) | [固定进位后缀的通用精确下标筛法](dyadic-index-isometry.zh-CN.md) |
| [Seven-edge positive-norm closure and an all-length first-edge lattice](dyadic-seven-numeric.md) | [七边正范数分支的闭合与任意长度的首边格](dyadic-seven-numeric.zh-CN.md) |
| [All-index classification of two-edge dyadic suffixes](dyadic-short-suffixes.md) | [所有下标下两边二进后缀的分类](dyadic-short-suffixes.zh-CN.md) |
| [Complete numeric closure of the positive-norm six-edge branch](dyadic-six-numeric.md) | [六边正范数分支的完整数值判定](dyadic-six-numeric.zh-CN.md) |
| [Six-edge suffix classification over every base and hierarchy index](dyadic-six-suffixes.md) | [各进制和层级下标下六边后缀的分类](dyadic-six-suffixes.zh-CN.md) |
| [Every genuine fixed-suffix conic is nondegenerate](dyadic-suffix-nondegeneracy.md) | [所有真正的固定后缀二次曲线均非退化](dyadic-suffix-nondegeneracy.zh-CN.md) |
| [Exact affine suffix support with packed multiplicities](suffix-band-compression.md) | [以压缩重数表示的精确仿射后缀支集](suffix-band-compression.zh-CN.md) |
| [Direct center forms stay irreducible under every dyadic multiplication](suffix-dyadic-form-irreducibility.md) | [直接中心形式乘以任意 2 的幂后仍不可约](suffix-dyadic-form-irreducibility.zh-CN.md) |
| [Every even direct-form factorization reduces to an unshifted odd root](suffix-even-factor-classification.md) | [所有偶数直接形式的分解均可约化到无偏移奇根](suffix-even-factor-classification.zh-CN.md) |
| [Why unshifted rational Lucas multipliers add no seven-edge exclusions](suffix-odd-multiplier-obstruction.md) | [无偏移有理 Lucas 乘子为何不能增加七边排除结果](suffix-odd-multiplier-obstruction.zh-CN.md) |
| [Universal primitive normalization of fixed-suffix conics](suffix-primitive-conics.md) | [固定后缀二次曲线的通用本原归一化](suffix-primitive-conics.zh-CN.md) |
| [Complete seven-edge support with prefix-lattice compression](suffix-seven-support.md) | [通过前缀格压缩求出完整七边支集](suffix-seven-support.zh-CN.md) |
| [Shifted Lucas scalar factors preserve the column discriminant](suffix-shifted-factor-obstruction.md) | [带偏移的 Lucas 标量因子保持列判别式](suffix-shifted-factor-obstruction.zh-CN.md) |
| [Complete arithmetic reduction of the six-edge nonpositive bands](suffix-six-conics.md) | [六边非正区间的完整算术约化](suffix-six-conics.zh-CN.md) |
| [Exact column extrema and compact support for six suffix edges](suffix-six-support.md) | [六条后缀边的精确列极值与紧支集](suffix-six-support.zh-CN.md) |
| [Elementary index bounds for rationally split suffix columns](suffix-split-index-bounds.md) | [有理分裂后缀列的初等下标界](suffix-split-index-bounds.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 16 · Plateaus, buffers and absorption

| English | 简体中文 |
|---|---|
| [Even-base absorption and exclusion of quaternary core cycles](even-core-absorption.md) | [偶数进制的吸收与四进制核心环的排除](even-core-absorption.zh-CN.md) |
| [Two-phase buffers with a finite head and a periodic tail](eventual-temporal-buffers.md) | [有限首段和周期尾段的双阶段缓冲](eventual-temporal-buffers.zh-CN.md) |
| [Last-digit-one plateaus: exact compression and an unbounded carry obstruction](one-digit-plateaus.md) | [末位为 1 的平台段的精确压缩与无界进位障碍](one-digit-plateaus.zh-CN.md) |
| [Exact backward languages for nonbinary plateaus](plateau-backward-languages.md) | [非二进制平台段的精确反向语言](plateau-backward-languages.zh-CN.md) |
| [Uniform plateau termination in bases three and five](plateau-boundary-termination.md) | [三进制和五进制中平台段的一致终止性](plateau-boundary-termination.zh-CN.md) |
| [Acceptance-aware pruning of raw plateau image prefixes](raw-plateau-acceptance.md) | [利用接受条件对原始平台段像前缀剪枝](raw-plateau-acceptance.zh-CN.md) |
| [A bounded carry window from six consecutive raw plateau predecessors](raw-plateau-carry-depth.md) | [由六个连续原始平台段前驱得到有界进位窗口](raw-plateau-carry-depth.zh-CN.md) |
| [Exact eleven-predecessor completions beyond decision depth two](raw-plateau-completion.md) | [判定深度 2 以外的精确十一层前驱补全](raw-plateau-completion.zh-CN.md) |
| [Exact seed selection, a twelve-predecessor counterexample, and the deepest carry frontier](raw-plateau-history.md) | [精确起点选择、十二层前驱反例与最深进位边界](raw-plateau-history.zh-CN.md) |
| [Reachable plateau carries: a radial quotient and long false stability](reachable-plateau-carries.md) | [可达平台段进位的径向商与长期假稳定](reachable-plateau-carries.zh-CN.md) |
| [Short absorption phases and a universal reset identity](short-absorption-core-dynamics.md) | [短吸收阶段与通用重置恒等式](short-absorption-core-dynamics.zh-CN.md) |
| [Stationary radial buffers give unbounded finite plateaus](stationary-plateau-buffers.md) | [平稳径向缓冲区给出长度无上界的有限平台段](stationary-plateau-buffers.zh-CN.md) |
| [A three-phase radial buffer gives unbounded finite plateaus in base six](temporal-plateau-buffers.md) | [三阶段径向缓冲区在六进制中产生任意长的有限平台段](temporal-plateau-buffers.zh-CN.md) |
| [Residue obstructions and long return periods for uniform plateau buffers](uniform-buffer-arithmetic.md) | [一致平台缓冲区的剩余类障碍与长返回周期](uniform-buffer-arithmetic.zh-CN.md) |
| [Independent review of uniform plateau buffers](uniform-plateau-buffers-review.md) | [对一致平台缓冲区的独立复核](uniform-plateau-buffers-review.zh-CN.md) |
| [Constant-center inflation defeats fixed history plus the seed residue](uniform-plateau-buffers.md) | [常值中心的膨胀使固定历史与起点剩余类的组合失效](uniform-plateau-buffers.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 17 · Auxiliary maps and stationary carries

| English | 简体中文 |
|---|---|
| [Stationary auxiliary rays in every even base](auxiliary-even-stationarity.md) | [任意偶数进制中的平稳辅助射线](auxiliary-even-stationarity.zh-CN.md) |
| [An obstruction to stationary center growth in base nineteen](auxiliary-growth-returns.md) | [十九进制中平稳中心增长的障碍](auxiliary-growth-returns.zh-CN.md) |
| [Exact fixed heads from auxiliary Q into compressed P](auxiliary-head-embeddings.md) | [从辅助映射 Q 到压缩映射 P 的固定首段](auxiliary-head-embeddings.zh-CN.md) |
| [Exact image restrictions for the auxiliary map](auxiliary-image-restrictions.md) | [辅助映射的精确像约束](auxiliary-image-restrictions.zh-CN.md) |
| [Stationary auxiliary rays in every odd base](auxiliary-stationary-rays.md) | [任意奇数进制中的平稳辅助射线](auxiliary-stationary-rays.zh-CN.md) |
| [Sharp three-map entry at every admissible width in base 1535](base1535-growth.md) | [1535 进制任意允许位数下的最优三步进入界](base1535-growth.zh-CN.md) |
| [A uniform finite exit bound for an actual base-nineteen head](base19-finite-head-exit.md) | [十九进制实际首段退出时间的统一有限上界](base19-finite-head-exit.zh-CN.md) |
| [Exactly three full traversals of the base-19 four-cycle are possible](base19-nonstationary-cycle-bound.md) | [十九进制的四步循环最多可完整走三遍](base19-nonstationary-cycle-bound.zh-CN.md) |
| [A persistent base-nineteen head forces the stationary block](base19-persistent-head-stability.md) | [十九进制中持续存在的首段必然产生平稳块](base19-persistent-head-stability.zh-CN.md) |
| [Exact stationary growth obstruction in base 767](base767-growth.md) | [767 进制中平稳增长的精确障碍](base767-growth.zh-CN.md) |
| [A sharp three-map delay at arbitrarily large widths in base 767](base767-sharp-delay.md) | [767 进制任意大位数下可达到的三步延迟](base767-sharp-delay.zh-CN.md) |
| [Carry Structures in Retained-Width Reverse-and-Add Systems](carry-structures-research-paper.md) | [保留位数的反转相加系统中的进位结构](carry-structures-research-paper.zh-CN.md) |
| [Prime-Power Families and Finite Temporal Classification](carry-structures-research-supplement.md) | [素数幂族与有限时间分类](carry-structures-research-supplement.zh-CN.md) |
| [Exact spatial interfaces and an obstruction to every fixed-radius time state](center-carry-summary-review.md) | [精确空间接口与任意固定半径时间状态的障碍](center-carry-summary-review.zh-CN.md) |
| [Exact center interfaces and stationary boundary retention](center-carry-summary.md) | [精确中心接口与平稳边界的保持](center-carry-summary.zh-CN.md) |
| [Even-base auxiliary growth: complete padding branches and finite searches](even-auxiliary-growth.md) | [偶数进制辅助增长的全部填充分支与有限搜索](even-auxiliary-growth.zh-CN.md) |
| [A finite spatial monoid for exact inner carry provenance](inner-carry-summary-monoid.md) | [精确追溯内部进位的有限空间幺半群](inner-carry-summary-monoid.zh-CN.md) |
| [Exact center padding in base nineteen](nineteen-center-padding.md) | [十九进制中的精确中心填充](nineteen-center-padding.zh-CN.md) |
| [Stationary growth obstructions beyond base nineteen](odd-auxiliary-growth.md) | [十九进制以外的平稳增长障碍](odd-auxiliary-growth.zh-CN.md) |
| [Exact one-step predecessor languages in every positive odd base](odd-stationary-preimages.md) | [所有正奇数进制中的精确一步前驱语言](odd-stationary-preimages.zh-CN.md) |
| [Summary dwell bounds and an actual-image terminal head](odd-summary-dwell-and-head-trap.md) | [摘要状态的停留时间界与实际像的终端首段](odd-summary-dwell-and-head-trap.zh-CN.md) |
| [Exact one-predecessor refinement of the summary relation](odd-summary-image-provenance.md) | [摘要关系的精确单前驱细化](odd-summary-image-provenance.zh-CN.md) |
| [Independent audit of the exact one-step summary relation](odd-summary-successor-language-review.md) | [对精确一步摘要关系的独立复核](odd-summary-successor-language-review.zh-CN.md) |
| [An exact one-step relation for odd-base carry summaries](odd-summary-successor-language.md) | [奇数进制进位摘要的精确一步关系](odd-summary-successor-language.zh-CN.md) |
| [Two-predecessor witnesses: the two missing edges survive](odd-summary-two-predecessor-witnesses.md) | [双前驱见证中两条缺失的边均可保留](odd-summary-two-predecessor-witnesses.zh-CN.md) |
| [Exact spatial padding and finite-center dynamics in base six](senary-center-dynamics.md) | [六进制中的精确空间填充与有限中心动力学](senary-center-dynamics.zh-CN.md) |
| [Arithmetic classification of stationary radial carry rays](stationary-arithmetic-classification.md) | [平稳径向进位射线的算术分类](stationary-arithmetic-classification.zh-CN.md) |
| [A stationary buffer in every base congruent to four modulo six](stationary-base-family.md) | [每个模 6 余 4 的进制中的平稳缓冲区](stationary-base-family.zh-CN.md) |
| [Exact finite-center gates for stationary prefix jumps](stationary-block-repair-gate.md) | [平稳前缀跳跃的精确有限中心条件](stationary-block-repair-gate.zh-CN.md) |
| [Exact repair of the first stationary-prefix defect](stationary-defect-repair-gate.md) | [首个平稳前缀缺陷的精确修复](stationary-defect-repair-gate.zh-CN.md) |
| [Exact dynamics for two growing digit runs](two-front-dynamics.md) | [两个增长数位段的精确动力学](two-front-dynamics.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 18 · Critical prefixes and ancestry

| English | 简体中文 |
|---|---|
| [The compact constructor cannot acquire one more predecessor](compact-constructor-ancestry-obstruction.md) | [紧凑构造无法再向前延伸一步](compact-constructor-ancestry-obstruction.zh-CN.md) |
| [A sharp ancestry ceiling for compact critical-entry prefixes](compact-prefix-ancestry-ceiling.md) | [紧凑临界入口前缀的前驱深度最优上界](compact-prefix-ancestry-ceiling.zh-CN.md) |
| [Compact actual-image jumps of unbounded size](compact-unbounded-critical-jumps.md) | [紧凑构造中无界的实际像跳跃](compact-unbounded-critical-jumps.zh-CN.md) |
| [Critical Q heads: complete branches, image rigidity, and a base-122 exception](critical-head-defects.md) | [临界 Q 首段的全部分支、像的刚性与 122 进制的例外](critical-head-defects.zh-CN.md) |
| [Delayed stripping in eight further critical odd bases](critical-odd-growth.md) | [另外八个临界奇数进制中的延迟剥离](critical-odd-growth.zh-CN.md) |
| [Every critical-prefix intermediate has a compatible two-step orbit](critical-prefix-actual-two-step-attainment.md) | [每个临界前缀的中间态都有相容的两步轨道](critical-prefix-actual-two-step-attainment.zh-CN.md) |
| [Critical-prefix entry languages and lost temporal information](critical-prefix-entry-languages.md) | [临界前缀的进入语言与丢失的时间信息](critical-prefix-entry-languages.zh-CN.md) |
| [Exact intermediate words at the first critical prefix](critical-prefix-two-predecessor-projection.md) | [首次出现临界前缀时的精确中间数位串](critical-prefix-two-predecessor-projection.zh-CN.md) |
| [Independent audit of the eventual eight-map affine classification](eventual-early-kernel-events-review.md) | [对最终八映射仿射分类的独立复核](eventual-early-kernel-events-review.zh-CN.md) |
| [Eventual periodicity and an exact eight-map kernel classification](eventual-early-kernel-events.md) | [最终周期性与八映射核的精确分类](eventual-early-kernel-events.zh-CN.md) |
| [Exact deeper predecessor products and failures of inherited strips](odd-deeper-preimage-transfer.md) | [更深层前驱的精确乘积与继承条带的失效](odd-deeper-preimage-transfer.zh-CN.md) |
| [Two integer heights for arbitrary fixed inverse depth](odd-depth-transfer-invariants.md) | [任意固定逆向深度的两个整数高度](odd-depth-transfer-invariants.zh-CN.md) |
| [Ancestry ceilings and persistent-head stability](odd-kernel-ancestry-and-head-stability-continuation.md) | [前驱深度上界与持续首段的稳定性](odd-kernel-ancestry-and-head-stability-continuation.zh-CN.md) |
| [Compatible centers, compact critical jumps, and a persistent second pair](odd-kernel-compatible-center-continuation.md) | [相容中心、紧凑临界跳跃与持续的第二对](odd-kernel-compatible-center-continuation.zh-CN.md) |
| [Head drift, two-predecessor edges, and critical-prefix entry languages](odd-kernel-dwell-provenance-continuation.md) | [首段漂移、双前驱边与临界前缀的进入语言](odd-kernel-dwell-provenance-continuation.zh-CN.md) |
| [Sparse early K3 events: independent proof and controls](odd-kernel-early-labels-review.md) | [稀疏早期 K3 事件的独立证明与对照检验](odd-kernel-early-labels-review.zh-CN.md) |
| [Exact head carries, guarded radial evolution, and short-kernel provenance](odd-kernel-head-provenance.md) | [首段的精确进位、带保护条件的径向演化与短核的来源](odd-kernel-head-provenance.zh-CN.md) |
| [Actual image provenance, block repair, and eventual early-event classes](odd-kernel-jump-provenance-continuation.md) | [实际像的来源、分块修复与最终的早期事件分类](odd-kernel-jump-provenance-continuation.zh-CN.md) |
| [Image languages, exact defect repair, and sparse early kernel events](odd-kernel-temporal-constraints-continuation.md) | [像语言、缺陷的精确修复与稀疏早期核事件](odd-kernel-temporal-constraints-continuation.zh-CN.md) |
| [Exact integer strips and four landmarks for complete second preimages](odd-live-preimage-strips.md) | [完整二阶原像的精确整数条带与四个关键点](odd-live-preimage-strips.zh-CN.md) |
| [A three-height invariant for repeated odd-base predecessors](odd-repeated-preimage-strips.md) | [奇数进制多次求前驱的三高度不变量](odd-repeated-preimage-strips.zh-CN.md) |
| [A uniform depth-three entry bound at one valuation-two critical site](odd-single-critical-depth.md) | [单个赋值为 2 的临界位置的统一三层进入界](odd-single-critical-depth.zh-CN.md) |
| [An all-width stationary-growth bound at one valuation-two critical site](odd-single-critical-growth.md) | [单个赋值为 2 的临界位置在所有位数下的平稳增长界](odd-single-critical-growth.zh-CN.md) |
| [Independent review of the two-critical all-width growth deduction](odd-two-critical-growth-completion-review.md) | [对双临界所有位数下增长推论的独立复核](odd-two-critical-growth-completion-review.zh-CN.md) |
| [From first-pulse extinction to all-width two-critical growth bounds](odd-two-critical-growth-completion.md) | [从首个脉冲消失到所有位数下的双临界增长界](odd-two-critical-growth-completion.zh-CN.md) |
| [Two valuation-two critical sites: reset observations and an unresolved case](odd-two-critical-reset-observations.md) | [两个赋值为 2 的临界位置、重置现象与一个未决情形](odd-two-critical-reset-observations.zh-CN.md) |
| [Two-critical entry: a two-row reset and one remaining interval](odd-two-critical-reset.md) | [双临界进入的两行重置与剩余区间](odd-two-critical-reset.zh-CN.md) |
| [Actual short kernels can gain two stationary pairs in one map](short-kernel-prefix-jumps.md) | [实际短核可在一次映射中增加两个平稳数位对](short-kernel-prefix-jumps.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 19 · Valuation three and finite centers

| English | 简体中文 |
|---|---|
| [Independent review of the actual fifth-entry construction](odd-valuation-three-actual-fifth-entry-review.md) | [对实际第五次进入构造的独立复核](odd-valuation-three-actual-fifth-entry-review.zh-CN.md) |
| [An actual fifth-map first entry in base 224691](odd-valuation-three-actual-fifth-entry.md) | [224691 进制中实际在第五次映射时首次进入](odd-valuation-three-actual-fifth-entry.zh-CN.md) |
| [Integration audit of the exceptional finite-center completion](odd-valuation-three-center-completion-integration-audit.md) | [例外情形有限中心完整论证的综合核查](odd-valuation-three-center-completion-integration-audit.zh-CN.md) |
| [Finite-center closure and sharp entry in an exceptional odd base](odd-valuation-three-center-completion-research-continuation.md) | [一个例外奇数进制中有限中心的闭合与最优进入界](odd-valuation-three-center-completion-research-continuation.zh-CN.md) |
| [Separate review of the exceptional finite-center completion](odd-valuation-three-center-completion-review.md) | [例外情形有限中心完整论证的单独复核](odd-valuation-three-center-completion-review.zh-CN.md) |
| [Independent review of the finite center-return graph reduction](odd-valuation-three-center-return-reduction-review.md) | [对有限中心返回图约化的独立复核](odd-valuation-three-center-return-reduction-review.zh-CN.md) |
| [Reducing stationary growth to a finite three-digit return graph](odd-valuation-three-center-return-reduction.md) | [将平稳增长约化为有限三位返回图](odd-valuation-three-center-return-reduction.zh-CN.md) |
| [Mathematical review of the base-224691 exception](odd-valuation-three-exceptional-depth-review.md) | [对 224691 进制例外的数学复核](odd-valuation-three-exceptional-depth-review.zh-CN.md) |
| [A complete fourth predecessor and an empty fifth predecessor in base 224691](odd-valuation-three-exceptional-depth.md) | [224691 进制中完整的四阶前驱与空的五阶前驱集](odd-valuation-three-exceptional-depth.zh-CN.md) |
| [Separate review of the exceptional fourth-entry obstruction](odd-valuation-three-exceptional-fourth-entry-review.md) | [对例外情形第四次进入障碍的独立复核](odd-valuation-three-exceptional-fourth-entry-review.zh-CN.md) |
| [No fourth entry at the exceptional base's short boundary](odd-valuation-three-exceptional-fourth-entry.md) | [例外进制的短边界下无法第四次进入](odd-valuation-three-exceptional-fourth-entry.zh-CN.md) |
| [Exact minimum width and stationary growth bounds in base 224691](odd-valuation-three-exceptional-growth-completion.md) | [224691 进制的精确最小位数与平稳增长界](odd-valuation-three-exceptional-growth-completion.zh-CN.md) |
| [Independent review of the exceptional horizon-five center obstruction](odd-valuation-three-exceptional-horizon-five-centers-review.md) | [对例外情形五步中心障碍的独立复核](odd-valuation-three-exceptional-horizon-five-centers-review.zh-CN.md) |
| [Finite centers exclude fifth entry from the exceptional short width](odd-valuation-three-exceptional-horizon-five-centers.md) | [从例外短位数出发，用有限中心排除第五次进入](odd-valuation-three-exceptional-horizon-five-centers.zh-CN.md) |
| [Independent review of the valuation-three exceptional-memory theorem](odd-valuation-three-exceptional-memory-review.md) | [对赋值为 3 的异常记忆定理的独立复核](odd-valuation-three-exceptional-memory-review.zh-CN.md) |
| [Exceptional-history bounds for the valuation-three tail](odd-valuation-three-exceptional-memory.md) | [赋值为 3 的尾部的异常历史上界](odd-valuation-three-exceptional-memory.zh-CN.md) |
| [Independent review of the finite valuation-three remainder](odd-valuation-three-finite-remainder-review.md) | [对赋值为 3 的有限剩余情形的独立复核](odd-valuation-three-finite-remainder-review.zh-CN.md) |
| [Removing the finite remainder from the valuation-three four-row theorem](odd-valuation-three-finite-remainder.md) | [消去赋值为 3 的四行定理中的有限剩余情形](odd-valuation-three-finite-remainder.zh-CN.md) |
| [Integration audit of the five-row and finite-center continuation](odd-valuation-three-five-row-integration-audit.md) | [五行与有限中心后续研究的综合核查](odd-valuation-three-five-row-integration-audit.zh-CN.md) |
| [Composition review of the five-row research continuation](odd-valuation-three-five-row-paper-review.md) | [五行后续研究各部分衔接的复核](odd-valuation-three-five-row-paper-review.zh-CN.md) |
| [A sharp five-row obstruction, finite center returns, and two-critical encounters in odd bases](odd-valuation-three-five-row-research-continuation.md) | [奇数进制中的最优五行障碍、有限中心返回与双临界相遇](odd-valuation-three-five-row-research-continuation.zh-CN.md) |
| [Independent review of the D5 center family and mixed-width graph](odd-valuation-three-five-step-center-graph-review.md) | [对 D5 中心族与混合位数图的独立复核](odd-valuation-three-five-step-center-graph-review.zh-CN.md) |
| [Fifth-entry residuals and a mixed-width stationary return graph](odd-valuation-three-five-step-center-graph.md) | [第五次进入的剩余情形与混合位数平稳返回图](odd-valuation-three-five-step-center-graph.zh-CN.md) |
| [Independent review of the valuation-three formal-memory bound](odd-valuation-three-formal-memory-completion-review.md) | [对赋值为 3 的形式记忆界的独立复核](odd-valuation-three-formal-memory-completion-review.zh-CN.md) |
| [Formal and total memory bounds without antipodal symmetry](odd-valuation-three-formal-memory.md) | [缺少对径对称性时的形式记忆界与总记忆界](odd-valuation-three-formal-memory.zh-CN.md) |
| [Independent review of the large-base four-row cutoff](odd-valuation-three-four-row-cutoff-review.md) | [对大进制四行截断界的独立复核](odd-valuation-three-four-row-cutoff-review.zh-CN.md) |
| [A uniform four-row cutoff beyond the early valuation-three pulse](odd-valuation-three-four-row-cutoff.md) | [赋值为 3 的早期脉冲之后的统一四行截断界](odd-valuation-three-four-row-cutoff.zh-CN.md) |
| [Independent review of the fourth-entry center filter](odd-valuation-three-fourth-entry-center-filter-review.md) | [对第四次进入中心筛选的独立复核](odd-valuation-three-fourth-entry-center-filter-review.zh-CN.md) |
| [An exact fourth-entry center filter and a restricted width-three image](odd-valuation-three-fourth-entry-center-filter.md) | [第四次进入的精确中心筛选与受限的三位像](odd-valuation-three-fourth-entry-center-filter.zh-CN.md) |
| [Independent review of the valuation-three local and memory theorems](odd-valuation-three-local-memory-mathematical-review.md) | [对赋值为 3 的局部定理和记忆定理的独立复核](odd-valuation-three-local-memory-mathematical-review.zh-CN.md) |
| [Uniform local exclusions for valuation-three interval lengths two and three](odd-valuation-three-local-windows.md) | [赋值为 3 且区间长度为 2 或 3 时的统一局部排除](odd-valuation-three-local-windows.zh-CN.md) |
| [Independent review of selective extinction and its finite-width consequences](odd-valuation-three-mantissa-composition-review.md) | [对选择性消失及其有限位数推论的独立复核](odd-valuation-three-mantissa-composition-review.zh-CN.md) |
| [Infinitely many valuation-three bases with early P1 extinction](odd-valuation-three-mantissa-extinction.md) | [无穷多个赋值为 3 且 P1 早期消失的进制](odd-valuation-three-mantissa-extinction.zh-CN.md) |
| [A lifted memory and a parity-free four-column window](odd-valuation-three-memory-window.md) | [提升记忆与无奇偶性限制的四列窗口](odd-valuation-three-memory-window.zh-CN.md) |
| [Integration audit of selective valuation-three extinction](odd-valuation-three-selective-integration-audit.md) | [赋值为 3 的选择性消失的综合核查](odd-valuation-three-selective-integration-audit.zh-CN.md) |
| [Valuation-three tails: selective extinction and coupled obstructions](odd-valuation-three-selective-research-continuation.md) | [赋值为 3 的尾部的选择性消失与耦合障碍](odd-valuation-three-selective-research-continuation.zh-CN.md) |
| [Bounded independent review of the six-map kernel classification](odd-valuation-three-six-map-kernel-filter-review.md) | [对六映射核分类的独立有限复核](odd-valuation-three-six-map-kernel-filter-review.zh-CN.md) |
| [A uniform killed kernel and the exact limit of a six-map filter](odd-valuation-three-six-map-kernel-filter.md) | [统一消去的核与六映射筛选的确切极限](odd-valuation-three-six-map-kernel-filter.zh-CN.md) |
| [Valuation-three root survivors and a fourth-row terminal obstruction](odd-valuation-three-terminal-row-obstruction.md) | [赋值为 3 的存活根与第四行终端障碍](odd-valuation-three-terminal-row-obstruction.zh-CN.md) |
| [Independent review of the valuation-three first-site encounter](odd-valuation-three-two-critical-encounter-review.md) | [对赋值为 3 的首个位置相遇的独立复核](odd-valuation-three-two-critical-encounter-review.zh-CN.md) |
| [A usable first-site encounter for two-critical valuation-three references](odd-valuation-three-two-critical-encounter.md) | [赋值为 3 的双临界参考轨道中可用的首次位置相遇](odd-valuation-three-two-critical-encounter.zh-CN.md) |
| [Integration audit of the uniform valuation-three continuation](odd-valuation-three-uniform-integration-audit.md) | [赋值为 3 的统一后续结果的综合核查](odd-valuation-three-uniform-integration-audit.zh-CN.md) |
| [Uniform four-row extinction and non-antipodal memory control](odd-valuation-three-uniform-research-continuation.md) | [四行一致消失与非对径记忆控制](odd-valuation-three-uniform-research-continuation.zh-CN.md) |
| [Carry tables close a spatial boundary, but not temporal evolution](valthree-carry-summary-collisions.md) | [进位表能封闭空间边界，时间演化仍未闭合](valthree-carry-summary-collisions.zh-CN.md) |
| [Seven complete mixed-width center return graphs](valthree-mixed-center-census.md) | [七张完整的混合位数中心返回图](valthree-mixed-center-census.zh-CN.md) |
| [Partial stationary prefixes can grow and then erode](valthree-prefix-dynamics-exploration.md) | [部分平稳前缀可先增长再缩短](valthree-prefix-dynamics-exploration.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 20 · Higher valuations and odd bases

| English | 简体中文 |
|---|---|
| [Arithmetic pruning and complete small-base center-return exclusions](odd-center-arithmetic-research-continuation.md) | [算术剪枝与小进制中心返回的完全排除](odd-center-arithmetic-research-continuation.zh-CN.md) |
| [Exact finite center interfaces and their temporal limits](odd-center-interface-research-continuation.md) | [有限中心的精确接口及其在时间维度上的局限](odd-center-interface-research-continuation.zh-CN.md) |
| [Independent review of arithmetic pruning for center-return graphs](odd-center-return-arithmetic-review.md) | [对中心返回图算术剪枝的独立复核](odd-center-return-arithmetic-review.zh-CN.md) |
| [An arithmetic permutation behind the stationary center-return graph](odd-center-return-arithmetic.md) | [平稳中心返回图背后的算术置换](odd-center-return-arithmetic.zh-CN.md) |
| [What larger moduli and finite outer windows can determine](odd-center-return-higher-modulus-obstructions.md) | [更大的模数和有限外层窗口能确定什么](odd-center-return-higher-modulus-obstructions.zh-CN.md) |
| [Every ternary and quinary normalized core orbit terminates](odd-core-descent.md) | [三进制与五进制的归一化核心轨道全部终止](odd-core-descent.zh-CN.md) |
| [Independent review of the even-root arithmetic extensions](odd-even-root-arithmetic-extension-review.md) | [对偶根算术推广的独立复核](odd-even-root-arithmetic-extension-review.zh-CN.md) |
| [Arithmetic extensions of the even-root extinction theorem](odd-even-root-arithmetic-extension.md) | [偶根消失定理的算术推广](odd-even-root-arithmetic-extension.zh-CN.md) |
| [Carry provenance, guarded exterior evolution, and failed quotient shortcuts](odd-exterior-provenance-research-continuation.md) | [进位来源、带保护条件的外层演化与失效的商空间简化法](odd-exterior-provenance-research-continuation.zh-CN.md) |
| [A finite-center entry threshold in every favorable base equal to one modulo four](odd-finite-entry.md) | [模 4 余 1 且满足有利条件的各进制中的有限中心进入阈值](odd-finite-entry.zh-CN.md) |
| [Independent review of the higher-valuation arithmetic family and pulse obstruction](odd-higher-valuation-arithmetic-pulse-obstructions-review.md) | [对高赋值算术族与脉冲障碍的独立复核](odd-higher-valuation-arithmetic-pulse-obstructions-review.zh-CN.md) |
| [A valuation-three arithmetic family and a bounded-memory pulse obstruction](odd-higher-valuation-arithmetic-pulse-obstructions.md) | [赋值为 3 的算术族与有界记忆的脉冲障碍](odd-higher-valuation-arithmetic-pulse-obstructions.zh-CN.md) |
| [Actual fourth entry and an exact conditional bound in base 3507](odd-higher-valuation-entries.md) | [3507 进制的实际第四次进入与精确条件界](odd-higher-valuation-entries.zh-CN.md) |
| [Integration audit of higher odd valuations](odd-higher-valuation-integration-audit.md) | [高阶奇赋值结果的综合核查](odd-higher-valuation-integration-audit.zh-CN.md) |
| [Independent review of the higher-valuation continuation](odd-higher-valuation-paper-review.md) | [对高赋值后续研究的独立复核](odd-higher-valuation-paper-review.zh-CN.md) |
| [Higher odd valuations: local exclusions and a shorter finite source](odd-higher-valuation-research-continuation.md) | [高阶奇赋值下的局部排除与较短有限起点](odd-higher-valuation-research-continuation.zh-CN.md) |
| [Independent review of minimum width in base 3507 and a general boundary criterion](odd-higher-valuation-short-entry-review.md) | [对 3507 进制最小位数与一般边界判据的独立复核](odd-higher-valuation-short-entry-review.zh-CN.md) |
| [A shorter-than-stationary source and exact growth bound in base 3507](odd-higher-valuation-short-entry.md) | [3507 进制中比平稳情形更短的起点与精确增长界](odd-higher-valuation-short-entry.zh-CN.md) |
| [Finite centers for every odd interval word](odd-interval-centers.md) | [每个奇数区间数位串的有限中心](odd-interval-centers.zh-CN.md) |
| [Dyadic interval pulses in every stationary-positive odd base](odd-interval-pulses.md) | [所有满足平稳正性条件的奇数进制中的二进区间脉冲](odd-interval-pulses.zh-CN.md) |
| [Actual three-map entry at every sufficiently large width in a dyadic family](odd-late-center-words.md) | [一个二进族在所有充分大位数下的实际三映射进入](odd-late-center-words.zh-CN.md) |
| [Three-map finite entry in infinitely many odd bases](odd-late-critical.md) | [无穷多个奇数进制中的三映射有限进入](odd-late-critical.zh-CN.md) |
| [An all-base growth obstruction for noncritical odd Q rays](odd-noncritical-growth.md) | [所有进制中非临界奇 Q 射线的增长障碍](odd-noncritical-growth.zh-CN.md) |
| [Counting ordinary Lychrel numbers by length in bases 13 and 197](odd-one-run-counts.md) | [按位数计数 13 与 197 进制中的普通利克瑞尔数](odd-one-run-counts.zh-CN.md) |
| [A second-pair restriction on a persistent head](odd-persistent-head-second-pair.md) | [持续首段对第二对数位的限制](odd-persistent-head-second-pair.zh-CN.md) |
| [At most four intermediate words in the rigid odd-base case](odd-rigid-depth-pulses.md) | [刚性奇数进制情形下至多四个中间数位串](odd-rigid-depth-pulses.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 21 · Pulse memory, roots and contacts

| English | 简体中文 |
|---|---|
| [Unit-gap cancellation and odd Fourier support in pulse memory](odd-pulse-adaptive-memory-bound.md) | [脉冲记忆中的单位间隔抵消与奇频傅里叶支集](odd-pulse-adaptive-memory-bound.zh-CN.md) |
| [Half-character factorization and a weighted exceptional-gap budget](odd-pulse-adaptive-memory-half-character.md) | [半特征标分解与异常间隔的加权上界](odd-pulse-adaptive-memory-half-character.zh-CN.md) |
| [Boundary contacts and a sublinear exceptional-history bound](odd-pulse-boundary-contact-constraints.md) | [边界接触与异常历史的次线性上界](odd-pulse-boundary-contact-constraints.zh-CN.md) |
| [Independent review of boundary contacts and exceptional-gap counting](odd-pulse-boundary-contact-review.md) | [对边界接触和异常间隔计数的独立复核](odd-pulse-boundary-contact-review.zh-CN.md) |
| [Independent review of half-character memory and weighted gap lengths](odd-pulse-budget-memory-review-half.md) | [对半特征标记忆与加权间隔长度的独立复核](odd-pulse-budget-memory-review-half.zh-CN.md) |
| [Independent review of adaptive pulse memory and the general cover budget](odd-pulse-budget-memory-review.md) | [对自适应脉冲记忆与一般覆盖上界的独立复核](odd-pulse-budget-memory-review.zh-CN.md) |
| [A general memory budget and exact finite pulse bridges](odd-pulse-budgeted-finite-bridge.md) | [一般记忆上界与精确的有限脉冲桥](odd-pulse-budgeted-finite-bridge.zh-CN.md) |
| [A centered congruence criterion for even signed-root extinction](odd-pulse-centered-root-criterion.md) | [偶数有符号根消失的居中同余判据](odd-pulse-centered-root-criterion.zh-CN.md) |
| [Independent review of the pulse cocycle, fiber recovery, and divisor obstruction](odd-pulse-cocycle-and-recovery-review.md) | [对脉冲余循环、纤维恢复与因子障碍的独立复核](odd-pulse-cocycle-and-recovery-review.zh-CN.md) |
| [Linking the critical pulse cocycle to its compulsory root visit](odd-pulse-critical-root-cocycle.md) | [临界脉冲余循环与必经根位置的联系](odd-pulse-critical-root-cocycle.zh-CN.md) |
| [A uniform obstruction to double predecessors of an odd critical pulse](odd-pulse-double-preimages.md) | [奇临界脉冲存在双前驱的统一障碍](odd-pulse-double-preimages.zh-CN.md) |
| [Two interior columns recover exact scalar lifting](odd-pulse-fiber-recovery.md) | [用两个内部列恢复精确的标量提升](odd-pulse-fiber-recovery.zh-CN.md) |
| [Independent review of four column paired avoidance and endpoints](odd-pulse-four-column-paired-endpoints-review.md) | [对四列成对避开条件及端点的独立复核](odd-pulse-four-column-paired-endpoints-review.zh-CN.md) |
| [Four-column paired avoidance: endpoint exclusion and a new infinite family](odd-pulse-four-column-paired-endpoints.md) | [四列成对避开的端点排除与一个新无穷族](odd-pulse-four-column-paired-endpoints.zh-CN.md) |
| [Proof audit of the lifted memory, occupancy atlas, and root obstruction](odd-pulse-lift-atlas-audit.md) | [提升记忆、占用图谱与根障碍的证明核查](odd-pulse-lift-atlas-audit.zh-CN.md) |
| [An integer memory bound through pulse-tail endpoints](odd-pulse-lifted-memory.md) | [通过脉冲尾部端点得到整数记忆上界](odd-pulse-lifted-memory.zh-CN.md) |
| [Independent column review of the pulse-memory reduction](odd-pulse-memory-column-review.md) | [对脉冲记忆约化的独立逐列复核](odd-pulse-memory-column-review.zh-CN.md) |
| [Memory through endpoints and the arithmetic of pulse extinction](odd-pulse-memory-research-continuation.md) | [经过端点的记忆与脉冲消失的算术条件](odd-pulse-memory-research-continuation.zh-CN.md) |
| [Independent review of the one-row pulse reduction](odd-pulse-memory-review.md) | [对单行脉冲约化的独立复核](odd-pulse-memory-review.zh-CN.md) |
| [The remaining two-critical pulse as a one-row carry automaton](odd-pulse-memory.md) | [用单行进位自动机描述剩余的双临界脉冲](odd-pulse-memory.zh-CN.md) |
| [A base-four digit cocycle for the root-arithmetic pulse problem](odd-pulse-root-arithmetic-cocycle.md) | [根算术脉冲问题的四进制数位余循环](odd-pulse-root-arithmetic-cocycle.zh-CN.md) |
| [Why actual root membership is essential to pulse endpoint exclusion](odd-pulse-root-orbit-obstruction.md) | [排除脉冲端点为何必须验证实际的根归属](odd-pulse-root-orbit-obstruction.zh-CN.md) |
| [What the mandatory root visit does to pulse occupancy](odd-pulse-root-visit-occupancy.md) | [必经根位置对脉冲占用的影响](odd-pulse-root-visit-occupancy.zh-CN.md) |
| [Root windows, signed carry memory, and uniform extinction in an infinite odd-base family](odd-pulse-root-window-research-continuation.md) | [根窗口、有符号进位记忆与无穷奇数进制族中的一致消失](odd-pulse-root-window-research-continuation.zh-CN.md) |
| [Independent review of the signed-root window arguments](odd-pulse-root-window-review.md) | [对有符号根窗口论证的独立复核](odd-pulse-root-window-review.zh-CN.md) |
| [Two-column root barriers and long local windows in odd bases](odd-pulse-root-window.md) | [奇数进制中的两列根障碍与长局部窗口](odd-pulse-root-window.zh-CN.md) |
| [Review of the scalar-memory research paper](odd-pulse-scalar-paper-review.md) | [标量记忆研究论文的复核](odd-pulse-scalar-paper-review.zh-CN.md) |
| [Exact scalar projection up to the first pulse-tail boundary](odd-pulse-scalar-projection.md) | [直到脉冲尾部首个边界的精确标量投影](odd-pulse-scalar-projection.zh-CN.md) |
| [Scalar memory and conditional extinction in an odd-base carry tail](odd-pulse-scalar-research-paper.md) | [奇数进制进位尾部的标量记忆与条件消失](odd-pulse-scalar-research-paper.zh-CN.md) |
| [Independent review of the scalar pulse projection and logarithmic transient](odd-pulse-scalar-transient-review.md) | [对标量脉冲投影和对数级暂态的独立复核](odd-pulse-scalar-transient-review.zh-CN.md) |
| [Odd-root windows compatible with the actual centered memory band](odd-root-centered-compatibility.md) | [与实际居中记忆带相容的奇根窗口](odd-root-centered-compatibility.zh-CN.md) |
| [Independent review of centered and exact-memory odd-root windows](odd-root-exact-memory-review.md) | [对居中记忆与精确记忆奇根窗口的独立复核](odd-root-exact-memory-review.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 22 · Character sums, conductors and orbits

| English | 简体中文 |
|---|---|
| [Independent review of the 2^44 antipodal cutoff composition](odd-pulse-antipodal-cutoff-review.md) | [对 2^44 对径截断界组合推导的独立复核](odd-pulse-antipodal-cutoff-review.zh-CN.md) |
| [A lower cutoff from the robust antipodal extinction region](odd-pulse-antipodal-cutoff.md) | [从稳定的对径消失区域得到更低的截断界](odd-pulse-antipodal-cutoff.zh-CN.md) |
| [Integration audit of the balanced orbit pulse theorem](odd-pulse-balanced-integration-audit.md) | [平衡轨道脉冲定理的综合核查](odd-pulse-balanced-integration-audit.zh-CN.md) |
| [Independent review of the punctured balanced orbit-cover theorem](odd-pulse-balanced-orbit-cover-review.md) | [对去点平衡轨道覆盖定理的独立复核](odd-pulse-balanced-orbit-cover-review.zh-CN.md) |
| [Balanced orbit counts prove uniform extinction above an explicit cutoff](odd-pulse-balanced-orbit-cover.md) | [由平衡轨道计数证明显式截断界以上的一致消失](odd-pulse-balanced-orbit-cover.zh-CN.md) |
| [Balanced orbit counts and uniform odd base pulse extinction](odd-pulse-balanced-research-continuation.md) | [平衡轨道计数与奇数进制脉冲的一致消失](odd-pulse-balanced-research-continuation.zh-CN.md) |
| [Independent review of the analytic formal-memory estimate](odd-pulse-character-bound-review.md) | [对形式记忆解析估计的独立复核](odd-pulse-character-bound-review.zh-CN.md) |
| [A character bound for formal pulse memory](odd-pulse-character-bound.md) | [形式脉冲记忆的特征标界](odd-pulse-character-bound.zh-CN.md) |
| [Integration audit: character bounds and global pulse extinction](odd-pulse-character-integration-audit.md) | [特征标界与全局脉冲消失的综合核查](odd-pulse-character-integration-audit.zh-CN.md) |
| [Character sums, sparse exceptional carries, and global pulse extinction](odd-pulse-character-research-continuation.md) | [特征标和、稀疏异常进位与全局脉冲消失](odd-pulse-character-research-continuation.zh-CN.md) |
| [Integration audit: conductor and antipodal pulse research](odd-pulse-conductor-integration-audit.md) | [导子与对径脉冲研究的综合核查](odd-pulse-conductor-integration-audit.zh-CN.md) |
| [Independent review of conductor absorption and valuation-filtered gaps](odd-pulse-conductor-refinement-review.md) | [对导子吸收与赋值筛选间隔的独立复核](odd-pulse-conductor-refinement-review.zh-CN.md) |
| [Conductor absorption and lower uniform pulse-extinction cutoffs](odd-pulse-conductor-refinement.md) | [导子吸收与更低的脉冲一致消失截断界](odd-pulse-conductor-refinement.zh-CN.md) |
| [Conductor compensation, antipodal extinction regions, and short-orbit obstructions](odd-pulse-conductor-research-continuation.md) | [导子补偿、对径消失区域与短轨道障碍](odd-pulse-conductor-research-continuation.zh-CN.md) |
| [Independent review of local phases and the 8389 extinction family](odd-pulse-local-phase-arithmetic-review.md) | [对局部相位与 8389 消失族的独立复核](odd-pulse-local-phase-arithmetic-review.zh-CN.md) |
| [Local phase compatibility for odd-root pulse arithmetic](odd-pulse-local-phase-arithmetic.md) | [奇根脉冲算术的局部相位相容性](odd-pulse-local-phase-arithmetic.zh-CN.md) |
| [Long stationary orbits force pulse extinction in either root parity](odd-pulse-long-orbit-extinction.md) | [两种根奇偶性下长平稳轨道均迫使脉冲消失](odd-pulse-long-orbit-extinction.zh-CN.md) |
| [Independent review of the long-orbit extinction route](odd-pulse-long-orbit-review.md) | [对长轨道消失证明路线的独立复核](odd-pulse-long-orbit-review.zh-CN.md) |
| [Second independent review of long-orbit pulse extinction](odd-pulse-long-orbit-secondary-review.md) | [对长轨道脉冲消失的第二次独立复核](odd-pulse-long-orbit-secondary-review.zh-CN.md) |
| [Independent review of the budget theorem and nine raw pulse bridges](odd-pulse-residual-arithmetic-bridge-review.md) | [对上界定理与九个原始脉冲桥的独立复核](odd-pulse-residual-arithmetic-bridge-review.zh-CN.md) |
| [Independent review of the bounded order classification and mixed family](odd-pulse-residual-arithmetic-review.md) | [对有界阶分类与混合族的独立复核](odd-pulse-residual-arithmetic-review.zh-CN.md) |
| [A complete bounded-order classification and a mixed-prime extinction family](odd-pulse-residual-arithmetic.md) | [有界阶的完整分类与混合素数消失族](odd-pulse-residual-arithmetic.zh-CN.md) |
| [Integration audit of the lower cutoff and bounded order classification](odd-pulse-residual-integration-audit.md) | [更低截断界与有界阶分类的综合核查](odd-pulse-residual-integration-audit.zh-CN.md) |
| [Uniform pulse extinction at a lower cutoff and a complete bounded order classification](odd-pulse-residual-research-continuation.md) | [更低截断界下的脉冲一致消失与有界阶的完整分类](odd-pulse-residual-research-continuation.zh-CN.md) |
| [Independent review of the robust four-interval extinction region](odd-pulse-robust-interval-union-review.md) | [对四区间稳定消失区域的独立复核](odd-pulse-robust-interval-union-review.zh-CN.md) |
| [A four-interval robust extinction region and exact half-orbit counting](odd-pulse-robust-interval-union.md) | [四区间稳定消失区域与半轨道的精确计数](odd-pulse-robust-interval-union.zh-CN.md) |
| [A finite-cover attempt for short odd-root orbits](odd-pulse-short-orbit-cover-attempt.md) | [奇根短轨道的有限覆盖尝试](odd-pulse-short-orbit-cover-attempt.zh-CN.md) |
| [Independent review of the short-orbit cover obstructions](odd-pulse-short-orbit-cover-review.md) | [对短轨道覆盖障碍的独立复核](odd-pulse-short-orbit-cover-review.zh-CN.md) |
| [Integration audit for arithmetic support and finite fatal words](odd-pulse-short-orbit-integration-audit.md) | [算术支集与有限致死数位串的综合核查](odd-pulse-short-orbit-integration-audit.zh-CN.md) |
| [Independent review of the paired-avoidance family](odd-pulse-short-orbit-paired-avoidance-review.md) | [对成对避开数族的独立复核](odd-pulse-short-orbit-paired-avoidance-review.zh-CN.md) |
| [Paired avoidance survives positivity and the required odd half-period](odd-pulse-short-orbit-paired-avoidance.md) | [正性条件与指定奇数半周期下仍可成对避开](odd-pulse-short-orbit-paired-avoidance.zh-CN.md) |
| [Arithmetic support and finite fatal words for odd base pulse extinction](odd-pulse-short-orbit-research-continuation.md) | [奇数进制脉冲消失的算术支集与有限致死数位串](odd-pulse-short-orbit-research-continuation.zh-CN.md) |
| [Short odd-root orbits: surviving languages and a necessary packing bound](odd-pulse-short-orbit-symbolic-obstructions.md) | [奇根短轨道的存活语言与必要的填充界](odd-pulse-short-orbit-symbolic-obstructions.zh-CN.md) |
| [Independent review of short-orbit symbolic obstructions and packing](odd-pulse-short-orbit-symbolic-review.md) | [对短轨道符号障碍和填充的独立复核](odd-pulse-short-orbit-symbolic-review.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Topic 23 · Pulse extinction and finite covers

| English | 简体中文 |
|---|---|
| [Independent review of the two-critical prime-power family](odd-prime-power-families-review.md) | [对双临界素数幂族的独立复核](odd-prime-power-families-review.zh-CN.md) |
| [Two critical sites at every dyadic valuation](odd-prime-power-families.md) | [任意 2 进赋值下的两个临界位置](odd-prime-power-families.zh-CN.md) |
| [Exploratory tails at large prime-power parameters](odd-prime-pulse-tail-observations.md) | [大素数幂参数下尾部的初步考察](odd-prime-pulse-tail-observations.zh-CN.md) |
| [Integration audit of complete pulse extinction and all-width growth](odd-pulse-completion-integration-audit.md) | [脉冲完全消失与所有位数下增长的综合核查](odd-pulse-completion-integration-audit.zh-CN.md) |
| [Independent review of the complete pulse and stationary-growth paper](odd-pulse-completion-paper-review.md) | [对脉冲与平稳增长完整论文的独立复核](odd-pulse-completion-paper-review.zh-CN.md) |
| [Complete two-critical pulse extinction and all-width stationary growth](odd-pulse-completion-research-continuation.md) | [双临界脉冲的完全消失与所有位数下的平稳增长](odd-pulse-completion-research-continuation.zh-CN.md) |
| [An exact occupancy atlas for the boundary-free odd pulse tail](odd-pulse-extinction-atlas.md) | [无边界奇脉冲尾部的精确占用图谱](odd-pulse-extinction-atlas.zh-CN.md) |
| [Independent review of the infinite-family pulse-extinction composition](odd-pulse-family-extinction-review.md) | [对无穷族脉冲消失组合证明的独立复核](odd-pulse-family-extinction-review.zh-CN.md) |
| [Uniform pulse extinction in an infinite odd base family](odd-pulse-family-extinction.md) | [一族无穷多个奇数进制中脉冲的一致消失](odd-pulse-family-extinction.zh-CN.md) |
| [Independent review of even-root bounded orders and either-parity closure](odd-pulse-finite-arithmetic-even-orders-review.md) | [对偶根有界阶与两种奇偶情形闭合性的独立复核](odd-pulse-finite-arithmetic-even-orders-review.zh-CN.md) |
| [Complete small even-root orders and arithmetic exclusions for the finite cover](odd-pulse-finite-arithmetic-even-orders.md) | [偶根小阶的完整分类与有限覆盖的算术排除](odd-pulse-finite-arithmetic-even-orders.zh-CN.md) |
| [Independent radial verification of the complete finite pulse cover](odd-pulse-finite-cover-review.md) | [对完整有限脉冲覆盖的独立径向验证](odd-pulse-finite-cover-review.zh-CN.md) |
| [An exhaustive finite sufficient-window cover](odd-pulse-finite-cover-scan.md) | [充分窗口的穷尽式有限覆盖](odd-pulse-finite-cover-scan.zh-CN.md) |
| [Independent review of fixed-support and weighted-power extinction](odd-pulse-fixed-support-extinction-review.md) | [对固定支集与加权幂次消失结果的独立复核](odd-pulse-fixed-support-extinction-review.zh-CN.md) |
| [Eventual extinction on fixed prime support and on high prime powers](odd-pulse-fixed-support-extinction.md) | [固定素数支集与高次素数幂上的最终消失](odd-pulse-fixed-support-extinction.zh-CN.md) |
| [A logarithmic transient in the isolated odd-base pulse tail](odd-pulse-logarithmic-transient.md) | [孤立奇数进制脉冲尾部的对数级暂态](odd-pulse-logarithmic-transient.zh-CN.md) |
| [Independent review of the longer fatal language and surviving family](odd-pulse-longer-fatal-language-review.md) | [对较长致死数位串语言与存活族的独立复核](odd-pulse-longer-fatal-language-review.zh-CN.md) |
| [Longer fatal words: exact decay, finite-base clearance, and surviving antipodal families](odd-pulse-longer-fatal-language.md) | [较长致死数位串的精确衰减、有限进制排除与存活对径族](odd-pulse-longer-fatal-language.zh-CN.md) |
| [Pulse extinction for every qualifying power of 6661](odd-pulse-refined-family-extinction.md) | [满足条件的所有 6661 的幂上的脉冲消失](odd-pulse-refined-family-extinction.zh-CN.md) |
| [Independent review of the complete 6661-power extinction family](odd-pulse-refined-family-review.md) | [对完整的 6661 幂次消失族的独立复核](odd-pulse-refined-family-review.zh-CN.md) |
| [Independent arithmetic and terminal review of the balanced-cover proof](odd-pulse-same-orbit-arithmetic-balanced-review.md) | [对平衡覆盖证明的独立算术与终端复核](odd-pulse-same-orbit-arithmetic-balanced-review.zh-CN.md) |
| [Same-orbit arithmetic: squareful support and terminal phases](odd-pulse-same-orbit-arithmetic-bounds.md) | [同轨道算术中的幂满数支集与终端相位](odd-pulse-same-orbit-arithmetic-bounds.zh-CN.md) |
| [Independent review of same orbit arithmetic and terminal margins](odd-pulse-same-orbit-arithmetic-review.md) | [对同轨道算术与终端余量的独立复核](odd-pulse-same-orbit-arithmetic-review.zh-CN.md) |
| [Independent review of short-memory fatal words and the four-column region](odd-pulse-short-memory-fatal-words-review.md) | [对短记忆致死数位串与四列区域的独立复核](odd-pulse-short-memory-fatal-words-review.zh-CN.md) |
| [Short-memory fatal words and a four-column extinction region](odd-pulse-short-memory-fatal-words.md) | [短记忆致死数位串与四列消失区域](odd-pulse-short-memory-fatal-words.zh-CN.md) |
| [Targeted controls at the mandatory signed-root visit](odd-pulse-signed-root-controls.md) | [在必经的有符号根位置进行针对性对照检验](odd-pulse-signed-root-controls.zh-CN.md) |
| [A broad finite search for pulse-tail obstructions](odd-pulse-tail-range-scout.md) | [对脉冲尾部障碍的大范围有限搜索](odd-pulse-tail-range-scout.zh-CN.md) |
| [Unfinished arithmetic routes beyond the family extinction theorem](odd-pulse-unfinished-arithmetic-routes.md) | [数族消失定理之后尚未完成的算术路线](odd-pulse-unfinished-arithmetic-routes.zh-CN.md) |
| [Odd-order divisors exclude threshold-family critical pairs](odd-threshold-odd-order-obstruction.md) | [用奇数阶因子排除阈值族的临界对](odd-threshold-odd-order-obstruction.zh-CN.md) |
| [Review of the prime-power, pulse-memory, and period-ten checkpoint](prime-pulse-checkpoint-review.md) | [对素数幂、脉冲记忆和周期 10 阶段结果的复核](prime-pulse-checkpoint-review.zh-CN.md) |

[Back to topics](#browse-by-topic)

## Records in English

[Experiment log](experiments.md) · [Run archive inventory](../results/odd_pulse_threshold_scout_archive/README.md) · [Archive status](submission-status.md)
