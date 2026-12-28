# 一次处理四列的两种十进制进位算法

[English](decimal-bytes.md) · **简体中文** · [专题索引](topics.zh-CN.md)

[196 的计算](decimal-orbit.zh-CN.md)从第零步起，记录每一步第一对不相等的位置。两种显卡程序保留的信息不同，输出的记录可以直接比较。一种保存整个整数，另一种只保存位数和一半的镜像数位和。检查点是一个普通十进制整数，两种程序都能读。

## 1. 四列之间怎样传递进位？

沿相加的方向读。记每对相对数位的和为 $q_i$，其中 $0\le q_i\le18$。第一列的输入进位为 $e\in\lbrace 0,1\rbrace$，每个字节存一个和。比较阈值写成十六进制是 `0x09090909`。

```math
W=q_0+256q_1+256^2q_2+256^3q_3,\qquad N=9(1+256+256^2+256^3).
```

整组向外进位的充要条件是 $W+e>N$。从最后一列往回看，大于九的和产生进位，小于九的和吸收进位，等于九时传递进位。因此从高位起第一个不同于九的字节决定了比较结果。只有 $W=N$ 时才需要再往前找。例如各列的和依次为 $18,9,9,7$，传入一时依次输出 $9,0,0,8$，不向外进位。

## 2. 只保存数位和

[cuda_pairs](../scripts/cuda_pairs.cu) 把 `0xf6f6f6f6` 和输入进位加到机器字上。每个字节加 $246=256-10$，于是该列的总和达到十时，机器恰好向下一个字节进位。这时余下的值就是正确的数码。其余列留下 246 到 255 之间的字节，最高位为一，表示要给低四位加十再对十六取余。修正不会越过字节边界。

因为数位和左右对称，一个 $n$ 位整数只需保存 $\lceil n/2\rceil$ 个和，越过中点时按对称位置读取。每个线程更新十六对，分成四组，从两端分别计算。位数增加时，高位一侧平移一位，最外进位成为新首位的一。最终整数用**前一步**的数位和还原，再用最后一步的数位和核对。

## 3. 保存全部数位

[cuda_orbit](../scripts/cuda_orbit.cu) 从完整的数位数组读取相对位置。每列先加 $118=128-10$，让字节最高位指示十进制进位，字节本身不会溢出。把这些最高位在机器字中左移一位，正好送至下一字节。第一次判断确定第一列，再更新三次，依次确定第二至第四列。原来的和加上传入位，再减去传出位的十倍，就得到数码。边界组逐位计算。

## 4. 验证覆盖了什么？

[Lean](../formal/DecimalBytes.lean) 证明了两种四列算法、传出进位的比较条件以及全九字的特殊性。[内核报告](../results/decimal_bytes_lean.json)记录了独立复核结果，两个核验器也都拒绝了受损证明。[Python](../scripts/decimal_bytes.py) 还用普通十进制除法核对了全部 $2\cdot19^4=260642$ 组输入。这些检查覆盖机器字内的算术。分组、中心反射、奇偶长度、连续的九、断点续算和完整的五行记录另用显卡测试。

```sh
python3 -I -B scripts/decimal_bytes.py --lean
xmake -b decimal_orbit
xmake -b cuda_orbit
xmake -b cuda_pairs
LYCHRELF_CUDA=1 python3 -B -m unittest tests.test_decimal_orbit tests.test_cuda_pairs
```

另作核对时，`cuda_pairs` 可用 `--warp` 让同一线程束通过位掩码传递进位。`cuda_orbit` 在末尾加 `--scalar` 可让每一位独立回查进位。续算时保存 `last` 后面的整数，起点参数写 `-`。新记录从局部第零步开始，拼接时共同的那一项只计一次。

```sh
build/native/cuda_pairs 196 10000 > first.txt
sed -n 's/^last //p' first.txt > point.dec
build/native/cuda_pairs - 10000 < point.dec > second.txt
build/native/cuda_orbit - 10000 < point.dec > check.txt
cmp second.txt check.txt
```
