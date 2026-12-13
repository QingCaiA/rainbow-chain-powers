# 同阶松链的删点代价

**同一个规避阈值量级，两个不同的删点量级。** 固定 $r\ge2$，考虑 $2r$ 片与 $2r+1$ 片三角形松链。两者的逐色配额阈值都是 $k^{1+1/(2r+1)}$ 阶。在这一尺度以下的一整段范围内，为了让所有彩虹副本消失，偶链所需的最小删点预算是奇链的 $\Theta_r(n/k)$ 倍。

[中文论文与证明](PAPER.md)　[定理到 Lean](CLAIMS.md)　[查新](PRIORITY.md)　[主声明](verification/statements.txt)　[干净重放](verification/check.txt)　[English](README.en.md)

## 最小预算的含义

$T_m$ 的第 $i$ 片为 $2i,2i+1,2i+2$ 上的三角形，$0\le i<m$。相邻片只共一个点，所有目标边必须全局异色。

1. 给出任意一份 $k$ 色有序非负整数配额，和为 $\binom n2$。允许某些颜色不用。
2. 可以自由选择一种 $K_n$ 染色，要求每色边数准确。
3. 可以从这个实现中删去至多 $t$ 个顶点，令余图没有彩虹 $T_m$。计数仍在完整的 $K_n$ 上核对。

保证对每份配额都能成功的最小 $t$ 记作 $d_m(k,n)$。这给出[原最小起点问题](https://arxiv.org/pdf/2309.05606v1#page=2)在起点之前的定量信息。

## 新结果

令 $S_r=4r+10$，$B_r$ 为[正文第 7 节](PAPER.md)的显式常数。对正整数 $k,n$，在

$$
 S_r k\le n,\qquad B_r n^{2r+1}\le k(S_r k)^{2r+1}
$$

的整个区间上，[intervalLaw](Rainbow/Interval.lean) 给出

| 长度 | 最小删点预算 |
|---|---|
| $2r$ | $\Theta_r(k^{r+1}/n^r)$ |
| $2r+1$ | $\Theta_r(k^{r+2}/n^{r+1})$ |

例如四片与五片分别是 $k^3/n^2$ 和 $k^4/n^3$ 阶。两行的下界由[同一份配额](Rainbow/WindowLaw.lean)同时强迫，选配额时不知道任何实现或删除集。上界[先安排保留集](Rainbow/Hollow.lean)，再用[全部遇到删除点的边](Rainbow/Filling.lean)补齐余额。

[criticalSplit](Rainbow/Contrast.lean) 更直接地说明差距。先固定任意大整数 $M$，对每个充分大的 $k$，都能找到一个 $n$ 与普通阈值同阶，满足

$$
 0<d_{2r+1}(k,n),\qquad M d_{2r+1}(k,n)<d_{2r}(k,n).
$$

结论不覆盖所有更大的 $n$。一旦到达各自的最小规避起点，相应预算就为零。

## 原阈值与前作的关系

[三角形秩的固定版本](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a)已经证明成对阶与无穷谱。[本证明](Rainbow/Spectrum.lean)从局部[保护引理](Rainbow/Protection.lean)和[前缀递归上界](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6)重新得到这两项结论。固定 $2\le r<s$、$1\le m\le2r+1$ 与 $\ell\ge2s$，有 $g(T_\ell,k)/g(T_m,k)\to0$。因此 $T_4,T_6,T_8,\ldots$ 本身就是固定有限含环图的严格分离序列。并未证明同一对中的阈值相等，也未对一般退化度二图做完整分类。

## 复现

要求 Git、Python 3.10 及以上、[固定 Lean 4.19.0](lean-toolchain) 和 [Lake 清单](lake-manifest.json) 指定的依赖。在仓库根目录执行

```sh
lake exe cache get
python verify.py --record
python examples.py
```

已有同版本编译依赖时，可用 `python verify.py --packages PATH --record` 指向含 mathlib 等九个包的目录。不要把 PATH 指向项目的编译输出。核验程序检查依赖提交和跟踪文件状态，逐模块单线程重编到空临时目录，再执行 [Audit.lean](Audit.lean) 和 [Replay.lean](Replay.lean)。[完整记录](verification/check.txt)含编译顺序、主要证明项、210 条公开定理及引理的公理输出和输入哈希。47 个模块，1,038 项不同声明，845 项内核定理声明，包括自动生成项。只使用 propext、Classical.choice、Quot.sound。重放以固定 Lean 与外部依赖为基础，不重编全部 mathlib。

[算术测试](examples.py)的[输出](verification/examples.txt)覆盖 240 组输入，用来找取整或尺度错误，不进入证明环境。没有通过有限样本推断一般公式。

QingCaiA 与 OpenAI Codex · [代码 MIT](LICENSE) · [论文及说明 CC BY 4.0](NOTICE.md) · 未经独立同行评议。
