# 问题出处、相近结果与查新边界

核对日期为 2026 年 12 月 13 日。以下把原问题、同系列已证定理、本文新增的删点问题及其形式化分开。没有据此主张全球首次、首个形式化或独立同行评议。

## 问题时间线

1. [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380)，首版 2019 年 3 月 11 日，研究给定各色边数的 Gallai 染色。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623)，首版 2019 年 10 月 30 日，改进三角形情形的量级界。用若干小配额制造障碍及按单色切分实现分布都有先例。
2. [Yan 的单作者版本](https://arxiv.org/abs/2303.10748)首版 2023 年 3 月 19 日，9 月 12 日撤回，题录指向后续合著工作。[Warwick 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)署期 2023 年 5 月 19 日，列出退化度二的问题。这只确认讲义署期。
3. [Wu 与 Yan 的合著稿](https://arxiv.org/abs/2309.05606)首版 2023 年 9 月 11 日。[第 2 页](https://arxiv.org/pdf/2309.05606v1#page=2)定义 1.3 允许零计数，要求每个更大阶、每个有序分布都存在一次精确规避实现。问题 1.5 询问有限性和增长阶，定理 1.9 在退化度二时给出从线性到 $O_H(\sqrt{k^3/\log k})$ 的界。三角形的阶由其定理 1.2 给出。
4. 未在上述资料中发现母题作者提出松链的成对公式或本文的最小删点预算。原问题已有公开历史。成对规律是系列中的具体问题，删点代价是沿同一配额问题的定量加强。

## 按结论核对

| 内容 | 最近的可核对版本 | 区别 |
|---|---|---|
| 无穷增长阶与成对公式 | [四片链 a0b6204](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c)、[五六片 0877003](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be)、[前缀递归 8c17040](https://github.com/QingCaiA/rainbow-chain-recursion/tree/8c1704040448424f5b90110119cc6fc97934f4d6)、[三角形秩 ba40547](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a) | 前缀递归已证七、八片及一般上界。三角形秩已证任意固定深度成对阶、比值趋零和一类不交并。本文复证，不以这些结果本身作新增主张。 |
| 保护引理、同类连接双列色 | [七片辅助着色，第 11 节](https://github.com/QingCaiA/rainbow-chain-recursion/blob/8c1704040448424f5b90110119cc6fc97934f4d6/PAPER.md)及[秩的降序可达性，第 5 节](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/PAPER.md) | 重用普通高度、连接、共同点和名单。第二次延伸检验保护一个点及其整张表。对所有近点直接给出 $r-1$ 个指标及双列色的局部证书，适用时无需抽取按高度排列的路径。 |
| 双重强迫与预删预算 | [三角形秩的强迫和删点](https://github.com/QingCaiA/rainbow-triangle-ranks/blob/ba405479f99763a5127a010591df27fe6e59de1a/PAPER.md)及[删除预算 b486c07](https://github.com/QingCaiA/rainbow-deletion-budgets/tree/b486c076d764ee1b247e1371da622056bca16b5c) | 前者的质量条件已足以在其参数点上推出一些增长的删点容忍量。后者对另一类图允许多种损伤并研究联合异色不交并。不能把一次质量减法归为新的原理。本文在同一个 $k,n$、同一份配额上区分两个不同的容忍量，允许公共倍数改变，覆盖一整段阶数。 |
| 删点代价上界与严格分离 | [前缀递归的实现](https://github.com/QingCaiA/rainbow-chain-recursion/blob/8c1704040448424f5b90110119cc6fc97934f4d6/Rainbow/Recursive.lean)及[递归挂接 1dbd70a](https://github.com/QingCaiA/rainbow-interface-stability/tree/1dbd70a7e80ab86d42fc76e1207bafc56f634d1d) | 前者通过固定颜色限制中央两条边，后者处理一重细分底图与挂件的共同根。本文允许重排所有配额实现，留出全部与预定删除点相接的边，核对原图余额，禁止剩余集中最窄前缀内部出现有效割点边。对最小预算给出上下匹配的整段量级及任意大倍率分离。 |
| Lean 证明 | [formal-papers-2023 的母题目录](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606)和上述系列固定提交 | 直接读到 Defs 中的 rainbowColorThreshold、DegeneracyTwo 中的 degen2_threshold_upper、degen2_finite 和 Triangle 中的 triangle_threshold_theta。这里删点预算有独立的全称实现谓词与最小性证明，母题的两个方向也按具体松链重新接上。未引入或重放 formal-papers-2023。 |

所有系列仓库的固定版本归属见 [sources.tsv](verification/sources.tsv)，日期均按 2026 年 12 月 13 日的项目版本。对五份固定提交逐项重算了日志中列出的输入摘要，同时核对了 Git 对应文件对象。只对本文收入的源码执行本轮完整重放。未把同日仓库的检索顺序视作优先权证据。

## 检索与排除

* 以题名、作者和 arXiv 号检查 arXiv、Warwick 讲义和普通网页。另组合检索 rainbow H-free、Gallai、colour distribution sequence、prescribed color class sizes、edge multiplicities、triangle chains、triangular snake、cactus、degeneracy two、vertex deletion、hitting set、transversal number、rainbow packing、anti-Ramsey、中文的逐色配额、三角形链、删点与颜色分布。
* [Trygub，2023 年 4 月 28 日](https://arxiv.org/abs/2304.14579)规定顶点的色度数序列。[Chen 与 Li，2026 年 12 月 1 日](https://arxiv.org/abs/2612.12595)由最小色度数条件推出不交彩虹奇圈。这些假设都不能直接从逐颜色全局计数得到。另排除只统计规避染色总数、只要求点对间有彩虹路径，或直接最大化给定染色中不交子图数的命题。本文先对配额全称量化，再允许自由选择该配额的实现。
* 按题名查 [OpenAlex 母文](https://openalex.org/W4386655748)并查其被引，没有返回被引题名。回溯[第一篇前作](https://openalex.org/W2921953080)和[第二篇前作](https://openalex.org/W3034771006)的被引，分别读到 10、1 条题名，两处都检回母文。Crossref 按合著稿题名的前 12 项未见对应续作。zbMATH 按 arXiv 号找到原文。Semantic Scholar 接口返回 HTTP 429，未取得引用列表。Zenodo 以 rainbow quota、rainbow triangle chain、rainbow chain、loose chains 查询，检出相关的同系列材料，未定位到该删点双侧界。只读查询，没有登记条目。
* GitHub 官方代码检索使用 rainbowColorThreshold、ChainRate.loose、rainbow H-free 加 deletion、rainbow 加 deletionLeast 等。已知存在的声明也返回零条，故改为直接读取固定提交和已知目录，未将搜索空表作为否定证据。
* 检索未覆盖所有付费全文、未公开稿件、未索引代码、改题工作或同日动态更新。公开可查部分中未确认有更早工作给出定理 1 的完整陈述。编译与内核检查不考证优先权，也不能检验研究价值。
