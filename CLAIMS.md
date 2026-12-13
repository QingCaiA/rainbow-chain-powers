# 从数学结论到 Lean 声明

[正文](PAPER.md) · [主要类型原样摘录](verification/statements.txt) · [完整核验](verification/check.txt)

所有声明位于 Rainbow 或其子命名空间中。论文记号与源码的对应为 $Q$ 对应 allowance，$L_0$ 对应 cutoff，$V_0$ 对应 need，$C_*$ 对应 coefficient，$P$ 对应 factor，$S_r,B_r,D_r$ 分别对应 span、entry、loss。j=0 指奇链，j=1 指偶链。

## 原始定义和量词

| 模块 | 声明 | 核验内容 |
|---|---|---|
| Problem | [Matches](Rainbow/Problem.lean#L125) · [Graph.Copy](Rainbow/Problem.lean#L106) · [Graph.Universal](Rainbow/Problem.lean#L111) · [loose](Rainbow/Problem.lean#L134) | 一个无向边在总质量中计两次。任意标号、所有更大的阶以及允许额外边的副本。 |
| Start | [threshold](Rainbow/Start.lean#L70) · [leastThreshold](Rainbow/Start.lean#L100) | 每个正长度、正颜色数均有真实最小起点，包括低于四片的情形。 |
| Targets | [targets](Rainbow/Targets.lean#L11) | 非空链含三角形且退化度恰为二。 |
| Labels | [Inside](Rainbow/Labels.lean#L128) · [copy](Rainbow/Labels.lean#L145) · [Inside.copy](Rainbow/Labels.lean#L135) | 副本所有点在保留集内。长链截取任意前段。 |
| Deletion | [Possible](Rainbow/Deletion.lean#L10) · [deletion](Rainbow/Deletion.lean#L15) · [deletionLeast](Rainbow/Deletion.lean#L17) | 先全称选向量，再选实现与保留集。最小预算存在。 |

## 主结论

| 模块 | 声明 | 核验内容 |
|---|---|---|
| WindowLaw | [simultaneous](Rainbow/WindowLaw.lean#L90) · [windowLaw](Rainbow/WindowLaw.lean#L107) · [splitPair](Rainbow/WindowLaw.lean#L124) | 式 (3) 的整个窗口，同一份配额同时强迫任意允许删除下的两组前段。式 (4) 及 (5) 的双侧界。 |
| Interval | [intervalLaw](Rainbow/Interval.lean#L9) | 定理 1 的式 (1) 和 (2)，直接以整数 n 和 k 表述。 |
| Contrast | [criticalSplit](Rainbow/Contrast.lean#L10) | 式 (6)。固定任意倍数，对每个充分大的 k，在同一个 n 上分别对全部配额优化后仍严格分离。 |
| Spectrum | [lowerThreshold](Rainbow/Spectrum.lean#L50) · [upperThreshold](Rainbow/Spectrum.lean#L11) · [paired](Rainbow/Spectrum.lean#L68) · [everyDepth](Rainbow/Spectrum.lean#L77) · [strictSeparation](Rainbow/Spectrum.lean#L89) | 定理 2 的式 (7)、任意固定正长度的正幂次增益和实际起点的比值极限。 |
| Recursive | [universal](Rainbow/Recursive.lean#L11) · [upper](Rainbow/Recursive.lean#L29) · [vanishing](Rainbow/Recursive.lean#L48) | 沿用一般上界，量词先选实现，再排除所有更长目标。指数增益趋零。 |

## 下界的可复用部分

| 模块 | 声明 | 核验内容 |
|---|---|---|
| Run | [Run](Rainbow/Run.lean#L14) · [Clear](Rainbow/Run.lean#L86) · [Supply](Rainbow/Run.lean#L108) · [Port](Rainbow/Run.lean#L112) | 允许避点避色、两端固定且保留一色的连接。 |
| Height | [ReadyAt](Rainbow/Height.lean#L20) · [firstFailure](Rainbow/Height.lean#L72) · [profile](Rainbow/Height.lean#L97) · [Profile.gate](Rainbow/Height.lean#L119) · [Profile.hit](Rainbow/Height.lean#L138) · [terminal](Rainbow/Height.lean#L58) | 逐级检验、失败表、三角形命中和长路端点。 |
| Protection | [Raised](Rainbow/Protection.lean#L15) · [index](Rainbow/Protection.lean#L18) · [nearRaise](Rainbow/Protection.lean#L22) · [top](Rainbow/Protection.lean#L33) · [rangeIndex](Rainbow/Protection.lean#L41) · [blockRaise](Rainbow/Protection.lean#L75) · [tie](Rainbow/Protection.lean#L93) · [protectedIndices](Rainbow/Protection.lean#L110) | 引理 3。保护公共点及其色表，压缩为 r−1 个指标。 |
| Register | [register](Rainbow/Register.lean#L11) · [thin](Rainbow/Register.lean#L64) · [Gate](Rainbow/Register.lean#L106) | 给定一坐标的双重计数，删去一半后统一控制任意名单。 |
| Scan | [scan](Rainbow/Scan.lean#L9) | 每个观察点只增添一色。 |
| Compare | [compareAt](Rainbow/Compare.lean#L16) · [excluded](Rainbow/Compare.lean#L52) | 四横边检验中单向例外与反向冲突。 |
| Direct | [direct](Rainbow/Direct.lean#L9) · [fixedRanks](Rainbow/Direct.lean#L41) | 控制同一等级对的两个方向和双列色边。 |
| Dense | [bounded](Rainbow/Dense.lean#L63) | 引理 4 任意有限等级的有界度估计。 |
| RowBound | [rowBound](Rainbow/RowBound.lean#L17) · [crowd](Rainbow/RowBound.lean#L45) · [tallCost](Rainbow/RowBound.lean#L59) | 式 (11) 和高于指定度数的行数上下界。 |
| Foundation | [bridge_bad](Rainbow/Foundation.lean#L201) | 式 (12) 可补全列的失败数。 |
| Window | [reflected](Rainbow/Window.lean#L22) · [window](Rainbow/Window.lean#L48) | 长矩形中的二片连接，允许两侧上限不同。 |
| Relay | [fan](Rainbow/Relay.lean#L15) · [bottleneck](Rainbow/Relay.lean#L29) · [limited](Rainbow/Relay.lean#L77) | 引理 5 的伙伴计数。 |
| Partners | [matched](Rainbow/Partners.lean#L21) · [surround](Rainbow/Partners.lean#L64) | 引理 6 和公共点附近保留的大行。 |
| Anchor | [listed](Rainbow/Anchor.lean#L13) · [overflow](Rainbow/Anchor.lean#L37) · [paid](Rainbow/Anchor.lean#L72) · [anchor](Rainbow/Anchor.lean#L90) | 用粗上限做质量估计，按真实上限向列收费。 |
| Populations | [conflict](Rainbow/Populations.lean#L45) · [populations](Rainbow/Populations.lean#L95) · [twoArms](Rainbow/Populations.lean#L141) · [evenPop](Rainbow/Populations.lean#L157) | 通用指标冲突与奇、偶两种输入。 |

## 下界的参数与实现

| 模块 | 声明 | 核验内容 |
|---|---|---|
| Scales | [scale](Rainbow/Scales.lean#L16) · [amount](Rainbow/Scales.lean#L17) · [coefficient](Rainbow/Scales.lean#L11) · [unionSmall](Rainbow/Scales.lean#L80) · [bigRows](Rainbow/Scales.lean#L106) | 引入共同倍数，控制旧长行集合及主档点数。 |
| HierarchyAll | [centralFan](Rainbow/HierarchyAll.lean#L13) · [hierarchy](Rainbow/HierarchyAll.lean#L46) | 引理 7。质量窗口内的全部实现，按 j 决定必须保住的档。 |
| ReserveGroups | [Separated](Rainbow/ReserveGroups.lean#L7) · [places](Rainbow/ReserveGroups.lean#L10) · [fundAll](Rainbow/ReserveGroups.lean#L48) | 任意多不交标签组和余数精确补齐。 |
| Force | [factor](Rainbow/Force.lean#L9) · [force](Rainbow/Force.lean#L17) | 先选一份可实现向量，再选任意实现、奇偶参数、保留集与前段长度。 |
| WindowLaw | [entry](Rainbow/WindowLaw.lean#L12) · [loss](Rainbow/WindowLaw.lean#L13) · [squareAbove](Rainbow/WindowLaw.lean#L36) · [selectScale](Rainbow/WindowLaw.lean#L41) | 用整数平方根和整除把任意允许的 k,n 放进同一个尺度窗口。 |

## 上界与传递

| 模块 | 声明 | 核验内容 |
|---|---|---|
| Avoid | [zeroCharge](Rainbow/Avoid.lean#L10) · [avoid](Rainbow/Avoid.lean#L20) | 最窄前缀内的相邻割点无可用横边。 |
| Hollow | [stock](Rainbow/Hollow.lean#L11) · [payCore](Rainbow/Hollow.lean#L31) | 可变最窄宽度，先保留单位付款。 |
| Filling | [ascending_size](Rainbow/Filling.lean#L10) · [fillOutside](Rainbow/Filling.lean#L21) | 真实原图逐项计数，保留诱导子图不变。 |
| Deletion | [clearing](Rainbow/Deletion.lean#L28) · [clearUpper](Rainbow/Deletion.lean#L54) | 引理 8 和两种删除数的上界。 |
| Spectrum | [chooseRatio](Rainbow/Spectrum.lean#L17) | 整数取整，未让图随 k 变化。 |

## 核验范围

[Audit.lean](Audit.lean) 逐条查看全部公开定理、引理的公理依赖并完整打印主声明，再对所有项目声明扫传递公理并限制白名单。[Replay.lean](Replay.lean) 在仅含外部导入的基础环境逐项交回内核，核对所有声明均存在。项目声明没有重复项。日志中的定理声明数包含辅助项，不能作为独立研究成果计数。

复现方式见 [README](README.md)。算术样例与数学证明无依赖。原始阈值结论是重证，新增的精确增长界指给定两参数范围内的最小删点预算。
