# 量子关联的 Bell 局部性设置数上界是尖锐的

**来自 Zambrini Cruzeiro 与 Gisin（arXiv:2611.37893）的开放问题** · 使用 lean 4 与 Mathlib 形式化

[English](README.md)

| 链接 | 指向 |
| --- | --- |
| **原论文** | [How many settings can a tight Bell inequality require?](https://arxiv.org/abs/2611.37893)（arXiv:2611.37893v1） |
| **论文中提出的问题** | [第 11 节（以及第 2.2 节）](https://arxiv.org/html/2611.37893v1#S11) |
| **本题网页** | [Left to Solve：Is the Bell locality setting bound sharp for quantum correlations?](https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound) |
| **随本仓库的论文** | [`paper/paper.pdf`](paper/paper.pdf) |

> **原问题。** Alice 有 $`X`$ 个设置、每个设置 $`A`$ 种输出，Bob 有 $`B`$ 种输出，
> 令 $`K=A^X-X(A-1)`$。Cruzeiro 与 Gisin 证明：任何非局部的无信号行为，都已在至多
> $`K`$ 个 Bob 设置上的限制处非局部；并且无信号行为可以达到 $`K`$。
> *对每个 $`X,A,B\ge 2`$，是否存在一个有限维量子行为，它有 $`K`$ 个 Bob 设置，
> 在全部设置上非局部，但删除任意一个 Bob 设置后变为局部？* 每次删除所用的局部模型
> 可以依赖于被删除的设置。

| | 本仓库证明的答案 | lean 定理 |
| --- | --- | --- |
| 对每个 $`X,A,B\ge 2`$，这样的量子行为是否存在？ | **是** | [`QuantumBell.main_sharp_bob_setting_bound`](BellSettingBound/Results.lean) |

因此，在下面固定的有限维模型中，Cruzeiro 与 Gisin 的上界 $`K`$ 对量子关联也是尖锐的，
并且对**全部**参数 $`X,A,B\ge 2`$ 一次性成立。

> [!IMPORTANT]
> **哪些已经检查，哪些没有。**
>
> - **计算机已检查：**[`BellSettingBound/Results.lean`](BellSettingBound/Results.lean)
>   中的定理，是在 [`QuantumBellModel.lean`](BellSettingBound/QuantumBellModel.lean)
>   的定义下证明的，由 lean 机械验证；公理审计只出现 `propext`、
>   `Classical.choice`、`Quot.sound`。
> - <strong>还没有任何人检查：</strong>这些定义（用有限复矩阵表示态与测量；共同权重的局部模型；
>   删除一个 Bob 设置）是否就是 Cruzeiro 与 Gisin 所问的问题，以及是否与 Left to Solve
>   使用的形式命题一致。目前没有人类专家审查过，我们也没有把它们与 Left to Solve
>   的命题文件逐项对照。
> - <strong>不属于本仓库：</strong>上界 $`K`$，以及无信号行为的尖锐性，是原论文的结果，这里没有重新证明
>   或形式化。
> - <strong>不主张优先权：</strong>我们没有确认优先权，Left to Solve 上的条目也没有经过其维护者审查。

## 问题是什么

### 直观描述

Alice 和 Bob 各自选择一个测量设置并记录一个输出。概率表 $`p(a,b\mid x,y)`$ 叫做
*行为*。如果存在一个关于“确定性响应函数对”（Alice 一个、Bob 一个）的概率分布，
能同时解释整张表，行为就是*局部的*。如果行为来自某个量子态和量子测量，它就是
*量子的*。非局部性由 Bell 不等式检测。原论文证明：固定 Alice 的场景，无论 Bob 有多少个设置，
一个非局部行为在至多 $`K`$ 个 Bob 设置上就已经非局部。问题是：量子行为能否真的需要全部
$`K`$ 个。

### 精确定义

对 $`X,A,B\ge 2`$，令 $`K=A^X-X(A-1)`$。

| 对象 | 定义 |
| --- | --- |
| 行为 | 实数数组 `p x a y b`，其中 `x : Fin X`，`a : Fin A`，`y : Fin K`，`b : Fin B` |
| 有限维量子行为 | 存在 $`d_A,d_B>0`$，$`\mathbb{C}^{d_A}\otimes\mathbb{C}^{d_B}`$ 上迹为一的半正定矩阵 $`\rho`$，以及半正定矩阵 $`M_{x,a}`$、$`N_{y,b}`$，满足 $`\sum_a M_{x,a}=I`$、$`\sum_b N_{y,b}=I`$，且 $`p(a,b\mid x,y)=\mathrm{Tr}\bigl[\rho(M_{x,a}\otimes N_{y,b})\bigr]`$ |
| 在 `S ⊆ Fin K` 上局部 | 存在权重 $`w_{f,g}\ge 0`$，对所有 `f : Fin X → Fin A` 和 `g : S → Fin B` 求和为 $`1`$，使得对所有 $`x,a,b`$ 和 $`y\in S`$ 有 $`p(a,b\mid x,y)=\sum_{f,g} w_{f,g}\,\mathbf{1}[f(x)=a\land g(y)=b]`$ |
| 目标 | 一个量子行为 $`p`$，在 `Fin K` 上非局部，但对每个 $`y`$ 在 `Fin K ∖ {y}` 上局部 |

$`K`$ 中的自然数减法没有问题：当 $`X,A\ge 2`$ 时 $`A^X\ge X(A-1)`$。这里下标从 $`0`$ 开始，
Left to Solve 页面从 $`1`$ 开始，这不改变命题。

## 自己验证

需要 [elan](https://github.com/leanprover/elan)（它会自动安装固定版本的 lean）、
`git`、`bash`，以及约 10 GB 的磁盘空间。

```sh
git clone https://github.com/riderdecade/bell-setting-bound.git bell-setting-bound
cd bell-setting-bound
bash scripts/verify.sh
```

脚本会下载预编译的 Mathlib，然后

1. 检查源码中没有 `sorry`、新增公理或 `native_decide`；
2. 构建所有模块；
3. 检查主要定理的陈述，以及它们只使用标准公理 `propext`、`Classical.choice`、`Quot.sound`；
4. 在 lean 内核中从空环境重放证明。

最后输出 `verification PASSED`。

没有 `bash` 时，可直接运行第 2 到 4 步：

```sh
lake exe cache get
lake build
lake env lean scripts/CheckTheorems.lean
lake env lean scripts/KernelReplay.lean
```

## 要相信结果需要读什么

lean 检查证明；它无法检查陈述是否说了你以为它说的话。这需要读两个很短的文件：

| 文件 | 内容 |
| --- | --- |
| [`QuantumBellModel.lean`](BellSettingBound/QuantumBellModel.lean) | `Behavior`、`IsQuantum`、`LocalOn`、`IsLocal`、`SharpBobSettingBound` |
| [`Results.lean`](BellSettingBound/Results.lean) | 主要定理，其陈述完全展开，不引用上面的定义 |

前者只导入 Mathlib。`Results.lean` 中的类型是完全展开的，不用跟随任何定义就能读懂陈述。

## 全部主要定理

名字位于命名空间 `QuantumBell`。

| 定理 | 含义 | 文件 |
| --- | --- | --- |
| `main_sharp_bob_setting_bound` | 对所有 $`X,A,B\ge 2`$：存在有 $`K`$ 个 Bob 设置的量子行为，非局部，删除任意一个设置后局部 | [Results](BellSettingBound/Results.lean) |
| `main_line_sharp_all_bob_outputs` | $`X\ge 3`$ 时同样成立，来自坐标线族 | [Results](BellSettingBound/Results.lean) |
| `main_line_sharp_quantum_witness` | $`X\ge 3`$ 且 Bob 为二输出（$`B = 2`$）的情形 | [Results](BellSettingBound/Results.lean) |
| `sharp_bob_setting_bound_all` | 用 `SharpBobSettingBound X A B` 陈述的主定理 | [QuantumBellMain](BellSettingBound/QuantumBellMain.lean) |
| `line_sharp_all_bob_outputs`、`line_sharp_quantum_witness` | $`X\ge 3`$ 的情形，用模型中的定义陈述 | [QuantumBellMain](BellSettingBound/QuantumBellMain.lean) |
| `twoSetting_sharp_all_bob_outputs`、`twoSetting_sharp_quantum_witness` | $`X = 2`$ 的情形 | [QuantumBellTwoWitness](BellSettingBound/QuantumBellTwoWitness.lean) |
| `facet_witness_to_all_local_deletions_explicit` | 转移定理：对可容许 Bell 泛函的严格违反，给出违反它且每次删除后都局部的行为 | [QuantumBellTransfer](BellSettingBound/QuantumBellTransfer.lean) |
| `quantum_facet_witness_to_all_local_deletions` | 转移定理，结论落在有限维量子模型中 | [QuantumBellConvex](BellSettingBound/QuantumBellConvex.lean) |
| `lineQubit_strict_value`、`twoQubit_strict_value` | 两量子比特策略的 Bell 值为 $`-1/6`$ | [LineCoeffs](BellSettingBound/QuantumBellLineCoeffs.lean)、[TwoWitness](BellSettingBound/QuantumBellTwoWitness.lean) |
| `binaryBobExtension_quantum`、`binaryBobExtension_localOn`、`binaryBobExtension_nonlocal` | 把 Bob 的输出数从二扩展到 $`B`$ | [QuantumBellOutputs](BellSettingBound/QuantumBellOutputs.lean) |

`Results.lean` 中的 `main_*` 定理由内部定理展开定义得到（非局部部分还需要把 Bob 的响应函数从
`{y // y ∈ univ} → Fin B` 重新索引为 `Fin K → Fin B`）。

证明如何进行：[docs/proof-overview.md](docs/proof-overview.md)。问题与约定的精确陈述：
[docs/problem.md](docs/problem.md)。完整的数学证明在 [`paper/paper.pdf`](paper/paper.pdf) 中。

## 与原问题的关系

| | Cruzeiro 与 Gisin 第 2.2、11 节 / Left to Solve | 本仓库 |
| --- | --- | --- |
| 场景 | $`X,A,B\ge 2`$，Alice 有 $`X`$ 个设置、$`A`$ 种输出，Bob 有 $`K`$ 个设置、$`B`$ 种输出 | 相同 |
| 行为 | 有限维量子：$`p(a,b\mid x,y)=\mathrm{Tr}[\rho(M\otimes N)]`$，半正定矩阵与 POVM | 相同，使用复矩阵 |
| 删除后的局部性 | 对 Alice 的响应函数和保留的 Bob 响应函数取一个共同分布；可依赖被删除的设置 | 相同（`LocalOn p (univ.erase y)`） |
| 问题 | 对每个 $`X,A,B\ge 2`$ 是否存在这样的行为？ | 是，对每个 $`X,A,B\ge 2`$ 存在 |

Left to Solve 条目指出 $`X = A = B = 2`$（$`K = 2`$）由 CHSH 覆盖；在这里它与其他参数一样由
$`X = 2`$ 的配对族覆盖。

## 没有建立的内容

- 专家对定义与原问题是否一致的审查。
- 相对其他工作的优先权。
- 任何关于无限维或交换算符量子模型的结论。
- 上界 $`K`$ 和无信号行为的尖锐性（取自原论文）。
- 所用策略的 Bell 违反量 `1/6` 是否最优。

## 仓库结构

```text
BellSettingBound/
  Results.lean              主要定理，完全展开
  QuantumBellModel.lean     模型的定义（请读这个）
  QuantumBellMain.lean      主定理与 X >= 3 的情形
  QuantumBellLocal, Classical, FiniteModel, Blocks, Convex
                            局部行为，以及确定性行为与混合的量子实现
  QuantumBellAffine, Facet, FamilyAffine, Deletion, Probability,
  Mixing, Pushforward, Transfer
                            仿射几何的转移定理
  QuantumBellOutputs        Bob 输出数从二到任意
  QuantumBellLine*          X >= 3 的族及其量子比特见证
  QuantumBellTwo*           X = 2 的族及其量子比特见证
  QuantumBellQubit*         两个族共用的量子比特态与效应
  QuantumBellCertificate    对有理数量子比特取值的独立检查；
                            不被其余模块导入
scripts/                    verification
docs/                       问题陈述、证明概览
paper/                      随附论文（PDF）
```

## 参考文献

- E. Zambrini Cruzeiro, N. Gisin, *How many settings can a tight Bell
  inequality require?*, arXiv:2611.37893v1（2026 年 11 月 27 日）。
  <https://arxiv.org/abs/2611.37893>
- Left to Solve, *Is the Bell locality setting bound sharp for quantum
  correlations?* <https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound>
- J. F. Clauser, M. A. Horne, A. Shimony, R. A. Holt, *Proposed experiment to
  test local hidden-variable theories*, Phys. Rev. Lett. 23, 880 (1969)。
- N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani, S. Wehner, *Bell
  nonlocality*, Rev. Mod. Phys. 86, 419 (2014)。

## 关于

本形式化与随附论文是在 AI 辅助下完成的。欢迎更正与审查，见
[CONTRIBUTING.md](CONTRIBUTING.md)。引用信息：[CITATION.cff](CITATION.cff)。
许可证：[Apache 2.0](LICENSE)。

[`paper/paper.pdf`](paper/paper.pdf) 中的论文使用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。
