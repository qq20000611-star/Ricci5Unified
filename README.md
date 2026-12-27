# Ricci5Unified

五维闭流形上标量曲率有界、全曲率在有限时间爆破的 Ricci 流反例。这个独立的 Lean 4 工程包含形式化证明、测试用例和复核脚本。

在 Kummer K3 曲面与圆的乘积上，主定理构造一条光滑的未归一化 Ricci 流 $g(t)$，其最大存在时间满足 $0<T<\infty$。对同一条解有

$$
\sup_{(x,t)\in M\times[0,T)} |R_{g(t)}(x)|<\infty,
\qquad
\lim_{t\uparrow T}\sup_{x\in M}|\mathrm{Rm}_{g(t)}(x)|=+\infty.
$$

即使只要求更长的解在 $T$ 的某个左邻域与原解度量相同，光滑延拓也不存在。

## 从哪里开始

| 文件 | 内容 |
| --- | --- |
| [具体构造](Ricci5/KummerClosedSolution.lean#L49) | `Ricci5.Kummer.closed_solution` 同时陈述流形性质、初始时刻的方程、坐标表述与切丛表述的一致性、曲率界和不可延拓性。 |
| [内蕴存在定理](Ricci5/KummerClosedSolution.lean#L96) | `Ricci5.closed_five_intrinsic` 的命题只使用 Lean 和外部库中的定义。 |
| [延拓准则的否定](Ricci5/KummerCounterexample.lean#L51) | `Ricci5.scalar_extension_criterion_false` 给出准则的否定。 |
| [调用示例](Guide.lean) | 直接引用总定理、提取晚时刻曲率结论和检查传递公理。 |
| [中文证明导读](反例总定理证明导读.md) | 从 Kummer 消解到全局投影方程、热坐标、标量屏障和曲率爆破，按证明步骤链接到源码。 |

## 构建与验证

安装 Git 和 elan，在仓库根目录运行以下命令。[Lean 版本](lean-toolchain)和[依赖提交](lake-manifest.json)已锁定。首次构建需下载依赖并编译数千个文件。

```sh
lake exe cache get
sh verify-closure.sh
sh verify-intrinsic.sh
lake env lean Guide.lean
sh verify.sh
```

- [专项审计](verify-closure.sh)构建反例部分，核对结论、传递公理和关键依赖。
- [独立命题检查](verify-intrinsic.sh)先编译只导入外部库的[命题](AuditStatement.lean)，再用[内蕴定理](AuditIntrinsic.lean)证明它。
- [全库审计](verify.sh)编译[总入口](Ricci5.lean)，检查项目模块、命名清单和传递公理。允许的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。

完成构建后，下面两条命令分别显示实际依赖路径，并在新 Lean 内核中重放整个库及其依赖。后者耗时较长。

```sh
lake env lean ProofPath.lean
lake env leanchecker -v --fresh Ricci5
```

## 核对独立编译的源码

[SHA256SUMS](SHA256SUMS) 来自独立编译时的源文件清单，覆盖 `Ricci5/` 下 5,876 个模块和入口 `Ricci5.lean`。审计脚本、示例和说明文档在清单范围之外。使用 macOS 的 `shasum -a 256 -c --quiet SHA256SUMS` 或 Linux 的 `sha256sum --quiet -c SHA256SUMS` 核对。

此快照使用 Lean 4.35.0-rc3。独立构建与原构建的声明类型、定义值和证明项已逐一比对。仓库只包含源码和复核所需文件，依赖库与编译缓存由 Lake 在本地准备。
