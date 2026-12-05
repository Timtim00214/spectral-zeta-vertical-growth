# Lean 4 源码（11 个模块）

> 边界提示：源码 docstring 中的“解答/最终形式化解答”是简写，正式含义是“在 §边界 所列谱输入下的条件定理”；包根目录 `README.md` §边界 与 `audit.md` §2 是准确表述。

## 内容

| 文件 | 作用 |
|---|---|
| `*.lean` | 11 个模块，自包含于 Mathlib 之上 |
| `build-log.txt` | 本轮完整构建输出（11/11；41 条 axiom 报告在 `logs/`） |
| `logs/` | 逐模块编译日志，含 `#print axioms` 的实际输出 |
| `verify.sh` | 本机使用的守卫脚本（路径需按你的环境设置） |

模块与依赖：

```
Mathlib ─┬─ ShellSum            （Weyl 界 ⇒ 对数壳层求和）
         ├─ SpectralZetaCore    （核估计 ⇒ Z₁ 竖直界；hZ₀_rep ⇒ (A.6)）
         ├─ RouteA              （极点项、紧区间项、尾项、指数组装）
         ├─ SpectralTail, RouteBParams, GammaLower, MellinContinuation
         ├─ ZetaGrowth
         └─ SpectralZetaComplete（延拓 + 主定理，导入 RouteA/SpectralZetaCore/ShellSum）
HeatGrowth ← ZetaGrowth, GammaLower, MellinContinuation
LiteratureGrowth （独立）
```

## 工具链

- Lean `4.36.0`（`leanprover/lean4:v4.36.0`）
- Mathlib git HEAD `57a7fed010852707da48a31fcae4edae58d8f4ba`
- 构建时每模块上限 8192 MiB、90 秒、单线程

模块之间用裸名互相导入（如 `import RouteA`），因此 11 个文件必须放在**同一个目录**里编译，
并且该目录需要能找到 Mathlib 的 olean。

## 复跑

本机使用一个带 olean 搜索路径的守卫脚本，逐个模块调用 `lean`：

```bash
LEAN_CHECK=/path/to/lean_check.sh bash verify.sh
```

`verify.sh` 会把源码复制到同盘临时目录、编译 11 个模块、校验源码 SHA-256 未被改动，
最后打印 `ALL ELEVEN MODULES OK`。若你已有自己的 Lake 工程，也可以把这 11 个文件放进
`src/`（`srcDir = "src"`）后 `lake build`，前提是 Mathlib 版本与上表一致。

## 预期结果

- 11 个模块 `rc=0`，总日志末行 `ALL ELEVEN MODULES OK`；
- 41 条 `#print axioms`（见 `logs/`）全部为 `[propext, Classical.choice, Quot.sound]`；
- 无 `sorry`、`admit`、`axiom`、`native_decide`；
- 只有 linter 级 `warning`（未使用变量、`<;>` 写法），无 `error`。

`GammaLower` 与 `MellinContinuation` 自身没有 `#print axioms`，它们的结论由
`HeatGrowth` 中的定理覆盖；`SpectralZetaComplete` 不导入这两个文件，路线 A 的最终模块也不用它们。注意 `HeatGrowth` 不在路线 A
的最终依赖链上，是另一条独立路线。

## 边界

这些定理以抽象谱数据为参数（Weyl 界、核估计、磨光密度、积分表示等）。
机器检验覆盖"给定这些输入后的解析推理"，不包括真实流形上的谱数据构造。
