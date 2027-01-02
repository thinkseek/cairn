# Cairn Frontier Brief (`v0.4.0` 发布基线 `b873195` · 全集群验收与 `Wave 9` 并发目标 · SSOT)

**核心判断**：`thinkseek/cairn`（`v0.4.0` 发布基线 `b873195`，`origin/main` 已合入 Wave 9 `041` `7d3217b` 与 `042` `bd333e5`）已完成 **Wave 8 全部 4 项目标（`037..040`）与 Wave 9 前 2 项（`041`、`042`）且零测试灌水、零 `#[allow]/unsafe` 新增**。经严苛源码与实跑核验：`042`（`bd333e5`，Task 2492 / PR #46）核心语义增量集中于 `src/proof.rs`（`+119` LOC）与 `src/main.rs`（`+369` LOC，净增 `+488/600`），实测单命令 `cairnc build --manifest cairn.manifest.json --fast` 可对全部 6 个纯原生生产仓（`spawn` 18/18、`spawn-node` 4/4、`directkv` 4/4、`graft` 2/2、`mobile-sandbox` 1/1、`creator` 1/1，共 **30/30 entry / `1,889,941` 校验用例**）实现 **零字节漂移** 原子重建并直通 `proof verify --manifest`，同时从零 `sources`/`contracts`/`go_package` 引导构建与失败全或无回滚均实测通过；但审查发现 `bd333e5` 存在两处流程缺陷并已当场纠偏：（1）全仓运行 `cargo fmt` 污染了 23 个无关文件（10 个额外 `src/*.rs` 与 13 个测试文件），触发 `check-pr-bloat.py` 越界（`12/8` 源码文件）；（2）未在 `tests/proof_chain.rs` 与 `tests/proof_summary_contract.rs` 补齐 `build --manifest` 端到端集成测试（本轮已补齐并退队 `042.json`）。剩余 Wave 9 目标 `043..044`（2 路互斥 · 7 文件零重叠）继续聚焦 SMT 契约强度分片/枚举解码/引理引导 `k`-归纳，以及多步 `protocol` 跨后端差分验证与 `eval` 有界并发早停。

> 核验基线：`cairnc 0.4.0@bd333e5` 自举 `697/697` 不变量 `rust_sha256=555e0cc10884` 字节零漂移；7 个 `cairn.manifest.v1` 生产仓 `31/31` manifest entry / `35` 规格 / `1,910,376` 例零漂移，其中 6 个纯原生生产仓（30/30 entry / `1,889,941` 例）已实测 `build --manifest --fast` 零字节漂移重建通过，`pa`（LLVM C + `extern "c"`）`--fast` 正确 fail-closed 拒建。

---

## 1. Wave 8（`037..040`）、`v0.4.0`（`32b088e`）与 Wave 9 已合入项（`041..042`）严苛验收结果

| 提交 / 目标 | 触达核心源码 | `check-pr-bloat` 净增 | 真实产品增量与实测结果 | 裁决 |
| :--- | :--- | ---: | :--- | :--- |
| `bc47b56` (`037`, PR #43) | `src/rust_emit.rs` | `+387/600` | 折叠未初始化 `let` + 紧邻穷举 `if`/`match` 为 `let [mut] x: T = if/match ...;`，消除 Rust 1.98 `clippy::needless_late_init` 且自举零漂移 | **通过** |
| `3a2e503` (`038`, PR #64) | `src/ast.rs`, `src/parser.rs`, `src/check.rs` | `+600/600` | 模块级类型化 `const` 声明与纯前端折叠（op 体/`rule`/`trace`/`protocol`/契约） | **通过（已由 `b873195` 精简加固）** |
| `72de81d` (`039`, PR #65) | `src/smt.rs` | `+43/600` | 非探针 `QF_NIA` op（含 `--only-op`）直通并行 Z3/Bitwuzla 取消竞速、`k <= 6` 归纳与全 `unsat` 协议晋升（`kind-v3`）、`QF_LIA` vs `QF_BV` 算术差分健全性矩阵 | **通过** |
| `763d76e` (`040`, PR #66) | `src/proof.rs`, `src/main.rs` | `+209/600` | 声明式并行 `cairnc lint --manifest` 与 `cairn.manifest.v1` 报告暴露 `protocols_total`/`protocols_inductive`（`spawn-node` 实测 `protocols=1 (inductive=1/1)`） | **通过** |
| `32b088e` (`v0.4.0`, PR #67) | 版本与手册同步 | `+0/600` | `Cargo.toml` 升至 `0.4.0`，同步 `README.md` 与 `docs/CAIRN-MANUAL.tree.md`；离线 `check-cairn.sh` 全绿 | **通过** |
| `b873195` (`038` 收口, Task 2457 / PR #44) | `src/check.rs` | `-10/600` | 净减 10 行代码重构为 `ConstEval`/`ConstSubst`，修复 `__cairn_arm` 匹配模式改写、本地枚举变体遮蔽、多段点分 unit 路径（`a.b.CONST`）与契约 `const` 等价归一化 | **通过（净瘦身 + 修三处边界缺陷）** |
| `7d3217b` (`041`, Task 2479 / PR #45) | `src/ast.rs`, `src/parser.rs`, `src/check.rs` | `+584/600` | 类型化 `struct` 常量、`..spread`、字段投影（`CFG.field` / `pkg.defs.CFG.field`）、`if`/`match`/标量内置常量折叠、`ConstDecl.expr` 规范回写与 `repeat`/`protocol` 常量边界（严格 4 文件零越界） | **通过（已退队）** |
| `bd333e5` (`042`, Task 2492 / PR #46) | 语义仅 `src/proof.rs`, `src/main.rs`（全仓 `cargo fmt` 误触 10 额外 `src/*.rs`） | 语义 `+488/600`（文件数 `12/8` 越界） | `cairnc build --manifest` 全或无原子构建与 `sources`/`contracts`/`go_package` 声明式清单；实测 6 生产仓 30/30 entry 零字节漂移重建、零 `.proof.json` 引导与失败零落盘全通；但全仓 `cargo fmt` 越界且漏写集成测试（守护进程已补齐 `tests/proof_chain.rs` + `tests/proof_summary_contract.rs` 端到端测试并退队） | **有条件通过（已补齐 E2E 回归测试并纠偏格式纪律）** |

**反灌水、格式纪律与范围红线（强制执行）**：
1. 严禁任何纯单测补丁或对已完工目标重复堆测凑 PR；每项 PR 必须落地真实编译器/SMT/CLI/差分引擎增量，同时**严禁只改 `src/` 不补对应端到端集成测试**。
2. **严禁运行全仓 `cargo fmt`！**（`bd333e5` 教训：全仓 `cargo fmt` 污染 23 个无关文件，直接触发 `check-pr-bloat.py` `src/*.rs > 8` 失败并制造并发合并冲突）。提交前**仅允许**对独占 `files` 列表内已修改文件运行 `rustfmt --edition=2024 <file...>`，且必跑 `sh rsi/scenarios/check-cairn.sh` 与 `python3 -I scripts/check-pr-bloat.py --base origin/main`（`net_prod_loc <= +600`、`src_files <= 8`、零新增 `#[allow]`/`#[expect]`/`#[rustfmt::skip]`、零外部 crate、`#![forbid(unsafe_code)]`）。

---

## 2. 全集群 7 生产仓 / 5 后端 `cairnc 0.4.0@b873195` 实跑基线（2027-01-02 UTC）

| 生产仓 | 后端 | 规格数 | `cairnc` 实跑硬计数 | `lint --manifest` 与下游驱动短板 |
| :--- | :--- | ---: | :--- | :--- |
| **`thinkseek/spawn`** | Rust + Go + SQL | **17** | PR #1366 (`9059e0b21`) 封堵 `effect_scoring`/`grading_calibration`/`l0_budget`/`result_outcome`/`tier_watermarks`/`task_lifecycle` 共 16 处洞并重建 9 份旧证；`proof verify --manifest` **18/18**（17 kernel + `spec/intent` 合并证明，`795,881` 例，`protocols=2 (inductive=2/2)`）；`lint --manifest --require-total-rules` **0 告警**；`check-cairn-wiring.py` **21/21**（`17/17` 接线、`4` 路 Go 同源、`2` SQL 锚点、`4` 审计）；`check-code-health.py` `dead_or_unused=0/0`、`too_many_arguments=0/0`；`cairn_proof` 14/14 | `scripts/check-cairn-wiring.py` 已切单命令 `lint --manifest` + `proof verify --manifest`；`canary_routing`/`three_pillar_score` 重发射为 sealed API（闭合 `PresetReadiness`/`CanaryAdmissibilityInput` 输入，零 lint 抑制属性）；待 `build --manifest` 替代手写重建流程（`042`） |
| **`thinkseek/spawn-node`** | Go (`CGO_ENABLED=0`) | **4** | PR #203 (`cb191f5`) 封堵 `pty_credit` 2 处洞；`proof verify/summary --manifest --strict-targets` **4/4**（`843,777` 例，`protocols=1 (inductive=1/1)`）；`lint --manifest --require-total-rules` **0 告警** | `scripts/check-code-health.py` 已切单命令 `lint --manifest`；多 op `contract_strength` 逐 op 独立起进程且摘要未解码枚举名（`043`）；手写构建循环（`042`） |
| **`cklxx/directkv`** | Rust | **4** | PR #43 (`1d5d2ad`) 切单命令 `lint --manifest`；`proof verify/summary --manifest --strict-targets` **4/4**（`142,210` 例）；`lint --manifest --require-total-rules` **0 告警** | `contract_strength` 摘要打印 `(2 vs 1)` 未解码枚举名（`043`）；待 `build --manifest` 替代脚本（`042`） |
| **`thinkseek/graft`** | Rust | **2** | PR #184 切单命令 `lint --manifest --require-total-rules --check-contract-strength`；`proof verify/summary --manifest --strict-targets` **2/2**（`563` 例）；total + strong 0 告警 | 未来 `build --manifest` 替代脚本（`042`） |
| **`thinkseek/pa`** | LLVM IR / C ABI | **6** | PR #127 (`5741f7d`) 封堵 `approval.evaluate`/`session.step` 2 处洞；新增 `cairn.manifest.json` + `spec/intent/cairn.proof.json` + `pa_extern.c`；`proof verify --manifest --strict-targets --require-real-externs` **1/1**（`20,435` 例，6 源，3 项 `extern "c"`）；`lint --manifest --require-total-rules` 0 告警；`scripts/check-pa.py` 全绿 | `build --manifest` 可替代自定义 `cairn.proof-manifest.json` 版本锁（`042`） |
| **`thinkseek/mobile-sandbox`** | Rust + TS 双发射 | **1** | PR #56 (`53f93ba`) 封堵 `vm_transition`/`guard_action`/`rl_episode_step` 3 处洞；`proof verify/summary --manifest --strict-targets` **1/1**（`81,226` 例）；`lint --manifest --require-total-rules` **0 告警** | `scripts/cairn-sync.mjs` 197 行同步脚本待 `build --manifest` 替代（`042`） |
| **`thinkseek/creator`** | Python (`--emit-py`) | **1** | PR #19 (`0188aba`) 切单命令 `lint --manifest`；`proof verify/summary --manifest --strict-targets` **1/1**（`26,284` 例）；`lint --manifest --require-total-rules` **0 告警** | `scripts/cairn-sync.py` 286 行同步脚本待 `build --manifest` 替代（`042`） |
| **汇总** | **5/5 后端在线** | **35** | **7/7 生产仓已切单命令 `lint --manifest`；23/23 已定位生产 `uncovered_rule` 洞全部封堵合入；7 个 manifest 仓 `31/31` entry / `35` 规格 / `1,910,376` 例零漂移，`spawn` `protocols=2 (inductive=2/2)`；`cairn` 自举 697 例** | Wave 9 聚焦 `const` 闭环、声明式 `build --manifest`、SMT 批验/引理归纳与多步协议差分验证 |

---

## 3. Wave 9（`041..044`）并发目标图谱（4 路完全互斥 · 15 文件零重叠 · `041`/`042` 已合入退队）

```text
origin/main@bd333e5 (v0.4.0 + Task 2457 + Wave 9 041/042 landed & retired; 043..044 open)
  ├── 041 [frontend+check] ✅ landed 7d3217b ──> 基于 ConstEval/ConstSubst 扩展 const 支持 struct/..spread/字段投影（含点分 unit.CFG.field 直折）、if/match/标量内置折叠、规范回写 ConstDecl.expr、以及 repeat/protocol bound 常量引用（含 --contract 协议边界）
  │                            独占: src/ast.rs, src/parser.rs, src/check.rs, tests/windows_ergonomics_and_protocol_contract.rs
  ├── 042 [proof+cli]      ✅ landed bd333e5 ──> cairnc build --manifest <cairn.manifest.json> [--entry ...] [--fast] [--verify-emitted] 全或无原子回写仓内目标与证明 + 可选向后兼容 sources/contracts/go_package 字段（E2E 回归测试已由守护进程补齐）
  │                            独占: src/proof.rs, src/main.rs, tests/proof_chain.rs, tests/proof_summary_contract.rs
  ├── 043 [smt]            ──> check_program_contract_strength 接入有界并发 Z3 (reset) 分片批验 + contract_witness 摘要解码枚举变体名 + 健全不动点引理引导 k-归纳（kind-v4）
  │                            独占: src/smt.rs, tests/smt_and_arith.rs, tests/protocol_bmc.rs
  └── 044 [oracle+eval]    ──> src/eval.rs 消除嵌套线程超发并加入 AtomicU64 最低失败索引确定性早停 + src/diff_oracle.rs 传递采集被调 op 边界字面量并对 protocol 执行跨 Rust/Go/TS/Python 多步状态轨迹差分验真
                               独占: src/diff_oracle.rs, src/eval.rs, tests/fast_emit_and_smt_cache.rs, tests/polyglot_emit.rs
```

### Wave 9 验收硬指标（合入前必过）

- **离线门禁与防写肥**：剩余目标（`043..044`）必过 `sh rsi/scenarios/check-cairn.sh` 与 `python3 -I scripts/check-pr-bloat.py --base origin/main`（`net_prod_loc <= +600`、`src_files <= 8`、零新增 `#[allow]`/`#[expect]`/`#[rustfmt::skip]`、零外部 crate）；严禁运行全仓 `cargo fmt`。
- **零既有漂移**：`cairnc self-verify --json` 必须保持 `rust_sha256 = 555e0cc10884f3157082bf973fbe0d2d68717d6bf0f4628206f08689038c2eae`、`verified_cases = 697` 不变；既有 7 个 `cairn.manifest.json` 生产仓无需任何改动即可通过 `proof verify`、`lint --manifest` 与 `build --manifest`。
- **核心能力硬证**：`041`（✅）与 `042`（✅）已验绿退队；`043` 必验证 6+ op `contract_strength` 分片批验与枚举名解码、3 不变量 `[A,B,C]` 引理引导 `k=2` 证明与 `bound+1` 违约绝不误证；`044` 必验证大域 `eval` 最低索引早停确定性及多步 `protocol` 跨 Rust/Go/TS/Python 轨迹差分捕获单步注入分歧。
- **特征地图卫生**：`043.json..044.json` 与剩余 7 个目标文件均已登记于 `docs/feature-map/registry.json`（`041`/`042` 已合入并退队），禁止越界触达未列文件。
