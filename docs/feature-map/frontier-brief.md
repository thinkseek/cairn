# Cairn Frontier Brief (`b3c0931` 全集群验收、`Wave 9` 收尾与 `Wave 10` 下游解锁目标 · SSOT)

**核心判断**：`thinkseek/cairn`（`origin/main` 已合入 Wave 9 `041` `7d3217b`、`042` `bd333e5` + `7060e07`、`043` `6234ffc` 及结构瘦身 PR #68 `b3c0931`）已完成 **Wave 8（`037..040`）与 Wave 9 前 3 项（`041..043`）且零单测灌水、零 `#[allow]/unsafe` 新增**。最新落地的 `043`（`6234ffc`，Task 2496 / PR #47，`+135/600` LOC，严格 3 文件零越界）在 `directkv` 与 `spawn-node` 上实跑验证了有界并发 Z3 `(reset)` 分片批验、契约见证解码枚举名（如 `NvmeDeleteDecision.DeleteAppend vs NvmeDeleteDecision.Stale`）与健全不动点引理引导 `k`-归纳（`kind-v4`，未闭合时将依赖未证兄弟不变量的 `split` 结果降级为 `unknown`）；随后 PR #68（`b3c0931`，`-62/600` 净瘦身）收紧了 CLI/proof 封闭 ADT 并同步了手册。本轮已退队 `043.json` 并随剩余 Wave 9 `044` 并发挂出 **Wave 10（`045..046`）**，共 **3 路完全互斥、14 文件零重叠**，直击实测暴露的两大下游真短板：（1）`045` 为 `cairn.manifest.v1` 增加 `externs` 与逐条目 `require_total_rules`/`require_strong_contracts`，让 `pa`（第 7/7 仓）打通单命令 `build --manifest` 并支持各仓渐进收口 53 处弱契约；（2）`046` 将已规范折叠的 `const` 导出至 Rust/Go/TS/Python 零 FFI 产物，解除全集群下游 `const=0` 零消费瓶颈。

> 核验基线：`cairnc 0.4.0@b3c0931` 自举 `697/697` 不变量 `rust_sha256=555e0cc10884` 字节零漂移；7 个 `cairn.manifest.v1` 生产仓 `31/31` manifest entry / `35` 规格 / `1,910,376` 例（含自举 `1,911,073` 例）零漂移、`protocols=3/3 inductive`、`lint --manifest --require-total-rules` 全仓 `0` 告警；其中 6 个纯原生仓 `30/30` entry 已实测 `build --manifest --fast` 零漂移重建，`pa` 待 `045` 解锁 `externs`。

---

## 1. 近 48h Mission #21 落地总账与严苛验收结果（`037..043` + `#68`）

| 提交 / 目标 | 触达核心源码 | `check-pr-bloat` 净增 | 真实产品增量与实测结果 | 裁决 |
| :--- | :--- | ---: | :--- | :--- |
| `e91f720` / `34a6b9f` / `f63f2df` / `779885a` (`025..028`, Task 2142/2153/2152/2154) | `lexer`/`json`/`sha256`/`ts_emit` | `+711` 纯测试 | Wave 5 纯单测灌水，已在 Wave 6 前纠偏并禁止复发 | **拒收（历史灌水已纠偏）** |
| `f85c933` (Task 2168) + `5a49f9b`/`b95afef`/`2bc0018`/`b43997b` (`029..032`, Task 2267/2279/2291/2293) | 前端 / SMT / proof / oracle | 全合规 | 沙箱临时目录修复 + Wave 6 4 路（`match` 表达式/饱和原语、`k`-归纳竞速、独立目标校验、零 clang 差分预言机） | **通过（5/5）** |
| `46c000c` (`033`, Task 2407) / `b6ea7f6` (`034`, Task 2427) | `go_emit.rs`, `rust_emit.rs` | `+3` / `+83` | `033` 重复派发但修复 `a*b*c` Go 间距（有条件通过）；`034` 精确 `go/printer` `walkBinary` 间距 + Rust `nonminimal_bool` 折叠 | **通过（已退队）** |
| `bc47b56` (`037`, Task 2443) + `3a2e503`/`b873195` (`038`, Task 2457) + `72de81d` (`039`) + `763d76e` (`040`) + `32b088e` (`v0.4.0`) | `rust_emit`/`ast`/`parser`/`check`/`smt`/`proof`/`main` | `+387` / `-10` / `+43` / `+209` / `+0` | Wave 8 全 4 项 + `v0.4.0` 发布：消除 `needless_late_init`、`ConstEval`/`ConstSubst` 净瘦身重构、NIA 竞速 + `k<=6` 归纳、`lint --manifest` | **通过（已退队）** |
| `7d3217b` (`041`, Task 2479 / PR #45) | `src/ast.rs`, `src/parser.rs`, `src/check.rs` | `+584/600` | 积类型 `const`/`..spread`/字段投影、`if`/`match`/标量内置常量折叠、`ConstDecl.expr` 规范回写、`repeat`/`protocol` 常量边界（严格 4 文件零越界） | **通过（已退队）** |
| `bd333e5` + `7060e07` (`042`, Task 2492 / PR #46) | 语义 `src/proof.rs`, `src/main.rs` | 语义 `+488/600` | `cairnc build --manifest` 全或无原子落盘与 `sources`/`contracts`/`go_package`；6 生产仓 30/30 entry 零漂移实测通过；`7060e07` 补齐 E2E 回归测试并退队 | **通过（已补 E2E 并退队）** |
| `6234ffc` (`043`, Task 2496 / PR #47) | `src/smt.rs` | `+135/600` | 有界并发 Z3 `(reset)` 契约强度分片批验、契约见证解码枚举名（实测 `directkv`/`spawn-node` 输出 `Enum.Variant`）、健全不动点引理引导 `k`-归纳（`kind-v4`，严格 3 文件零越界） | **通过（本轮退队）** |
| `b3c0931` (PR #68) | 8 个 `src/*.rs` + 测试 + 手册 | `-62/600` | 收紧 CLI/proof 封闭 ADT、清理死代码与冗余重复测试、`proof diff` 纳入契约比对并同步 `CAIRN-MANUAL.tree.md` | **通过（净瘦身）** |

**反灌水、格式纪律与范围红线（强制执行）**：
1. 严禁纯单测补丁或对已完工目标重复堆测凑 PR；每项 PR 必须落地真实编译器/SMT/CLI/导出器/差分引擎增量，同时**严禁只改 `src/` 不补对应端到端集成测试**。
2. **严禁运行全仓 `cargo fmt`！** 提交前**仅允许**对独占 `files` 列表内已修改文件运行 `rustfmt --edition=2024 <file...>`，且必跑 `sh rsi/scenarios/check-cairn.sh` 与 `python3 -I scripts/check-pr-bloat.py --base origin/main`（`net_prod_loc <= +600`、`src_files <= 8`、零新增 `#[allow]`/`#[expect]`/`#[rustfmt::skip]`、零外部 crate、`#![forbid(unsafe_code)]`）。

---

## 2. 全集群 7 生产仓 / 5 后端 `cairnc 0.4.0@b3c0931` 实跑基线（2027-01-02 UTC）

| 生产仓 | 后端 | 规格 / Entry | 实跑验真 + `lint --require-total-rules` | 真实短板（由 `044..046` 直击） |
| :--- | :--- | ---: | :--- | :--- |
| **`thinkseek/spawn`** (`a7553e91a`) | Rust + Go + SQL | 17 / **18** | `18/18 VALID`、`795,881` 例、`protocols=2/2`；`scripts/check-cairn-wiring.py` 已切单命令 `lint/proof verify --manifest`，0 告警 | `30` 处弱契约待逐条目收口（`045`）；跨仓共享常量无法从 `.ca` 导出（`046`） |
| **`thinkseek/spawn-node`** (`cb191f5`) | Go (`CGO_ENABLED=0`) | 4 / **4** | `4/4 VALID`（`--strict-targets`）、`843,777` 例、`protocols=1/1`；`scripts/check-code-health.py` 已接 `lint/proof verify --manifest`，0 告警 | `9` 处弱契约待渐进锁定（`045`）；Go 侧共享常量待自动导出（`046`） |
| **`cklxx/directkv`** (`1d5d2ad`) | Rust | 4 / **4** | `4/4 VALID`（`--strict-targets`）、`142,210` 例；0 告警 | `5` 处弱契约待锁定（`045`）；SWIM/HLC/Quorum 缺 `const` 导出（`046`） |
| **`thinkseek/graft`** (`4b2a3f0`) | Rust | 2 / **2** | `2/2 VALID`（`--strict-targets`）、`563` 例；`scripts/check.sh` 已接 `lint/proof verify --manifest`，total + strong **0 告警** | 可在 manifest 内声明 `require_strong_contracts: true` 消灭外置脚本参数（`045`） |
| **`thinkseek/pa`** (`5741f7d`) | LLVM IR / C ABI | 6 / **1** | `1/1 VALID`（`--strict-targets --require-real-externs`，6 源 / 3 项 C extern）、`20,435` 例；0 告警 | **唯一尚不能跑 `build --manifest` 的仓**：缺 manifest `externs` 字段（`045`） |
| **`thinkseek/mobile-sandbox`** (`53f93ba`) | Rust + TS 双发射 | 1 / **1** | `1/1 VALID`（`--strict-targets`）、`81,226` 例；0 告警 | `7` 处弱契约（`045`）；Rust+TS 共享采样/阈值常量待导出（`046`） |
| **`thinkseek/creator`** (`0188aba`) | Python (`--emit-py`) | 1 / **1** | `1/1 VALID`（`--strict-targets`）、`26,284` 例；0 告警 | `1` 处弱契约（`045`）；Python 常量导出（`046`） |
| **汇总** | **5/5 后端** | **35 / 31** | **7/7 仓 `1,910,376` 例 + 自举 `697` 例 = `1,911,073` 例零漂移，`protocols=3/3`，`total-rules` 0 告警** | 聚焦 `044` 多步协议差分 + `045` 7/7 仓完整声明式清单 + `046` 全后端 `const` 导出 |

---

## 3. 在途并发目标图谱（Wave 9 `044` + Wave 10 `045..046` · 3 路严格互斥 · 14 文件零重叠）

```text
origin/main@b3c0931 (Wave 8 037..040 & Wave 9 041..043 landed & retired; 044..046 open, after: [])
  ├── 044 [oracle+eval]    ──> src/eval.rs 有界总并发预算 + AtomicU64 最低失败索引确定性早停；src/diff_oracle.rs 传递采集被调 op 边界字面量并对 protocol 执行跨 Rust/Go/TS/Python 多步状态轨迹差分验真
  │                            独占: src/diff_oracle.rs, src/eval.rs, tests/fast_emit_and_smt_cache.rs, tests/polyglot_emit.rs
  ├── 045 [proof+cli]      ──> cairn.manifest.v1 增加向后兼容 externs + 逐条目 require_total_rules / require_strong_contracts，打通 pa LLVM-C extern 原生 build --manifest（7/7 生产仓闭环）与渐进式强契约门禁
  │                            独占: src/proof.rs, src/main.rs, tests/proof_chain.rs, tests/proof_summary_contract.rs
  └── 046 [emitters+const] ──> 将已规范折叠的 unit const 导出至 Rust/Go/TS/Python 四大零 FFI 后端（0-const 规格零字节漂移），解除全集群下游 const=0 零消费瓶颈
                               独占: src/rust_emit.rs, src/go_emit.rs, src/ts_emit.rs, src/py_emit.rs, tests/rust_emit_parity.rs, tests/mul_div_emitters.rs
```

### 验收硬指标（合入前必过）

- **离线门禁与防写肥**：每项目标必过 `sh rsi/scenarios/check-cairn.sh` 与 `python3 -I scripts/check-pr-bloat.py --base origin/main`（`net_prod_loc <= +600`、`src_files <= 8`、零新增 `#[allow]`/`#[expect]`/`#[rustfmt::skip]`、零外部 crate）；严禁运行全仓 `cargo fmt`。
- **零既有漂移**：`cairnc self-verify --json` 必须保持 `rust_sha256 = 555e0cc10884f3157082bf973fbe0d2d68717d6bf0f4628206f08689038c2eae`、`verified_cases = 697` 不变；既有 7 个 `cairn.manifest.json` 生产仓无需改动即可通过 `proof verify`、`lint --manifest` 与 `build --manifest`。
- **特征地图卫生**：`044.json..046.json` 与全部 14 个独占目标文件均已登记于 `docs/feature-map/registry.json`（`041..043` 已合入退队），禁止越界触达未列文件。
