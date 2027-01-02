# Cairn Frontier Brief (`Wave 6` 产品价值验收与并发执行基线 · SSOT)

**核心判断**：`thinkseek/cairn`（`v0.3.1`，`origin/main@e91f720`）已在四大生产仓落地 **24 个真实形式化内核**（`spawn` 17 核 + `spawn-node` 4 路 Go 同源、`graft` 2 核、`pa` 4 规格、`mobile-sandbox` 1 核），离线门禁 `rsi/scenarios/check-cairn.sh` 全绿；但 **Wave 5（`025..028`）出现 100% 纯单测灌水**（`+711` 行 `#[cfg(test)]`，零语言/SMT/代码生成/下游闭环突破），且 M#21 已空转 ~5.5 小时。本简报立即纠偏：自 **Wave 6（`029..032`）** 起彻底禁止纯单测堆砌，四路并行直击生产仓暴露的四处真实编译器与验证断点。

> 核验基线：`origin/main@e91f720`（`check-cairn.sh` 全绿：`clang 18.1.8` + `Z3 5.5.0` + `Bitwuzla 0.11.1`，自举 `697/697` 不变量通过）。

---

## 1. Wave 5 严苛验收与纠偏（反纯单测灌水）

| 提交 / 目标 | 触达文件与体量 | 真实产品增量 | 裁决与纠偏 |
| :--- | :--- | :--- | :--- |
| `f85c933` (task 2168) | `tests/` 4 文件 (`+36/-33`) | 修复 bwrap 沙箱 `/data01/tmp` 不可写导致的测试失败 | **通过**（真实门禁止血） |
| `34a6b9f` (026, task 2153) | `src/json.rs` (`+246`) | 2 行深度上限检查 + 纯 `#[cfg(test)]` 边界单测 | **单测灌水 · 禁止复制** |
| `779885a` (028, task 2154) | `src/ts_emit.rs` (`+317`) | 0 生产逻辑改动，纯 `#[cfg(test)]` 标识符单测 | **单测灌水 · 禁止复制** |
| `f63f2df` (027, task 2152) | `src/sha256.rs` (`+55`) | 0 生产逻辑改动，纯 NIST 向量单测 | **单测灌水 · 禁止复制** |
| `e91f720` (025, task 2142) | `src/lexer.rs` (`+93`) | 0 生产逻辑改动，纯词法边界单测 | **单测灌水 · 禁止复制** |

**纠偏铁律**：Wave 5 四个目标合计新增 `711` 行单测、生产能力零提升，直接导致集群 `defensive_churn_ratio = 0.6`。从 Wave 6 起，**凡不提升编译器表达力、SMT 证明能力/速度、多后端代码生成/差分验真质量或下游生产仓真实接线的目标，一律不准入列**。

---

## 2. 下游四大生产仓真实接入实况与暴露短板

| 生产仓 | 已接线真实规格与规模 | 实跑验真状态 | 暴露的真实 Cairn 工具链短板 |
| :--- | :--- | :--- | :--- |
| **`thinkseek/spawn`** (+ `spawn-node`) | **17 个 `.ca` 内核**（`ops_triage`、`cas_gc_fence`、`three_pillar_score`、`baseline_ttl_fence`、`feature_priority`、`l0_budget`、`lease_fence`、`task_recovery_aimd` 等）+ **4 份同源 Go 产物** + 2 处 SQL 常量锚点 | `check-cairn-wiring.py` 全绿（`17/17` 接线、`4` 路 Go 同源、`cairnc lint 21/21`） | 1) 缺 `match` 表达式、饱和算术原语（`i64_add_sat`/`sub_sat`/`abs_sat`）与数字 `_` 分隔符，导致 `three_pillar_score.ca` / `baseline_ttl_fence.ca` 重复手写百余行嵌套 `match` 与溢出样板；2) 只能用 535 行自研 Python 做浅层 SHA-256 核对，无法直接调 `cairnc proof verify` 做源码级 SMT 重验 |
| **`thinkseek/graft`** | **2 个 `.ca` 内核**（`push_rbac.ca` 76 例、`reconcile_and_gates.ca` 65 例），已接入 `graft-core`/`graft-cp`/`graft-dp`；Wave 9 `006` 排队扩展批执行/Saga 回滚/分叉自愈 4 核 | `cairn.proof.json` 密封完整，零漂移 | 仓内只提交 `.ca` + `.proof.json` + `*_verified.rs`（不提交 `cairn.ir.json`/`verify.ll`/`libcairn.a`），现有 `cairnc proof verify --out <dir>` 强依赖完整临时构建目录，无法在 CI 直接重验仓内产物 |
| **`thinkseek/mobile-sandbox`** | **1 个 `.ca` 内核**（`sandbox_kernel.ca`，`75,744` 例）发射零依赖 TS `src/generated/cairn_verified.ts` | `scripts/cairn-sync.mjs --check` 绿 | 同样仅做离线 SHA-256 校验，无法单命令重跑 `cairnc proof verify --ts ...` 做语义防篡改；`--fast` 快速构建不支持 `--verify-emitted` 差分验真 |
| **`thinkseek/pa`** | **4 份 `.ca` 规格**（`approval`/`guard`/`session`/`tools`，`359` 例，3 项 `extern "c"`）经 `pa-cairn/build.rs` 编译 `cairn.release.ll` 静态链接 | `cairn.release.ll` + `cairn.h` 校验正常 | 仅提交 `cairn.release.ll` + `cairn.h` + 清单，缺少按显式产物路径直接重验 `release.ll` / `cairn.h` 的 `proof verify` 入口 |
| **多步协议 & 快速构建短板** | `examples/spawn-lease-protocol/`、`spawn/spec/cairn/{cas_gc_fence,ops_triage}.ca` | `protocol` 仅支持 1-step 归纳；`--fast --verify-emitted` 实测以退出码 `4` 拒绝 | 1) 多阶段协议（如 2-round GC、延迟武装状态机）1-step 归纳失败即放弃为 `inductive=false`，且非线性 `QF_NIA` 协议未接入 Z3 vs Bitwuzla 并行竞速；2) `src/verify.rs` 因缺少零 `clang` 进程内参考预言机而硬拒绝 `cairnc build --fast --emit-all --verify-emitted`（退出码 `4`，要求构建 `libcairn.a`），导致 `--fast` 快速路径无法做跨语言差分验真 |

> 附注：N252 上 `/data00/spawn-toolchain/bin/cairnc` 仍为 12 月 22 日旧版（而 `~/.local/bin/cairnc` 为 `v0.3.1`），待 Wave 6 落地后应同步滚升集群 `cairnc` 工具链二进制，让下游仓直接受益。

---

## 3. Wave 6 文件互斥执行矩阵（`029..032` · 4 路满并发）

> **硬约束**：4 个目标全部 `after: []`，涉及的 15 个文件均为 `docs/feature-map/registry.json` 已登记文件（**0 文件交集 · 0 `registry.json` 冲突 · 0 `spec/intent/*` 冲突**）。单 PR 严守 `check-pr-bloat.py`（净增 `src/` 格式化 LOC `<= +600`、`<= 8` 个生产文件、零新增 `#[allow]`/`#[expect]`/`#[rustfmt::skip]`、零横幅注释、零外部 crate、`#![forbid(unsafe_code)]`），不得修改 `AGENTS.md`、`docs/feature-map/backlog/`、`rsi/scenarios/` 或 `Cargo.toml`。

```text
Spawn Mission #21 Wave 6 并发无冲突分区（4 个真实产品目标 · 15 个已登记文件 · 0 文件交集）
├── 029 [语言表达力与零样板] ──> 穷举 match 表达式 + 饱和算术内置原语 (i64/i32_add_sat/sub_sat/abs_sat) + 数字下划线分隔符 (1_000_000i64)
│                                纯前端/检查器脱糖，零后端改动自动全通 LLVM/C99/Rust/Go/TS/Python/SMT
│                                独占文件: src/lexer.rs, src/parser.rs, src/check.rs,
│                                          tests/casts_and_match.rs, tests/windows_ergonomics_and_protocol_contract.rs
├── 030 [SMT 证明深度与提速] ──> 健全自动 k-归纳 (k = 2..=min(bound, 4)) 升级多阶段协议为无界证明 (inductive=true)
│                                + 非线性 QF_NIA 协议接入 Z3 vs Bitwuzla 并行取消竞速
│                                独占文件: src/smt.rs, tests/protocol_bmc.rs
├── 031 [下游生产证明链闭环] ──> cairnc proof verify / proof summary 支持仓内独立产物路径直验
│                                (--rust / --go / --ts / --py / --header / --release-ll，免临时 --out 目录，完整重算 IR + SMT)
│                                独占文件: src/proof.rs, src/main.rs,
│                                          tests/proof_chain.rs, tests/proof_summary_contract.rs
└── 032 [快速构建跨语言验真] ──> 打通 --fast --verify-emitted：移除硬拒绝并新增零 clang 进程内参考预言机 (verify_emitted_parity_inproc)
                                 并行差分验真 Rust/Go/TS/Python + 失败清理原子闭环 + 64 位乘除/边界角例扩充
                                 独占文件: src/diff_oracle.rs, src/verify.rs,
                                           tests/fast_emit_and_smt_cache.rs, tests/polyglot_emit.rs
```

### Wave 6 验收硬指标（每项合入前必过）

- **统一离线门禁**：`sh rsi/scenarios/check-cairn.sh` 与 `python3 scripts/check-pr-bloat.py --base origin/main` 100% 通过，`cargo clippy --offline --all-targets -- -D warnings` 零告警，`cairnc self-verify --json` 零漂移。
- **029 实证**：嵌套 `match` 表达式（支持 `let` 类型推断、`return`、算术与结构体字面量嵌套）、6 个饱和算术内置原语及 `1_000_000i64` 下划线字面量均通过 Z3 `2^64` SMT 证明，且经 `--emit-all --verify-emitted` 在 LLVM/Rust/Go/TS/Python 五后端位级一致；用户同名 `op` 遮蔽与规则内禁调用诊断全覆盖。
- **030 实证**：至少两类真实 2-step / 3-step 多阶段协议（含 2-round GC / 延迟武装模型）自动经 `k`-归纳升级为 `inductive: true` 并通过 `cairnc proof verify`；负例验证 `bound + 1` 处违背不变量的协议绝不被误判为 `inductive: true`；非线性 `i64` 协议通过 Z3/Bitwuzla 竞速路径验真。
- **031 实证**：不提供 `--out` 目录时，`cairnc proof verify` 与 `proof summary` 仅凭 `--source-root` + `--rust`/`--go`/`--ts`/`--py`/`--header`/`--release-ll` 直接重验 `spec/intent/` 及多语言仓内产物（含篡改 `.rs`/`.go`/`.ts`/`.py`/`.proof.json` 与符号链接输入 fail-closed 返回退出码 `5`）；`--out` 旧模式完全兼容。
- **032 实证**：在无 `libcairn.a`、隐藏 `clang`/`cc`（或 `PATH` 无 C 编译器）的 `--fast` 模式下，`cairnc build --fast --emit-all --verify-emitted` 成功并行完成 Rust/Go/TS/Python 差分验真；注入 1-bit 产物偏差时 fail-closed 拒绝落盘并清理所有半成品。

---

## 4. Wave 7 候选前沿（待 Wave 6 落地并滚升集群 `cairnc` 后推进）

1. **下游四大生产仓接入 Wave 6 新能力**：升级 `spawn/scripts/check-cairn-wiring.py`、`graft` CI、`mobile-sandbox/scripts/cairn-sync.mjs` 与 `pa` 校验脚本，从浅层 SHA-256 核对切换为 `cairnc proof verify --rust/--go/--ts/--release-ll` 全语义 SMT 重验，并精简 `spawn/spec/cairn/` 里的重复饱和算术与嵌套 `match` 样板。
2. **多步协议转移关系不变量 (`transition invariant` / `prev`→`next`)**：支持在 `protocol` 中直接声明单调性与吸收态性质（如 `next.epoch >= prev.epoch`、`prev.phase == Escalated => next.phase == Escalated`），覆盖 `spawn/ops_triage.ca` 与 `graft` 状态机单调不变量。
3. **无外设 Rust `#[no_std]` 发射与 `const fn` 深化**：面向嵌入式 BMS / 固件与无标准库 Rust 内核，评估纯原生 op 在 `rust_emit.rs` 下的 `no_std` 零摩擦复用。
