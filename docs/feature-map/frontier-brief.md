# Cairn Frontier Brief (`Wave 8` 规划与 `Wave 7` 严苛验收基线 · SSOT)

**核心判断**：`thinkseek/cairn`（`v0.3.1`，`origin/main@5e3efbc`）已全量交付 **Wave 7（`033..036`）全部 4 项编译器突破**并同步根治了生产回归扫验捕获的 **P0 `QF_LIA` 常量左乘健全性缺陷**（`5e3efbc`，`defensive_churn_ratio = 0.0`，5/5 提交通过防写肥门禁）；Wave 7 版 `cairnc` 已滚升至全部三处工具链路径，并直接在全司 **7 个生产仓、全部 5 大后端（Rust / Go / TS / Python / LLVM-C）** 落地并合入 **5 个生产 PR**（`directkv#42`、`spawn-node#201`、`creator#18`、`mobile-sandbox#52`、`pa#120`），全集群实跑验证覆盖 **35 份生产规格**（含 `cairn` 自举共 36 份，超 **1,114,555** 机器码/进程内校验用例）。本简报基于 Wave 7 全集群大规模落地暴露的 4 处真实工程短板，立即派发 **Wave 8（`037..040`，4 路并发 · 13 文件零重叠）**：消除 Rust 1.98 `clippy::needless_late_init`、模块级类型化 `const` 常量折叠、非探针 `QF_NIA` 直通并行竞速与 `k<=6` 健全归纳升级+`QF_LIA`/`QF_BV` 差分健全性矩阵、以及 `cairnc lint --manifest` 与协议归纳汇总。

> 核验基线：`origin/main@5e3efbc`（`cairnc 0.3.1`，`sha256=8445496461fb` 已原子滚升至 `/data00/spawn-toolchain/bin/cairnc`、`/data01/cairn-bin/cairnc`、`~/.local/bin/cairnc`；自举 `697/697` 不变量零漂移；Mission #21 已空闲等待 Wave 8）。

---

## 1. Wave 7（`033..036`）+ P0 修复严苛验收：5/5 真实突破，零单测灌水

| 提交 / 目标 | 触达核心源码 | `check-pr-bloat` 净增 | 真实产品增量与下游实证 | 裁决 |
| :--- | :--- | ---: | :--- | :--- |
| `6e7e9a1` (`033`) | `src/lexer.rs`, `src/check.rs` | `+334/600` | `0x` 十六进制字面量、8 个 `i64`/`i32` 无符号比较原语及 `i64_uadd_sat`/`i64_usub_sat`；已在 `directkv#42`（`quorum_repair.ca`）与 `spawn-node#201`（`watchdog_policy.ca`）直接投产 | **通过** |
| `38b462e` (`034`) | `src/go_emit.rs`, `src/rust_emit.rs` | `+104/600` | Go `gofmt` 精确参数间距（`spawn-node#201` `gofmt -d` 严格为空）+ Rust `clippy` 化简（字段简写/折叠 `if`/布尔返回），自举 `rust_sha256` 字节零漂移 | **通过** |
| `673fbc8` (`035`) | `src/smt.rs` | `+140/600` | 完备性与契约强度检查接入并行 Z3+Bitwuzla 取消竞速 + 健全单不变量 `k`-归纳回退 | **通过** |
| `be2f203` (`036`) | `src/proof.rs`, `src/main.rs` | `+547/600` | 声明式多证明清单 `cairnc proof verify/summary --manifest`（`cairn.manifest.v1`）与 `--strict-targets` fail-closed 防半校验；已即时落地 `directkv`/`spawn-node`/`creator`/`mobile-sandbox` 4 仓 | **通过** |
| `5e3efbc` (`P0`) | `src/smt.rs` | `+2/600` | 修复 `QF_LIA` 常量左乘（`k * x` 误编码为 `k * k`）健全性缺陷，在 `spawn/spec/cairn/feature_priority.ca`（`25,386` 例）回归扫验中现场捕获并根治 | **通过** |

**反灌水红线持续生效**：Wave 8 严格禁止纯 `#[cfg(test)]` 单测灌水，每项 PR 必须提升语言表达力、代码生成零告警合规、SMT 证明健全性/深度或声明式跨仓工作流闭环，并保持 `net_prod_loc <= +600`、零新增 `#[allow]`/`#[expect]`/`#[rustfmt::skip]`、零外部 crate、`#![forbid(unsafe_code)]`。

---

## 2. 全集群 7 生产仓 / 5 后端真实实装基线（Wave 7 实跑全绿）

| 生产仓 | 后端 | 规格数 | 最新已合入主线提交与实跑硬计数（2027-01-02 UTC） | 暴露的真实 Cairn 短板（驱动 Wave 8） |
| :--- | :--- | ---: | :--- | :--- |
| **`thinkseek/spawn`** | Rust + Go + SQL | **17** | `check-cairn-wiring.py` 全绿（`17/17` 接线、`4` 路 Go 同源、`2` SQL 锚点、`4` 审计、`cairnc_lint=21/21`） | 多核 `lint` 仍靠自研脚本遍历（`040`） |
| **`thinkseek/spawn-node`** | Go (`CGO_ENABLED=0`) | **4** | PR #201 (`685b74d`) 新增 `watchdog_policy.ca` + `cairn.manifest.json`；`proof verify --manifest --strict-targets` **4/4**（`843,777` 例，`gofmt -d` 空） | `8_796_093_022_207i64` 等阈值在多 op/rule 间重复拷贝（`038`）；CI 需逐文件调 `cairnc lint`（`040`） |
| **`cklxx/directkv`** | Rust | **4** | PR #42 (`54ca264`) 新增 `quorum_repair.ca` + `cairn.manifest.json`；`proof verify --manifest --strict-targets` **4/4**（`142,210` 例） | 1) `i64_uadd_sat` 与提升的 `if`/`match` 临时变量触发 Rust 1.98 `clippy::needless_late_init`（`037`）；2) `0xffff_ffff_ffff_fffei64` 等哨兵常量重复手写（`038`） |
| **`thinkseek/pa`** | LLVM IR / C ABI | **6** | PR #120 (`d358311`) 新增 `skills.ca` + `brief_schedule.ca`（修复 `i64` 宽限溢出、`i64::MIN` 哨兵碰撞与闰年分钟窗）；`cairn.proof-manifest.json` 校验 **6/6**（`20,435` 例，`3` 项 `extern "c"`） | 跨仓声明式校验与 `lint --manifest` 统一收口（`040`） |
| **`thinkseek/mobile-sandbox`** | Rust + TS 双发射 | **1** | PR #52 (`9fcae1a`) 统一 200ms CPU 采样、修复 RL 枚举错位并接入 `cairn.manifest.json`；`proof verify --manifest --strict-targets` **1/1**（`81,226` 例） | `20_000_000` 等限流/采样常量重复书写（`038`）；CI 需手工遍历 `lint`（`040`） |
| **`thinkseek/creator`** | Python (`--emit-py`) | **1** | PR #18 (`89510cd`) 扩充 +4 核（修复 `Killed` 误晋升与 raw redlines 泄漏）并接入 `cairn.manifest.json`；`proof verify --manifest --strict-targets` **1/1**（`26,284` 例） | `-16_500`/`-11_500` 等音频响度常量重复书写（`038`）；缺 `cairnc lint --manifest`（`040`） |
| **`thinkseek/graft`** | Rust | **2** | `proof verify --rust` **2/2**（`push_rbac` `76` 例 + `reconcile_and_gates` `487` 例 = `563` 例） | 后续可一步迁移至 `cairn.manifest.v1` + `lint --manifest`（`040`） |
| **汇总** | **5/5 后端在线** | **35** | **全部 35 份生产规格 + `cairn` 自举（`697` 例）实跑 100% 通过** | — |

---

## 3. Wave 8（`037..040`）并发目标图谱（4 路互斥 · 13 文件零重叠）

```text
origin/main@5e3efbc (after: [])
  ├── 037 [codegen]        ──> 消除 Rust 1.98 clippy::needless_late_init（未初始化 let + 紧邻穷举 if/match 折叠为 let [mut] x: T = if/match ...;，自举零漂移）
  │                            独占: src/rust_emit.rs, tests/rust_emit_parity.rs
  ├── 038 [frontend+check] ──> 模块级类型化 const 声明与跨 unit uses 解析 + 纯前端常量折叠（op 体/rule/trace/protocol 全通，零 IR/SMT/后端改动）
  │                            独占: src/ast.rs, src/parser.rs, src/check.rs, tests/windows_ergonomics_and_protocol_contract.rs
  ├── 039 [smt]            ──> 非探针 QF_NIA op（含 --only-op）直通并行 Z3/Bitwuzla 竞速 + k<=6 归纳与全 unsat 健全晋升（kind-v3）+ QF_LIA vs QF_BV 算术健全性矩阵
  │                            独占: src/smt.rs, tests/smt_and_arith.rs, tests/protocol_bmc.rs
  └── 040 [proof+cli]      ──> cairnc lint --manifest <cairn.manifest.json> 声明式全仓并行 lint + ManifestVerifyReport 暴露 protocols_total/protocols_inductive
                               独占: src/proof.rs, src/main.rs, tests/proof_chain.rs, tests/proof_summary_contract.rs
```

### Wave 8 验收硬指标（合入前必过）

- **离线门禁**：全部 4 个目标必过 `sh rsi/scenarios/check-cairn.sh` 与 `python3 -I scripts/check-pr-bloat.py --base origin/main`（`net_prod_loc <= +600`、零新增 `#[allow]`/`#[expect]`/`#[rustfmt::skip]`、零外部 crate）。
- **自举零漂移（尤其 `037`）**：`cairnc self-verify --json` 必须保持 `rust_sha256 = 555e0cc10884f3157082bf973fbe0d2d68717d6bf0f4628206f08689038c2eae`、`verified_cases = 697` 完全不变；当 `clippy-driver` 在 `PATH` 时实测 `clippy-driver --crate-type=lib --edition=2024 -D warnings` 零告警。
- **跨后端与 SMT 健全性**：`038` 必过 `--emit-all --fast --verify-emitted` + Z3 SMT + `proof verify` 及循环/歧义/遮蔽/契约 `const` 负例；`039` 必覆盖 `QF_LIA` vs `QF_BV` 正反例一致（含 `k * x`/`x * k`/负除数/`MIN / -1`/无符号原语）、`--only-op` 竞速取消、`k=5` 自动闭环、单不变量闭环晋升 `inductive: true` 及 `bound+1` 违约绝不误证；`040` 必验证 `lint --manifest` 并行检出未覆盖规则（退出码 `3`）、拒绝混用位置文件（退出码 `2`）及 `protocols_total`/`protocols_inductive` 向后兼容输出。
- **特征地图卫生**：`13/13` 文件已登记于 `docs/feature-map/registry.json`，禁止越界改动未列文件。
