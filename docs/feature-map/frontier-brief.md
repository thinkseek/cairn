# Cairn Frontier Brief (`Wave 7` 规划与 `Wave 6` 严苛验收基线 · SSOT)

**核心判断**：`thinkseek/cairn`（`v0.3.1`，`origin/main@b43997b`）已完整交付 **Wave 6（`029..032`）全部 4 项编译器突破**（`defensive_churn_ratio = 0.0`），并已在全司 **6 个生产仓 + `spawn-node`**、全部 **5 大后端（Rust / Go / TS / Python / LLVM-C）** 落地 **31 份真实形式化规格**；经全新滚升的 `cairnc 0.3.1 (b43997b)` 实跑仓内直验（`--rust`/`--go`/`--ts`/`--py`）与零 `clang` `--fast --verify-emitted` 全部一次通过。但大规模实装暴露出四处真实短板，本简报立即派发 **Wave 7（`033..036`，15 文件零重叠并发）**：`0x` 十六进制字面量与无符号 64/32 位比较/饱和原语、`gofmt`/`clippy` 零告警代码发射、完备性/契约强度并行 Z3+Bitwuzla 竞速与单不变量 `k`-归纳回退、以及声明式多证明清单 `proof verify --manifest` + `--strict-targets`。

> 核验基线：`origin/main@b43997b`（`cairnc 0.3.1` 已原子滚升至 `/data00/spawn-toolchain/bin/cairnc`、`/data01/cairn-bin/cairnc`、`~/.local/bin/cairnc`；自举 `697/697` 不变量通过；Mission #21 已空闲 `>8,145s`）。

---

## 1. Wave 6（`029..032`）严苛验收：4/4 真实突破，零单测灌水

| 提交 / 目标 | 触达核心源码 | 真实产品增量与实跑验真 | 裁决 |
| :--- | :--- | :--- | :--- |
| `5a49f9b` (`029`, task 2267, #37) | `src/lexer.rs`, `src/parser.rs`, `src/check.rs` | 穷举 `match` 表达式、6 个饱和 `i64`/`i32` 原语与数字 `_` 分隔符；已直接支撑 `creator_gates.ca` 与 `sandbox_kernel.ca` 上线 | **通过** |
| `b95afef` (`030`, task 2279, #38) | `src/smt.rs` | 多阶段协议自动 `k`-归纳（`k=2..=min(bound,4)`）+ 非线性协议 Z3/Bitwuzla 并行取消竞速；`tests/protocol_bmc.rs` 的 mock PID 启动竞态已在派发 Wave 7 前直接合入主线根治，确保 4 路并发从全绿门禁起跑 | **通过** |
| `2bc0018` (`031`, task 2291, #39) | `src/proof.rs`, `src/main.rs` | 仓内独立产物直验 `--rust`/`--go`/`--ts`/`--py`/`--header`/`--release-ll`；已实跑验通 `creator`/`mobile-sandbox`/`directkv`/`spawn-node`/`graft` 全部 10 份独立证明（免 `--out` 目录，完整重跑 IR） | **通过** |
| `b43997b` (`032`, task 2293, #40) | `src/diff_oracle.rs`, `src/verify.rs` | 零 `clang` 进程内差分预言机解锁 `--fast --verify-emitted`；实测 `creator_gates.ca --emit-py --fast --verify-emitted` 返回 `backend=inproc-eval-smt`、`25,152` 例与原生构建 `ir_sha256`（`e34d47228417`）及 `py_sha256`（`c97291064892`）完全一致 | **通过** |

**反灌水红线持续生效**：Wave 7 继续严格禁止纯 `#[cfg(test)]` 单测灌水，每项 PR 必须提升语言表达力、代码生成合规度、SMT 证明速度/精度或跨仓校验闭环能力，并保持 `net_prod_loc <= +600`、零新增 `#[allow]`、零外部 crate、`#![forbid(unsafe_code)]`。

---

## 2. 全集群 6 仓 + `spawn-node` / 5 后端真实实装基线（Wave 6 `cairnc` 实跑全绿）

| 生产仓 | 后端 | 规格数 | 实跑验真方式与硬计数（2027-01-02 UTC） | 暴露的真实 Cairn 短板（驱动 Wave 7） |
| :--- | :--- | ---: | :--- | :--- |
| **`thinkseek/spawn`** | Rust + Go + SQL | **17** | `check-cairn-wiring.py` 全绿（`17/17` 接线、`4` 路 Go 同源、`2` SQL 锚点、`cairnc_lint=21/21`） | 多核仍靠 535 行自研 Python 脚本逐一核对，缺 `--manifest` 聚合验证（`036`） |
| **`thinkseek/spawn-node`** | Go (`CGO_ENABLED=0`) | **3** | `proof verify --go` 全绿：`usage_fault` `746,496` 例（PR #199 已合入 `7ff4d12`）、`coord_limits` `48,825` 例、`pty_credit` `22,086` 例（`protocols=1, inductive=1/1`） | `go_emit.rs` 调用参数内二元运算符空格不符合 `gofmt`，迫使手拆 `headroom` 绕过（`034`） |
| **`thinkseek/graft`** | Rust | **2** | `proof verify --rust` 全绿：`push_rbac` `76` 例、`reconcile_and_gates` `487` 例（Wave 9 `006` 已扩充 +4 核） | 多核仓缺少声明式 `--manifest` + `--strict-targets`（`036`） |
| **`thinkseek/pa`** | LLVM IR / C ABI | **4** | `cairn.proof-manifest.json` 校验全绿（`4` 规格 + `cairn.release.ll`、`359` 例，`3` 项 `extern "c"`） | 与其余仓校验格式割裂，需统一至 `cairn.manifest.v1`（`036`） |
| **`thinkseek/mobile-sandbox`** | Rust + TS 双发射 | **1** | `proof verify --ts --rust` 全绿（`76,852` 例，PR #46 `df219ef` 消除 Rust/JS TTL 漂移） | 缺 `--strict-targets` 防半校验（如仅验 `--ts` 漏验 `--rust`）（`036`） |
| **`cklxx/directkv`** | Rust | **3** | `proof verify --rust` 全绿：`swim_crdt` `19,776`、`hlc_lww` `58,114`（PR #39/#41 消死分支）、`l0_cache_policy` `52,988`（PR #40） | 1) 缺 `0x` 十六进制字面量与 `i64_ult/ule/ugt/uge`（含规则/不变量），重复手写大量补码谓词（`033`）；2) `rust_emit.rs` 触发 `redundant_field_names` / `collapsible_if` / `needless_bool`（`034`） |
| **`thinkseek/creator`** | Python (`--emit-py`) | **1** | `proof verify --py` 全绿（`25,152` 例，PR #17 `28a2474`）；`--fast --verify-emitted` 实测一致 | 同样使用自研 Python 校验脚本，可统一收口至 `--manifest`（`036`） |
| **汇总** | **5/5 后端在线** | **31** | **全部 31 份规格实跑通过（含 `cairn` 自举 `697` 例）** | — |

---

## 3. Wave 7（`033..036`）并发目标图谱（4 路互斥 · 15 文件零重叠）

```text
origin/main@b43997b (after: [])
  ├── 033 [lexer+check]  ──> 0x 十六进制整数字面量 + i64/i32 无符号比较原语（体/规则/不变量全通）+ i64_uadd_sat/usub_sat
  │                          独占: src/lexer.rs, src/check.rs, tests/i64_polyglot_smt.rs, tests/windows_ergonomics_and_protocol_contract.rs
  ├── 034 [codegen]      ──> Go gofmt 精确参数空格 + Rust clippy 零告警发射（字段简写/折叠 if/布尔返回化简，保自举零漂移）
  │                          独占: src/go_emit.rs, src/rust_emit.rs, tests/polyglot_emit.rs, tests/rust_emit_parity.rs
  ├── 035 [smt]          ──> totality/contract-strength 并行 Z3+Bitwuzla 竞速 + 健全单不变量 k-归纳回退
  │                          独占: src/smt.rs, tests/protocol_bmc.rs, tests/contract_strength_and_ergonomics.rs
  └── 036 [proof+cli]    ──> cairnc proof verify/summary --manifest (cairn.manifest.v1) + --strict-targets 防半校验
                             独占: src/proof.rs, src/main.rs, tests/proof_chain.rs, tests/proof_summary_contract.rs
```

### Wave 7 验收硬指标（合入前必过）

- **离线门禁**：全部 4 个目标必过 `sh rsi/scenarios/check-cairn.sh` 与 `python3 -I scripts/check-pr-bloat.py --base origin/main`（`net_prod_loc <= +600`、零新增 `#[allow]`/`#[expect]`/`#[rustfmt::skip]`、零外部 crate）。
- **自举零漂移（尤其 `034`）**：`cairnc self-verify --json` 必须保持 `rust_sha256 = 555e0cc10884f3157082bf973fbe0d2d68717d6bf0f4628206f08689038c2eae`、`verified_cases = 697` 完全不变。
- **跨后端真实校验**：`033` 必过 `--emit-all --verify-emitted` + Z3 `2^64`；`034` 当 `gofmt` 在 `PATH` 时实断言 `gofmt -d` 输出严格为空；`035` 必证慢求解器被实时终止且单不变量 `k`-归纳仅依赖自身历史（严禁借用未证兄弟不变量）；`036` 必覆盖路径/软链逃逸拒绝、重复名拒绝与 `--strict-targets` 漏传目标 fail-closed。
- **特征地图卫生**：`15/15` 文件已登记于 `docs/feature-map/registry.json`，禁止越界改动未列文件。
