# Cairn Frontier Brief (`Wave 8` 解锁并发与 `46c000c` 严苛验收纠偏 · SSOT)

**核心判断**：`thinkseek/cairn`（`v0.3.1`，`origin/main@46c000c`）已全量通过离线编译/自举/全仓 lint 门禁与全部 **7 个下游生产仓 / 5 大后端（35 份生产规格 + `cairn` 自举 1 份，总计 `1,115,192` 校验用例）** 的零漂移实跑验真，且 `thinkseek/graft` 已通过 PR #179（`8bef9b1`）完成 `cairn.manifest.v1 --strict-targets` 迁移（独立仓 `5/5` 达成）；但在严苛验收最新 Spawn 合入提交 `46c000c`（`PR #41`、`objective 33`、`task 2407`）时发现**重复派发与测试灌水风险**——因 Wave 7 `033..036` 此前手动落地主线（`6e7e9a1`/`38b462e`/`673fbc8`/`be2f203`）未在队列关闭，M#21 重复派发了已完工的 `033`，导致 `46c000c` 仅净增 `+3` 行格式化生产代码却附加 `+311` 行测试并越界触达 `034` 文件，同时未关闭的 `034..036` 持续占锁阻塞 Wave 8（`037..040`）。本轮立即将已完工的 `034.json`、`035.json`、`036.json` 标记为 `"owner_judged": true` 退队释放文件锁，全面解锁 **Wave 8（`037..040`，4 路并发 · 13 文件零重叠）** 并同步滚升工具链 `cairnc` 至 `46c000c`。

> 核验基线：`origin/main@46c000c`（`cairnc 0.3.1`，自举 `697/697` 不变量 `rust_sha256=555e0cc10884` 字节零漂移；全集群 5 个 `cairn.manifest.v1` 生产仓 `12/12` 规格 `1,094,060` 例零漂移；`spawn` `21/21` lint + `17/17` 接线全绿；`pa` `6/6` 规格 `20,435` 例哈希一致）。

---

## 1. 最新提交 `46c000c` 与 Wave 7（`033..036`）严苛验收及队列纠偏

| 提交 / 目标 | 触达核心源码 | `check-pr-bloat` 净增 | 真实产品增量与审验发现 | 裁决 |
| :--- | :--- | ---: | :--- | :--- |
| `46c000c` (`PR #41`, `033` 复派) | `src/go_emit.rs`, `src/rust_emit.rs` | `+3/600`（测试 `+311`） | 顺带修复 2 处真实代码生成边界（`go_emit` 同级连乘 `a * b * c` 与二元式内调用 `helper1(a+b) + chain` 的 `gofmt` 间距；`rust_emit` 移除多余 `folded_return` 标志并接入 `clippy-driver` 断言），全集群零漂移；但因 `033` 早已在 `6e7e9a1` 落地，本次未改 `src/lexer.rs`/`src/check.rs` 却新增 311 行测试（测试占比 98%） | **有条件放行 + 队列纠偏** |
| `6e7e9a1` (`033`) | `src/lexer.rs`, `src/check.rs` | `+334/600` | `0x` 十六进制字面量、8 个 `i64`/`i32` 无符号比较原语及 `i64_uadd_sat`/`i64_usub_sat`；已在 `directkv#42` 与 `spawn-node#201` 投产 | **通过** |
| `38b462e` (`034`) | `src/go_emit.rs`, `src/rust_emit.rs` | `+104/600` | Go `gofmt` 精确参数间距 + Rust `clippy` 化简，自举零漂移；本轮已标记 `"owner_judged": true` 防止复派 | **通过（已退队）** |
| `673fbc8` (`035`) | `src/smt.rs` | `+140/600` | 完备性与契约强度检查接入并行 Z3+Bitwuzla 取消竞速 + 健全单不变量 `k`-归纳回退；本轮已标记 `"owner_judged": true` 防止复派 | **通过（已退队）** |
| `be2f203` (`036`) | `src/proof.rs`, `src/main.rs` | `+547/600` | 声明式多证明清单 `cairnc proof verify/summary --manifest`（`cairn.manifest.v1`）与 `--strict-targets`；本轮已标记 `"owner_judged": true` 防止复派 | **通过（已退队）** |
| `5e3efbc` (`P0`) | `src/smt.rs` | `+2/600` | 修复 `QF_LIA` 常量左乘（`k * x` 误编码为 `k * k`）健全性缺陷 | **通过** |

**反灌水与反越界硬纠偏**：
1. **严禁对已实现目标凑单测交包**：任何任务若发现目标能力已在 `main` 实现，严禁堆砌上百行重复测试或越界修改其他目标的文件来凑 PR，必须直接回报已满足或等待新目标。
2. **严守独占文件清单**：Wave 8（`037..040`）4 项任务严禁触达各自 `files` 列表之外的任何源码/测试文件；每项 PR 必过 `sh rsi/scenarios/check-cairn.sh` 与 `python3 -I scripts/check-pr-bloat.py --base origin/main`（`net_prod_loc <= +600`、零新增 `#[allow]`/`#[expect]`/`#[rustfmt::skip]`、零外部 crate、`#![forbid(unsafe_code)]`）。

---

## 2. 全集群 7 生产仓 / 5 后端真实实装基线（`46c000c` 实跑全绿）

| 生产仓 | 后端 | 规格数 | 最新主线与 `46c000c` 实跑硬计数（2027-01-02 UTC） | `--check-total-rules` 与下游驱动短板 |
| :--- | :--- | ---: | :--- | :--- |
| **`thinkseek/spawn`** | Rust + Go + SQL | **17** | `check-cairn-wiring.py` 全绿（`17/17` 接线、`4` 路 Go 同源、`2` SQL 锚点、`4` 审计、`cairnc_lint=21/21`） | 多核 `lint` 仍靠自研脚本遍历（`040`） |
| **`thinkseek/spawn-node`** | Go (`CGO_ENABLED=0`) | **4** | PR #201 (`685b74d`, HEAD `68bc0f6`)；`proof verify --manifest --strict-targets` **4/4**（`843,777` 例，`gofmt -d` 空） | 3/4 规约 0 告警；`pty_credit.ca` 有 2 处 `uncovered_rule`（`consume_send`/`grant_credit`）；常量重复（`038`）+ 缺 `lint --manifest`（`040`） |
| **`cklxx/directkv`** | Rust | **4** | PR #42 (`54ca264`)；`proof verify --manifest --strict-targets` **4/4**（`142,210` 例） | **4/4 规约 0 告警**；Rust 1.98 `clippy::needless_late_init`（`037`）与哨兵常量重复（`038`） |
| **`thinkseek/graft`** | Rust | **2** | PR #179 (`8bef9b1`, HEAD `0842e65`) 已落地 `cairn.manifest.json` + 封堵 `(Maintainer, Write)` 规则洞与 `[G2a]` 篡改绕过；`proof verify --manifest --strict-targets` **2/2**（`563` 例） | **2/2 规约 `total + strong` 0 告警**；等待 `lint --manifest` 收口 CI（`040`） |
| **`thinkseek/pa`** | LLVM IR / C ABI | **6** | PR #120 (`d358311`, HEAD `89abca6`)；基础 `cairnc lint` 0 告警，`cairn.proof-manifest.json` **6/6** 哈希一致（`20,435` 例，`3` 项 `extern "c"`） | `--check-total-rules` 有 2 处 `uncovered_rule`（`pa.approval.evaluate` / `pa.session.step`）；待统一清单校验（`040`） |
| **`thinkseek/mobile-sandbox`** | Rust + TS 双发射 | **1** | PR #52 (`9fcae1a`, HEAD `c1298ce`)；`proof verify --manifest --strict-targets` **1/1**（`81,226` 例） | `sandbox_kernel.ca` 有 3 处 `uncovered_rule`（`guard_action`/`rl_episode_step`/`vm_transition`）；常量重复（`038`）+ 缺 `lint --manifest`（`040`） |
| **`thinkseek/creator`** | Python (`--emit-py`) | **1** | PR #18 (`89510cd`)；`proof verify --manifest --strict-targets` **1/1**（`26,284` 例） | **1/1 规约 0 告警**；响度常量重复（`038`）+ 缺 `lint --manifest`（`040`） |
| **汇总** | **5/5 后端在线** | **35** | **独立仓 `5/5` 接入 `cairn.manifest.v1 --strict-targets`；35 份生产规格 + 自举 1 份（`697` 例）100% 零漂移通过** | 7 处生产 `uncovered_rule` 将在 Wave 8 `040` 落地后通过 `lint --manifest --require-total-rules` 批量封堵 |

---

## 3. Wave 8（`037..040`）并发目标图谱（已解除 `034..036` 锁阻塞 · 4 路互斥 · 13 文件零重叠）

```text
origin/main@46c000c (after: [], 034..036 marked owner_judged=true)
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
