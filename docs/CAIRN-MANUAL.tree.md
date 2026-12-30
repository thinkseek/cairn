# Cairn 唯一设计手册 (SSOT · 5-Primitive Intent & LLVM Compile==Verify Language)

> 结论：`thinkseek/cairn` 用零外部依赖纯 Rust 编译器 `cairnc` 将 `.ca` 意图源码直接下沉为全语义规范 IR (`cairn.ir.v2`) 与文本 LLVM IR (`.ll`)，经双后端 (`clang-llvm` / `zig-cc-llvm` / `c99-fallback`) 编译后，在编译期对原生机器码执行 `bool`/封闭和类型穷举 + `i32` 边界完备代表域（非全 `2^32` 穷举）的 `rule`/`trace`/`budget` 与 fail-closed `extern "c"` / 无 shell POSIX `extern "exec"` 边界验证；100% 通过后才产出字节可复现的 `libcairn.a`、`cairn.h` 与可独立校验的 `cairn.proof.json` (`cairn.proof.v1`)，并支持可选 `cairn.lock.json` (`cairn.lock.v1`) 漂移锁。

```text
thinkseek/cairn [ROOT RULE · SSOT: 唯一设计权威 · 5 原子原语 · 零外部 Crate · Compile == Verify]
├── 0_Five_Atomic_Primitives (如无必要，勿增实体)
│   ├── `type`   ──> 封闭和类型 (Sum) `A | B | C` 与积类型 (Product) `N = { f: T, ... }`，消除无效态与 bool 笛卡尔积
│   │             └── 积类型已全链路落地：`N { f: e }` 字面量与 `N { f: e, ..base }` 结构体更新（静态校验基类型并展开为确定性显式字段）、`a.f` 投影（op 体与 rule/trace 谓词）；字段支持 `bool`/`i32`/`i64`/封闭 enum（`i64` 字面量带 `i64` 后缀如 `0i64` / `-9223372036854775808i64`，严禁与 `i32` 隐式混用），规范 IR 输出有序 `fields`；`cairn.h` 发确定性 C99 `typedef struct`，`llvm.rs` 发命名 `%struct.*` + `insertvalue`/`extractvalue`，按 clang SysV 整数聚合约定做 ≤8B 单整数 / 9–16B chunk 元组 / >16B `sret`+`byval` 合法化，`verify.rs` 按字段域校验（`bool`/封闭 enum 穷举，`i32`/`i64` 边界完备代表域）
│   ├── `op`     ──> 有界局部计算单元：
│   │             ├── 原生体：下沉 LLVM IR / C99 fallback / 全栈零 FFI 源码后端（`--emit-rust` 零 unsafe Rust、`--emit-go` 纯 Go `CGO_ENABLED=0` + `--go-package`、`--emit-ts` 零依赖可擦除 TypeScript（`i64` 映射 `bigint` + `BigInt.asIntN(64, ...)`）、`--emit-py` 零依赖 Python 3.9+、`--emit-all` 一键全发；共享块级遮蔽安全后向活跃性与死存储/死初值消除，保持零 `#![allow]` 且 `rustc -D warnings` / `go vet` / `tsc --strict --erasableSyntaxOnly` 零告警）；支持 `let`（含块级与同块遮蔽）、局部/参数重赋值 (`name = expr;`)、`if`/`else`、编译期穷举校验的封闭枚举 `match`（支持单变体、`A | B` 或模式、可选 `_` 通配、不可达与重复分支报错、LLVM 原生 `switch` 跳转表）、`return`、静态有界循环 `repeat N { ... }`、显式全定义整数转换 `i64(expr)`（符号扩展）/ `i32(expr)`（确定性二补码截断，全后端与 SMT 位级一致），以及全 32-bit/64-bit 确定性无 UB 算术 `+`/`-`/`*`/`/`/`%`（`/ 0` 与 `% 0` 返回 `0`，`MIN / -1 == MIN`，`MIN % -1 == 0`）
│   │             ├── `extern "c"`：默认 fail-closed 策略 (`ExternPolicy::RequireReal`)，缺少 `--extern <file.c|file.o>` 拒绝验证与产出；仅 `--allow-extern-stubs` (`ExternPolicy::AllowStubs`) 显式放行合成零值桩，并将 `extern_policy` 与 `extern_stubbed` 写入 `cairn.proof.json`
│   │             └── `extern "exec"`：无 shell POSIX `fork`/`execv`/`waitpid` 进程黑盒 (`cairn_rt_exec`，无参返回 `i32` 退出码；具副作用不可声明 `trace forbid io`、不可被纯 op 调用，永不合成桩)
│   ├── `rule`   ──> 逻辑契约 `when <cond> => <assert>` (统一前置/后置 via `out`/不变量，支持积类型字段投影与纯原生辅助 `op` 调用；静态+SMT 双重拒绝不引用 `out` 的空洞契约、不可满足 `when` 与恒真 `=> true`/`x == x` 伪契约；头部子句兼容可选尾分号 `;`)
│   ├── `trace`  ──> 有序路径与效果约束 (`forbid` / `require` / `a -> b` / `when <cond> => (...)`)
│   ├── `budget` ──> 单调可加资源上界 (`mem <= ...`, `steps <= ...`，或 `budget auto` 按调用 DAG 拓扑自动物化精确紧上界并受 `mem <= 65536B, steps <= 4096` 硬安全帽约束)，溢出安全受检 `u64` 代数 (`BudgetCost` / `BudgetDimension` / `BudgetError::{Overflow, UnderDeclared}`：`checked_add`、`repeat N` 用 `checked_mul` + 1 头部步、分支取 `max`，跨 `uses` DAG 静态守恒且永不静默回绕；显式预算不足诊断附带最小紧 `budget mem <= XB, steps <= Y` 修复提示，`TAUTOLOGICAL RULE` 附带约束 `out` 的修复提示)
│   └── `protocol` ──> 多步状态机协议验证 (`protocol Name { state: T; init: op; bound: K; step: op...; invariant name: pred }`)：复用原生 `type`/`op` 零重复建模，经 Z3 BMC (`t=0..=K`) + 1-step 无界归纳 (`t=0..∞`) 验证全部交错状态转移并打印带枚举名解码的精确多步反例轨迹；同时对状态转移 `op` 照常发射零 FFI Rust/Go/TS/Py/LLVM 代码（`tests/protocol_bmc.rs` + `examples/spawn-lease-protocol/lease_protocol.ca`）
│
├── 1_Compiler_Pipeline (确定性五阶段 · 零重型 libLLVM 绑定)
│   ├── Frontend    ──> `lexer.rs` + `parser.rs` + `ast.rs`
│   ├── StaticCheck ──> `check.rs` (`uses` DAG 无环 / 类型与积类型 / `forbid io` 效果封闭 / 溢出安全可加预算代数 `BudgetCost` + `BudgetError`)
│   ├── IR_And_LLVM ──> `ir.rs` (`cairn.ir.v2` 全语义规范 IR，覆盖全部 5 原语及原生体/规则/追踪/预算 + SHA-256) + `llvm.rs` (`verify.ll` / `release.ll` / `cairn.h`) + `sha256.rs`
│   ├── VerifyBuild ──> `smt.rs` + `eval.rs` + `verify.rs`
│   │             ├── 内容寻址 SMT 证明缓存 (`smt.rs`)：仅缓存成功判定，按 `sha256("cairn-smt-cache-v1\0" || solver || "\0" || solver_version || "\0" || smt2_query_bytes)` 以 op/protocol 为粒度落盘（`$CAIRN_SMT_CACHE_DIR` / `$XDG_CACHE_HOME/cairn/smt-v1` / `$HOME/.cache/cairn/smt-v1`，`0700` 目录 + 原子 rename，`CAIRN_SMT_CACHE=0` 关闭，永不缓存失败/超时）；`--fast` / `--no-native-lib` 零 `clang`/`ar` 纯目标快速构建：并行运行 `eval.rs` 进程内 AST 求值（真实代表域、step budget、trace、rule 检查，零 unsafe，复用 `proof_semantics.rs` 解释器内核）+ Z3 SMT 证明，产出 `cairn.ir.json`/`cairn.h`/`verify.ll`/`release.ll`/目标源码与 `backend: "inproc-eval-smt"` 的 `cairn.proof.json`（不生成 `libcairn.a`，`cairnc proof verify` 独立校验；声明 `extern "c"`/`extern "exec"` 或未请求任何目标时 fail-closed 拒绝）
│   │             ├── 全 `2^32` 精确 SMT 证明 (`smt.rs`)：当主机存在 `z3` 或 `bitwuzla` 时，对纯原生 op 自动做全 `2^32` 精确形式化证明——线性/常量乘除模 op 在 `z3` 上走精确 32-bit 回绕 `QF_LIA` 编码 + 单 op 增量 `(push 1)/(pop 1)` 批验（毫秒级，消除 `repeat` 多桶求和位爆超时）；非线性 `QF_NIA` 常开路径敏感 `i128` 区间抽象解释与精确化简（区间证明无回绕时直接发射纯算术，`div`/`mod` 正数区间与 `i32(i64)` 转换仅在有界域内简化），`z3` 上再叠加 100% 健全的 Body-NoWrap 分解快速路径（按执行路径收集溢出/除零义务并行证明，`(=> path obligation)` 与断言查询批验，查询超时自适应 `2000–3000ms`），任何原始路径不确定或失败自动回退精确 `QF_NIA` 并对全部 `QF_NIA` op/protocol 缺失项并行回退 `QF_BV`（`std::thread::scope`，保留确定性首个错误顺序；SMT 超时诊断附带闭合式 base-split/显式范围守卫修复提示）；超大笛卡尔积 op (`> 1_000_000` 例) 的原生 C 驱动收敛到受界冒烟锚点集 (`<= 65_536` 例)，无 SMT 求解器且超限时 fail-closed 拒绝（支持 `CAIRN_REQUIRE_SMT=1` / `CAIRN_DISABLE_SMT=1` / `CAIRN_SMT_BIN` / `CAIRN_SMT_TIMEOUT_MS`）
│   │             ├── 诚实校验域：`bool`/封闭 enum 穷举 (`Domain::Exhaustive`)，中小规模 op (`<= 1_000_000`) 保持精确边界完备代表域 (`Domain::Representatives`)；反例输出 `domain: exhaustive`、`domain: representatives[<n>]` 或 `COUNTEREXAMPLE (SMT QF_BV / z3)`
│   │             ├── 双后端选择：`clang-llvm` (`clang`) / `zig-cc-llvm` (`zig cc`) / `c99-fallback` (`cc`/`gcc`)，支持环境变量 `CAIRN_REQUIRE_LLVM=1`、`CAIRN_FORCE_C99_FALLBACK=1`
│   │             ├── 多后端差分模糊验证 (`tests/smt_and_arith.rs` + `tests/polyglot_emit.rs`)：200 组确定性随机 op 覆盖 Reference Interpreter / LLVM `-O2` / C99 / `--emit-rust` (`-D warnings`) / `--emit-go` (`CGO_ENABLED=0` + `go vet`) / `--emit-ts` (Node 原生运行) / `--emit-py` (Python 3) 全位级一致
│   │             └── 字节可复现产物：`cairn.ir.json`、`verify.ll`、`release.ll`、`cairn.h`、`libcairn.a`（以及按需生成的 `cairn_verified.{rs,go,ts,py}` 与 `go_package`/`{rust,go,ts,py}_sha256`）及 `sources` 按 `(path, sha256)` 规范排序的 `cairn.proof.json` (`cairn.proof.v1`)；100% 通过后才落盘
│   └── ProofVerify ──> `json.rs` (纯标准库严格 JSON 解析/序列化) + `proof.rs` (`cairnc proof verify` 独立可证伪证明校验：零编译器/归档器子进程，校验 `cairn.proof.v1`、源码 SHA-256、重算 `cairn.ir.v2`、`verify.ll`/`release.ll` 与全部已发射零 FFI 源码摘要并核对磁盘产物；`emitted_targets` 显式列出发射目标且未声明摘要的磁盘产物 fail-closed；当求解器可用时重跑 SMT 校验全部 `rule` 与 `protocol` BMC/归纳证书；`--require-real-externs` 必须绑定非空有序 `extern_inputs` 摘要且解析到定义全部 `extern "c"` 符号的真实输入；不重新编译归档，未签名清单本身只证明一致性与契约重验，验证外来包应使用来自可信构建渠道的 `--proof-sha256 <hex>`）
│
├── 2_CLI_And_Lock_Contract (`src/main.rs`)
│   ├── Commands    ──> `lint` / `check` / `build` / `verify` / `proof verify` / `proof summary` / `proof diff` / `self-verify` / `--help|-h`；标志 `--out`、`--extern`、`--allow-extern-stubs`、`--lock`、`--source-root`、`--emit-rust`、`--emit-go`、`--go-package`、`--emit-ts`、`--emit-py`、`--emit-all`、`--fast`/`--no-native-lib`、`lint --check-total-rules|--smt`（含单条 `rule` 的部分覆盖检查与精确未覆盖 witness）、`--json`
│   ├── ExitCodes   ──> `0` (Ok) / `2` (Usage: `usage`) / `3` (Check: `input`|`check`) / `4` (Verify: `verify`) / `5` (Drift: `lock`|`proof`)
│   ├── JsonSchema  ──> `--json` 单行 stdout 输出 `cairn.cli.v1` (`schema`/`ok`/`command` + 非空 `kind`/`message`/`verified_cases`/`ir_sha256`)
│   └── ContentLock ──> `--lock <cairn.lock.json>` (`cairn.lock.v1`，`sources` 按路径排序；`build` 命中 `CacheHit` 免重编，`verify --lock` 零编译器漂移门禁，缺失或篡改返回退出码 `5`)
│
├── 3_Cross_Language_FFI_Golden_Corpus
│   ├── Corpus      ──> `examples/pa/golden_vectors.json` (`cairn.golden.v1`，32 组共享向量覆盖 `pa.approval.evaluate`/`decide`、`pa.guard.step`、`pa.tools.dispatch`)
│   ├── Consumers   ──> 同源验证产物 `libcairn.a`/`release.o` + `examples/pa/extern_impl.c` 跨 5 消费层互验：C (`tests/ffi_golden.rs`)、Rust (`examples/pa/rust_consumer.rs`)、Python/ctypes CLI (`examples/pa/golden_cli.py`)、Swift (`examples/pa/swift_consumer.swift`)、Kotlin/JNI (`examples/pa/kotlin/CairnFfi.kt` + `examples/pa/kotlin/cairn_jni.c`)
│   └── Domains     ──> 跨领域零 FFI 5 后端旗舰实例：`examples/cairnx-exchange/`（8,300+ LOC 4 语言端到端可运行衍生品清算交易所，5-unit DAG + Z3 2^64 证明 + Go WAL/SSE + Browser TS + Python 压测审计 + Rust 独立验真，`tests/cairnx_kernel.rs` + `run_e2e.py`）、`examples/fintech-ledger/ledger.ca`（金融手续费守恒/保证金风控/订单状态机）与 `examples/safety-bms/bms.ca`（嵌入式 EV BMS 急停联锁与热降额，`tests/domain_examples.rs`）
│
└── 4_Verification_Gate (离线确定性门禁 · <5s)
    ├── `scripts/check-cairn.py`    ──> 卫生检查 + `docs/feature-map/registry.json` 零野文件 + 自举 SHA-256 校验 + 防写肥门禁（离线自检 + PR CI / `CAIRN_PR_BASE` 差量执行）+ `cargo test --offline` + `cargo clippy --offline --all-targets -- -D warnings` + `cairnc self-verify --json` + 全仓 `.ca` 零告警 `cairnc lint`
    └── `scripts/check-pr-bloat.py` ──> PR 内存 `rustfmt` 差量 LOC（防单行压缩绕过且免疫未改文件漂移）+ `src/**/*.rs` 触达/新增文件数上限 + 新增 `#[allow(...)]`/横幅注释拦截
```
