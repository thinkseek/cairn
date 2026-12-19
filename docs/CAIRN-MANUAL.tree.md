# Cairn 唯一设计手册 (SSOT · 5-Primitive Intent & LLVM Compile==Verify Language)

> 结论：`thinkseek/cairn` 用零外部依赖纯 Rust 编译器 `cairnc` 将 `.ca` 意图源码直接下沉为规范 IR 与文本 LLVM IR (`.ll`)，在编译期对原生机器码执行穷举 `rule`/`trace`/`budget` 与跨语言黑盒 `extern` 边界验证，100% 通过后才产出 `libcairn.a`、`cairn.h` 与 `cairn.proof.json`。

```text
thinkseek/cairn [ROOT RULE · SSOT: 唯一设计权威 · 5 原子原语 · 零外部 Crate · Compile == Verify]
├── 0_Five_Atomic_Primitives (如无必要，勿增实体)
│   ├── `type`   ──> 封闭和类型 (Sum) `A | B | C` 与积类型 (Product) `N = { f: T, ... }`，消除无效态与 bool 笛卡尔积
│   │             └── 积类型已全链路落地：`N { f: e }` 字面量、`a.f` 投影（op 体与 rule/trace 谓词）；字段仅 `bool`/`i32`/封闭 enum，规范 IR 输出有序 `fields`；`cairn.h` 发确定性 C99 `typedef struct`，`llvm.rs` 发命名 `%struct.*` + `insertvalue`/`extractvalue`，按 clang SysV 整数聚合约定做 ≤8B 单整数 / 9–16B chunk 元组 / >16B `sret`+`byval` 合法化，`verify.rs` 逐字段穷举并校验
│   ├── `op`     ──> 有界局部计算单元：原生体下沉 LLVM IR，或 `extern "c"|"exec"` 收敛外部黑盒
│   ├── `rule`   ──> 逻辑契约 `when <cond> => <assert>` (统一前置/后置/不变量)
│   ├── `trace`  ──> 有序路径与效果约束 (`forbid` / `require` / `a -> b` / 条件路径)
│   └── `budget` ──> 单调可加资源上界 (`mem <= ...`, `steps <= ...`)，跨 `uses` DAG 静态守恒
│
├── 1_Compiler_Pipeline (确定性四阶段 · 零重型 libLLVM 绑定)
│   ├── Frontend    ──> `lexer.rs` + `parser.rs` + `ast.rs`
│   ├── StaticCheck ──> `check.rs` (DAG 无环 / 类型 / 效果封闭 / 预算单调可加)
│   ├── IR_And_LLVM ──> `ir.rs` (SHA-256 规范 IR) + `llvm.rs` (`verify.ll` / `release.ll` / `cairn.h`)
│   └── VerifyBuild ──> `verify.rs` (clang 编原生码 -> 跑穷举与 FFI 边界校验 -> 100% 通过才产 `libcairn.a` + `cairn.proof.json`)
│
└── 2_Verification_Gate (离线确定性门禁 · <5s)
    └── `scripts/check-cairn.py` ──> 卫生检查 + `docs/feature-map/registry.json` 零野文件 + `cargo test --offline` + `cargo clippy --offline --all-targets -- -D warnings`
```
