// Real Swift 6 consumer calling Cairn's LLVM-compiled libcairn.a directly via C ABI.
// Proves zero-drift native execution across Swift (iOS) + Rust (pa-core) + C/Kotlin.

@_silgen_name("cairn_pa_approval__evaluate")
func paEvaluate(_ risk: Int32, _ deniedMatch: Bool, _ allowedMatch: Bool) -> Int32

@_silgen_name("cairn_pa_guard__step")
func paGuardStep(
  _ guardState: Int32,
  _ action: Int32,
  _ reqState: Int32,
  _ sameId: Bool,
  _ blankId: Bool
) -> Int32

@_silgen_name("cairn_pa_tools__dispatch")
func paDispatch(_ risk: Int32, _ deniedMatch: Bool, _ allowedMatch: Bool, _ toolId: Int32) -> Int32

// Discriminants match cairn.h (locked by Compile == Verify)
let RISK_LOW: Int32 = 0
let RISK_HIGH: Int32 = 2
let VERDICT_AUTO_ALLOW: Int32 = 0
let VERDICT_REQUIRE_APPROVAL: Int32 = 1
let VERDICT_DENY: Int32 = 2

let GUARD_IDLE: Int32 = 0
let GUARD_CONFIRMING: Int32 = 1
let GUARD_SUBMITTED: Int32 = 2
let ACTION_BEGIN: Int32 = 0
let ACTION_CONFIRM: Int32 = 1
let STATE_PENDING: Int32 = 0

let OUTCOME_EXECUTED: Int32 = 0
let OUTCOME_PENDING: Int32 = 1
let OUTCOME_DENIED: Int32 = 2

precondition(paEvaluate(RISK_HIGH, false, true) == VERDICT_REQUIRE_APPROVAL)
precondition(paEvaluate(RISK_LOW, true, true) == VERDICT_DENY)
precondition(paEvaluate(RISK_LOW, false, true) == VERDICT_AUTO_ALLOW)

// Two-step confirmation: Idle -> Begin -> Confirming -> Confirm(sameId=true) -> Submitted
let s1 = paGuardStep(GUARD_IDLE, ACTION_BEGIN, STATE_PENDING, true, false)
precondition(s1 == GUARD_CONFIRMING)
// Wrong ID confirm must NOT submit!
precondition(paGuardStep(s1, ACTION_CONFIRM, STATE_PENDING, false, false) == GUARD_CONFIRMING)
// Matching ID confirm submits!
let s2 = paGuardStep(s1, ACTION_CONFIRM, STATE_PENDING, true, false)
precondition(s2 == GUARD_SUBMITTED)

// Compositional dispatch through linked extern C black-box
precondition(paDispatch(RISK_HIGH, false, true, 7) == OUTCOME_PENDING)
precondition(paDispatch(RISK_LOW, true, true, 7) == OUTCOME_DENIED)
precondition(paDispatch(RISK_LOW, false, true, 7) == OUTCOME_EXECUTED)

print("SWIFT_CAIRN_FFI_OK")
