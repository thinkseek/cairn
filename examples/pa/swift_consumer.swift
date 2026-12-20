// Real Swift 6 consumer calling Cairn's LLVM-compiled libcairn.a directly via C ABI.
// Proves zero-drift native execution across Swift (iOS) + Rust (pa-core) + C/Kotlin.
//
// Objective 8: expectations are loaded from the shared
// `examples/pa/golden_vectors.json` (schema cairn.golden.v1). The typed entry
// points below and the `SWIFT_CAIRN_FFI_OK` marker are preserved so the legacy
// E2E gate keeps passing.

import Foundation

@_silgen_name("cairn_pa_approval__evaluate")
func paEvaluate(_ risk: Int32, _ deniedMatch: Bool, _ allowedMatch: Bool) -> Int32

@_silgen_name("cairn_pa_approval__decide")
func paDecide(_ state: Int32, _ decision: Int32, _ expired: Bool) -> Int32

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
let RISK_MEDIUM: Int32 = 1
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

// ---- Objective 8: shared golden corpus -------------------------------------

struct GoldenArg {
  let ty: String
  let value: Int32
}

struct GoldenVector {
  let id: String
  let symbol: String
  let args: [GoldenArg]
  let expected: Int32
}

// Explicit per-vector marker anchors. tests/ffi_golden.rs verifies every JSON id
// appears here as `golden:<id>`; a new vector without an anchor fails the gate.
let goldenMarkers: [String] = [
  "golden:eval_low_auto_allow",
  "golden:eval_low_denied_match",
  "golden:eval_low_no_allowed_match",
  "golden:eval_medium_allowed",
  "golden:eval_medium_denied",
  "golden:eval_high_allowed",
  "golden:eval_high_denied",
  "golden:eval_high_no_matches",
  "golden:decide_pending_approve",
  "golden:decide_pending_deny",
  "golden:decide_pending_expired",
  "golden:decide_approved_sticky",
  "golden:decide_denied_sticky",
  "golden:decide_expired_sticky",
  "golden:guard_idle_begin",
  "golden:guard_confirm_match",
  "golden:guard_confirm_wrong_id",
  "golden:guard_reset_from_confirming",
  "golden:guard_cancel_confirming",
  "golden:guard_cancel_idle",
  "golden:guard_begin_blank_id",
  "golden:guard_begin_wrong_req_state",
  "golden:guard_submitted_begin_same",
  "golden:guard_submitted_begin_diff_id",
  "golden:dispatch_low_executed",
  "golden:dispatch_denied",
  "golden:dispatch_high_pending",
  "golden:dispatch_medium_pending",
  "golden:dispatch_low_not_allowed",
  "golden:dispatch_denied_high",
  "golden:dispatch_medium_no_match",
  "golden:dispatch_low_executed_negative_tool",
]
let goldenMarkerSet = Set(goldenMarkers)

enum GoldenLoadError: Error, CustomStringConvertible {
  case missing(String)
  case parse(String)
  var description: String {
    switch self {
    case .missing(let path): return "golden vectors not found at \(path)"
    case .parse(let msg): return "invalid golden vectors: \(msg)"
    }
  }
}

func resolveVectorsPath() -> String {
  var candidates: [String] = []
  if CommandLine.arguments.count > 1 {
    candidates.append(CommandLine.arguments[1])
  }
  candidates.append("examples/pa/golden_vectors.json")
  candidates.append("./examples/pa/golden_vectors.json")
  for path in candidates {
    if FileManager.default.fileExists(atPath: path) {
      return path
    }
  }
  return candidates.first ?? "examples/pa/golden_vectors.json"
}

func loadVectors(path: String) throws -> [GoldenVector] {
  let url = URL(fileURLWithPath: path)
  let data = try Data(contentsOf: url)
  let object: Any
  do {
    object = try JSONSerialization.jsonObject(with: data, options: [])
  } catch {
    throw GoldenLoadError.parse(String(describing: error))
  }
  guard let root = object as? [String: Any] else {
    throw GoldenLoadError.parse("root is not an object")
  }
  guard root["schema"] as? String == "cairn.golden.v1" else {
    throw GoldenLoadError.parse("unexpected schema")
  }
  guard let rawVectors = root["vectors"] as? [[String: Any]] else {
    throw GoldenLoadError.parse("missing vectors array")
  }
  return rawVectors.map { raw in
    let id = raw["id"] as? String ?? "<missing-id>"
    let symbol = raw["symbol"] as? String ?? "<missing-symbol>"
    let expected = (raw["expected"] as? NSNumber)?.int32Value ?? 0
    let rawArgs = raw["args"] as? [[String: Any]] ?? []
    let args = rawArgs.map { a in
      GoldenArg(
        ty: a["ty"] as? String ?? "i32",
        value: (a["value"] as? NSNumber)?.int32Value ?? 0
      )
    }
    return GoldenVector(id: id, symbol: symbol, args: args, expected: expected)
  }
}

func gInt(_ args: [GoldenArg], _ index: Int) -> Int32 { args[index].value }
func gBool(_ args: [GoldenArg], _ index: Int) -> Bool { args[index].value != 0 }

func dispatchGolden(_ vector: GoldenVector) -> Int32 {
  let args = vector.args
  switch vector.symbol {
  case "cairn_pa_approval__evaluate":
    return paEvaluate(gInt(args, 0), gBool(args, 1), gBool(args, 2))
  case "cairn_pa_approval__decide":
    return paDecide(gInt(args, 0), gInt(args, 1), gBool(args, 2))
  case "cairn_pa_guard__step":
    return paGuardStep(
      gInt(args, 0), gInt(args, 1), gInt(args, 2), gBool(args, 3), gBool(args, 4)
    )
  case "cairn_pa_tools__dispatch":
    return paDispatch(gInt(args, 0), gBool(args, 1), gBool(args, 2), gInt(args, 3))
  default:
    fatalError("unknown cairn symbol \(vector.symbol)")
  }
}

// ---- Legacy typed smoke checks (kept verbatim for the original E2E) ----------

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

// ---- Shared golden corpus assertions ----------------------------------------

let vectorsPath = resolveVectorsPath()
let vectors: [GoldenVector]
do {
  vectors = try loadVectors(path: vectorsPath)
} catch {
  fputs("SWIFT golden load failed: \(error)\n", stderr)
  exit(1)
}

for vector in vectors {
  let marker = "golden:\(vector.id)"
  precondition(goldenMarkerSet.contains(marker), "missing Swift marker for \(vector.id)")
  let actual = dispatchGolden(vector)
  if actual != vector.expected {
    fputs("\(marker) FAIL expected=\(vector.expected) actual=\(actual)\n", stderr)
    exit(1)
  }
  print("\(marker) PASS actual=\(actual)")
}

print("SWIFT_CAIRN_FFI_OK \(vectors.count)")
