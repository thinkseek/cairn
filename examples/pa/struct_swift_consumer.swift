// Real Swift 6 consumer for Cairn product-struct FFI golden vectors.
//
// The `@frozen` structs below are the JSON DTOs whose field order/widths match
// the generated cairn.h layouts (DecisionBadge keeps the same 3-byte internal
// padding). Foundation loads `struct_golden_vectors.json` (schema
// cairn.struct_golden.v1), the single source of truth for expected fields.
//
// The actual C ABI calls go through the generated cairn.h bridging header passed
// with `-import-objc-header <build>/cairn.h`. This matters for the >16B
// GuardEnvelope tier: the SysV ABI returns it via sret and passes the 20-byte
// input on the stack, which the Clang importer lowers correctly, whereas a
// bare `@_silgen_name` Swift struct signature follows Swift's own convention and
// diverges. The imported `cairn_pa_policy_struct_*` types are converted
// field-by-field from/to the `@frozen` DTOs.
//
// Every vector id carries a literal `golden_struct:<id>` anchor;
// tests/ffi_struct_golden.rs verifies coverage.

import Foundation

// MARK: - C-layout DTOs (mirror cairn.h)

@frozen public struct DecisionBadgeDTO {
  public var allow: Bool
  public var code: Int32
}

@frozen public struct AuditRequestDTO {
  public var risk: Int32
  public var tool_id: Int32
  public var allowed: Bool
  public var denied: Bool
}

@frozen public struct GuardEnvelopeDTO {
  public var risk: Int32
  public var tool_id: Int32
  public var attempts: Int32
  public var budget_tag: Int32
  public var policy_code: Int32
}

// MARK: - Explicit per-vector marker anchors

let goldenStructMarkers: [String] = [
  "golden_struct:eval_req_low_allowed",
  "golden_struct:eval_req_low_denied",
  "golden_struct:eval_req_medium_allowed",
  "golden_struct:eval_req_high_allowed",
  "golden_struct:eval_req_low_not_allowed",
  "golden_struct:eval_req_high_denied",
  "golden_struct:norm_env_steady",
  "golden_struct:norm_env_negative_attempts",
  "golden_struct:norm_env_zero",
  "golden_struct:norm_env_high_values",
  "golden_struct:check_env_steady",
  "golden_struct:check_env_clamp",
  "golden_struct:check_env_zero",
  "golden_struct:dispatch_low_allowed",
  "golden_struct:dispatch_denied",
  "golden_struct:dispatch_medium_pending",
]
let goldenStructMarkerSet = Set(goldenStructMarkers)

// MARK: - JSON loading

struct StructVector {
  let id: String
  let symbol: String
  let input: [String: Any]
  let expected: [String: Any]
}

enum StructLoadError: Error, CustomStringConvertible {
  case parse(String)
  var description: String {
    switch self {
    case .parse(let msg): return "invalid struct golden vectors: \(msg)"
    }
  }
}

func loadVectors(path: String) throws -> [StructVector] {
  let data = try Data(contentsOf: URL(fileURLWithPath: path))
  let object: Any
  do {
    object = try JSONSerialization.jsonObject(with: data, options: [])
  } catch {
    throw StructLoadError.parse(String(describing: error))
  }
  guard let root = object as? [String: Any] else {
    throw StructLoadError.parse("root is not an object")
  }
  guard root["schema"] as? String == "cairn.struct_golden.v1" else {
    throw StructLoadError.parse("unexpected schema")
  }
  guard let rawVectors = root["vectors"] as? [[String: Any]] else {
    throw StructLoadError.parse("missing vectors array")
  }
  return rawVectors.map { raw in
    StructVector(
      id: raw["id"] as? String ?? "<missing-id>",
      symbol: raw["symbol"] as? String ?? "<missing-symbol>",
      input: raw["input"] as? [String: Any] ?? [:],
      expected: raw["expected"] as? [String: Any] ?? [:]
    )
  }
}

func int32(_ dict: [String: Any], _ key: String) -> Int32 {
  (dict[key] as? NSNumber)?.int32Value ?? 0
}
func boolValue(_ dict: [String: Any], _ key: String) -> Bool {
  (dict[key] as? NSNumber)?.boolValue ?? false
}

// MARK: - DTO <-> imported C struct conversion

func makeAudit(_ f: [String: Any]) -> cairn_pa_policy_struct_AuditRequest {
  cairn_pa_policy_struct_AuditRequest(
    risk: int32(f, "risk"),
    tool_id: int32(f, "tool_id"),
    allowed: boolValue(f, "allowed"),
    denied: boolValue(f, "denied")
  )
}

func makeEnvelope(_ f: [String: Any]) -> cairn_pa_policy_struct_GuardEnvelope {
  cairn_pa_policy_struct_GuardEnvelope(
    risk: int32(f, "risk"),
    tool_id: int32(f, "tool_id"),
    attempts: int32(f, "attempts"),
    budget_tag: int32(f, "budget_tag"),
    policy_code: int32(f, "policy_code")
  )
}

/// Returns a human-readable mismatch description, or nil when every expected
/// field matches.
func badgeMismatch(_ got: cairn_pa_policy_struct_DecisionBadge,
                   _ expected: [String: Any]) -> String? {
  if let want = expected["allow"] as? NSNumber, got.allow != want.boolValue {
    return "allow expected=\(want.boolValue) actual=\(got.allow)"
  }
  if let want = expected["code"] as? NSNumber, got.code != want.int32Value {
    return "code expected=\(want.int32Value) actual=\(got.code)"
  }
  return nil
}

func envelopeMismatch(_ got: cairn_pa_policy_struct_GuardEnvelope,
                       _ expected: [String: Any]) -> String? {
  let actual: [String: Int32] = [
    "risk": got.risk,
    "tool_id": got.tool_id,
    "attempts": got.attempts,
    "budget_tag": got.budget_tag,
    "policy_code": got.policy_code,
  ]
  for (key, value) in expected {
    guard let want = (value as? NSNumber)?.int32Value else {
      return "expected field \(key) is not an integer"
    }
    guard let have = actual[key] else {
      return "unknown GuardEnvelope field `\(key)`"
    }
    if have != want {
      return "\(key) expected=\(want) actual=\(have)"
    }
  }
  return nil
}

// MARK: - Main

let vectorsPath = CommandLine.arguments.count > 1
  ? CommandLine.arguments[1]
  : "examples/pa/struct_golden_vectors.json"

let vectors: [StructVector]
do {
  vectors = try loadVectors(path: vectorsPath)
} catch {
  fputs("SWIFT struct golden load failed: \(error)\n", stderr)
  exit(1)
}

for vector in vectors {
  let marker = "golden_struct:\(vector.id)"
  guard goldenStructMarkerSet.contains(marker) else {
    fputs("\(marker) ERROR missing Swift marker anchor\n", stderr)
    exit(1)
  }

  var mismatch: String?
  switch vector.symbol {
  case "cairn_pa_policy_struct__evaluate_request":
    let got = cairn_pa_policy_struct__evaluate_request(makeAudit(vector.input))
    mismatch = badgeMismatch(got, vector.expected)
  case "cairn_pa_policy_struct__dispatch_badge":
    let got = cairn_pa_policy_struct__dispatch_badge(makeAudit(vector.input))
    mismatch = badgeMismatch(got, vector.expected)
  case "cairn_pa_policy_struct__normalize_envelope":
    let got = cairn_pa_policy_struct__normalize_envelope(makeEnvelope(vector.input))
    mismatch = envelopeMismatch(got, vector.expected)
  case "cairn_pa_policy_struct__check_envelope":
    let got = cairn_pa_policy_struct__check_envelope(makeEnvelope(vector.input))
    mismatch = envelopeMismatch(got, vector.expected)
  default:
    fputs("\(marker) ERROR unknown symbol \(vector.symbol)\n", stderr)
    exit(1)
  }

  if let mismatch {
    fputs("\(marker) FAIL \(mismatch)\n", stderr)
    exit(1)
  }
  print("\(marker) PASS")
}

print("SWIFT_CAIRN_STRUCT_FFI_OK \(vectors.count)")
