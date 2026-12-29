/*
 * Objective 018: real struct-taking / struct-returning extern "c" black box for
 * pa.policy_struct.audit_badge.
 *
 * Declares the exact generated-wide typedef layouts locally (matching the
 * emitted cairn.h `cairn_pa_policy_struct_AuditRequest` /
 * `cairn_pa_policy_struct_DecisionBadge` definitions) so extern inputs stay
 * free of quoted `#include "cairn.h"` directives, which the fail-closed
 * verifier rejects. The SysV ABI convergence is exercised with genuine struct
 * values on both sides.
 *
 * This file has no golden expectation table: expected outputs live solely in
 * struct_golden_vectors.json and are asserted by the generated C driver and the
 * Rust / Python / Swift / Kotlin consumers.
 */

#include <stdbool.h>
#include <stdint.h>

enum { CAIRN_PA_APPROVAL_RISKLEVEL_LOW = 0 };

typedef struct cairn_pa_policy_struct_AuditRequest {
  int32_t risk;
  int32_t tool_id;
  bool allowed;
  bool denied;
} cairn_pa_policy_struct_AuditRequest;

typedef struct cairn_pa_policy_struct_DecisionBadge {
  bool allow;
  int32_t code;
} cairn_pa_policy_struct_DecisionBadge;

cairn_pa_policy_struct_DecisionBadge
pa_ext_audit_badge(cairn_pa_policy_struct_AuditRequest req) {
  cairn_pa_policy_struct_DecisionBadge badge;
  badge.allow = false;
  badge.code = 1; /* RequireApproval */

  if (req.denied) {
    badge.code = 2; /* Deny */
  } else if (req.risk == CAIRN_PA_APPROVAL_RISKLEVEL_LOW && req.allowed) {
    badge.allow = true; /* AutoAllow */
    badge.code = 0;
  }
  return badge;
}
