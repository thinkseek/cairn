/*
 * Objective 018: real struct-taking / struct-returning extern "c" black box for
 * pa.policy_struct.audit_badge.
 *
 * Includes the generated cairn.h directly (objective 019's `-I <out_dir>` makes
 * the generated typedefs visible) and implements pa_ext_audit_badge with the
 * exact cairn_pa_policy_struct_AuditRequest / DecisionBadge layouts, so the
 * SysV ABI convergence is exercised with genuine struct values on both sides.
 *
 * This file has no golden expectation table: expected outputs live solely in
 * struct_golden_vectors.json and are asserted by the generated C driver and the
 * Rust / Python / Swift / Kotlin consumers.
 */

#include "cairn.h"

#include <stdbool.h>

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
