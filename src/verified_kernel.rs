#![forbid(unsafe_code)]
//! Embedded self-verified Cairn decision kernel generated from `spec/intent/kernel.ca`.
//!
//! `spec/intent/cairn_verified.rs` begins with the inner attribute `#![forbid(unsafe_code)]`
//! (sealed by `spec/intent/cairn.proof.json`), so it is attached via `#[path]` rather than
//! `include!` while preserving zero-unsafe enforcement and zero edits to the sealed artifact.

#[rustfmt::skip]
#[path = "../spec/intent/cairn_verified.rs"]
mod generated;

pub use generated::*;

pub const EMBEDDED_KERNEL_BYTES: &[u8] = include_bytes!("../spec/intent/cairn_verified.rs");
pub const EXPECTED_KERNEL_CASES: u64 = 697;

pub fn embedded_kernel_sha256() -> String {
    crate::sha256::sha256_hex(EMBEDDED_KERNEL_BYTES)
}

pub fn verify_kernel_invariants() -> Result<u64, String> {
    for d in 0..2 {
        let mode = CairnKernelPolicyMode::from_i32(d)
            .ok_or_else(|| format!("CairnKernelPolicyMode::from_i32({d}) returned None"))?;
        if mode.as_i32() != d {
            return Err(format!("CairnKernelPolicyMode roundtrip failed for {d}"));
        }
    }
    if CairnKernelPolicyMode::from_i32(-1).is_some() || CairnKernelPolicyMode::from_i32(2).is_some()
    {
        return Err("CairnKernelPolicyMode accepted out-of-range discriminant".to_owned());
    }

    for d in 0..5 {
        let status = CairnKernelProofStatus::from_i32(d)
            .ok_or_else(|| format!("CairnKernelProofStatus::from_i32({d}) returned None"))?;
        if status.as_i32() != d {
            return Err(format!("CairnKernelProofStatus roundtrip failed for {d}"));
        }
    }
    if CairnKernelProofStatus::from_i32(-1).is_some()
        || CairnKernelProofStatus::from_i32(5).is_some()
    {
        return Err("CairnKernelProofStatus accepted out-of-range discriminant".to_owned());
    }

    for d in 0..4 {
        let verdict = CairnKernelBudgetVerdict::from_i32(d)
            .ok_or_else(|| format!("CairnKernelBudgetVerdict::from_i32({d}) returned None"))?;
        if verdict.as_i32() != d {
            return Err(format!("CairnKernelBudgetVerdict roundtrip failed for {d}"));
        }
    }
    if CairnKernelBudgetVerdict::from_i32(-1).is_some()
        || CairnKernelBudgetVerdict::from_i32(4).is_some()
    {
        return Err("CairnKernelBudgetVerdict accepted out-of-range discriminant".to_owned());
    }

    let vals = [i32::MIN, -1, 0, 1, i32::MAX];
    let mut budget_cases = 0u64;
    for used_mem in vals {
        for max_mem in vals {
            for used_steps in vals {
                for max_steps in vals {
                    let expected = if used_mem < 0 || max_mem < 0 || used_steps < 0 || max_steps < 0
                    {
                        CairnKernelBudgetVerdict::Overflow
                    } else if used_mem > max_mem {
                        CairnKernelBudgetVerdict::MemExceeded
                    } else if used_steps > max_steps {
                        CairnKernelBudgetVerdict::StepsExceeded
                    } else {
                        CairnKernelBudgetVerdict::WithinBudget
                    };
                    let got = cairn_kernel_check_budget_envelope(
                        used_mem, max_mem, used_steps, max_steps,
                    );
                    if got != expected {
                        return Err(format!(
                            "check_budget_envelope({used_mem}, {max_mem}, {used_steps}, {max_steps}) returned {got:?}, expected {expected:?}"
                        ));
                    }
                    budget_cases += 1;
                }
            }
        }
    }

    let mut extern_cases = 0u64;
    for policy in [
        CairnKernelPolicyMode::RequireReal,
        CairnKernelPolicyMode::AllowStubs,
    ] {
        for has_extern_c in [false, true] {
            for has_stubs in [false, true] {
                let expected = policy != CairnKernelPolicyMode::RequireReal || !has_stubs;
                let got = cairn_kernel_check_extern_policy(policy, has_extern_c, has_stubs);
                if got != expected {
                    return Err(format!(
                        "check_extern_policy({policy:?}, {has_extern_c}, {has_stubs}) returned {got}, expected {expected}"
                    ));
                }
                extern_cases += 1;
            }
        }
    }

    let mut verdict_cases = 0u64;
    for ir_ok in [false, true] {
        for archive_ok in [false, true] {
            for header_ok in [false, true] {
                for rust_ok in [false, true] {
                    for extern_ok in [false, true] {
                        for cases_ok in [false, true] {
                            let all_hash_ok = ir_ok && archive_ok && header_ok && rust_ok;
                            let expected = if !all_hash_ok {
                                CairnKernelProofStatus::TamperedHash
                            } else if !extern_ok {
                                CairnKernelProofStatus::ExternPolicyViolation
                            } else if !cases_ok {
                                CairnKernelProofStatus::CaseCountMismatch
                            } else {
                                CairnKernelProofStatus::Verified
                            };
                            let got = cairn_kernel_decide_proof_verdict(
                                ir_ok, archive_ok, header_ok, rust_ok, extern_ok, cases_ok,
                            );
                            if got != expected
                                || (!all_hash_ok && got == CairnKernelProofStatus::Verified)
                            {
                                return Err(format!(
                                    "decide_proof_verdict({ir_ok}, {archive_ok}, {header_ok}, {rust_ok}, {extern_ok}, {cases_ok}) returned {got:?}, expected {expected:?}"
                                ));
                            }
                            verdict_cases += 1;
                        }
                    }
                }
            }
        }
    }

    let total = budget_cases + extern_cases + verdict_cases;
    if total != EXPECTED_KERNEL_CASES {
        return Err(format!(
            "verified kernel invariant count mismatch: got {total}, expected {EXPECTED_KERNEL_CASES}"
        ));
    }
    Ok(total)
}
