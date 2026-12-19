//! Deterministic Canonical IR serializer + SHA-256 digest.

use crate::ast::*;
use crate::check::ResolvedProgram;
use crate::sha256::sha256_hex;

pub fn emit_canonical_ir(prog: &ResolvedProgram) -> (String, String) {
    let mut out = String::new();
    out.push_str("{\n  \"schema\": \"cairn.ir.v1\",\n  \"units\": [\n");
    for (ui, u) in prog.units.iter().enumerate() {
        out.push_str("    {\n");
        out.push_str(&format!("      \"name\": \"{}\",\n", esc(&u.name)));
        out.push_str(&format!("      \"version\": {},\n", u.version));
        out.push_str("      \"uses\": [");
        for (di, d) in u.uses.iter().enumerate() {
            if di > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("\"{}\"", esc(d)));
        }
        out.push_str("],\n      \"types\": [");
        for (ti, td) in u.types.iter().enumerate() {
            if ti > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!(
                "{{\"name\": \"{}\", \"variants\": [",
                esc(&td.name)
            ));
            for (vi, v) in td.variants.iter().enumerate() {
                if vi > 0 {
                    out.push_str(", ");
                }
                out.push_str(&format!("\"{}\"", esc(v)));
            }
            out.push(']');
            // Product types carry an ordered field descriptor. Enum output is
            // kept byte-identical to the v1 shape above (no extra `kind` key).
            if let Some(fields) = td.fields() {
                out.push_str(", \"kind\": \"struct\", \"fields\": [");
                for (fi, f) in fields.iter().enumerate() {
                    if fi > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&format!(
                        "{{\"name\": \"{}\", \"type\": \"{}\"}}",
                        esc(&f.name),
                        esc(&type_ref_name(&f.ty))
                    ));
                }
                out.push(']');
            }
            out.push('}');
        }
        out.push_str("],\n      \"ops\": [\n");
        for (oi, op) in u.ops.iter().enumerate() {
            let q = format!("{}.{}", u.name, op.name);
            let c_sym = &prog.c_symbols[&q];
            let kind = match &op.body {
                OpBody::Native(_) => "native",
                OpBody::ExternC { .. } => "extern_c",
                OpBody::ExternExec { .. } => "extern_exec",
            };
            out.push_str("        {\n");
            out.push_str(&format!("          \"name\": \"{}\",\n", esc(&op.name)));
            out.push_str(&format!("          \"kind\": \"{kind}\",\n"));
            out.push_str(&format!("          \"c_symbol\": \"{}\",\n", esc(c_sym)));
            if let OpBody::ExternExec { command } = &op.body {
                out.push_str(&format!("          \"command\": \"{}\",\n", esc(command)));
            }
            out.push_str(&format!(
                "          \"budget\": {{\"mem_bytes\": {}, \"steps\": {}}},\n",
                op.budget.mem_bytes, op.budget.steps
            ));
            out.push_str(&format!("          \"rules\": {},\n", op.rules.len()));
            out.push_str(&format!("          \"traces\": {}\n", op.traces.len()));
            out.push_str(if oi + 1 < u.ops.len() {
                "        },\n"
            } else {
                "        }\n"
            });
        }
        out.push_str("      ]\n");
        out.push_str(if ui + 1 < prog.units.len() {
            "    },\n"
        } else {
            "    }\n"
        });
    }
    out.push_str("  ]\n}\n");
    let digest = sha256_hex(out.as_bytes());
    (out, digest)
}

pub fn esc(s: &str) -> String {
    let mut r = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => r.push_str("\\\""),
            '\\' => r.push_str("\\\\"),
            '\n' => r.push_str("\\n"),
            _ => r.push(ch),
        }
    }
    r
}
