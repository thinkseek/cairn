//! Regression suite for exact bit-identical `i64_mul_div_floor` /
//! `i64_mul_div_ceil` helper and call emission across Rust, Go, TypeScript,
//! and Python emitters, verified against a Rust `i128` oracle.

#[cfg(test)]
mod mul_div_tests {
    use cairn::ast::{Expr, OpBody, Stmt};
    use cairn::check::{ResolvedProgram, check_program};
    use cairn::go_emit::emit_go_module;
    use cairn::parser::parse_unit;
    use cairn::py_emit::emit_py_module;
    use cairn::rust_emit::emit_rust_module;
    use cairn::ts_emit::emit_ts_module;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Stdio};
    use std::sync::atomic::{AtomicU64, Ordering};

    static SEQ: AtomicU64 = AtomicU64::new(0);

    const SRC: &str = r#"unit md v1

op d_floor(a: i64, b: i64, c: i64) -> i64
  budget auto
{
  return a;
}

op d_ceil(a: i64, b: i64, c: i64) -> i64
  budget auto
{
  return a;
}

op test_floor(a: i64, b: i64, c: i64) -> i64
  budget auto
{
  return d_floor(a, b, c);
}

op test_ceil(a: i64, b: i64, c: i64) -> i64
  budget auto
{
  return d_ceil(a, b, c);
}
"#;

    const RUST_DRIVER: &str = r#"
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut s = String::new();
    std::io::Read::read_to_string(&mut std::io::stdin(), &mut s)?;
    for line in s.lines() {
        let v: Vec<i64> = line
            .split(',')
            .map(|x| x.parse::<i64>())
            .collect::<Result<_, _>>()?;
        println!(
            "{}:{}",
            md_test_floor(v[0], v[1], v[2]),
            md_test_ceil(v[0], v[1], v[2])
        );
    }
    Ok(())
}
"#;

    const GO_DRIVER: &str = r#"package main

import (
	"bufio"
	"fmt"
	"os"
	"strings"

	m "cairn.md/mdpkg"
)

func main() {
	sc := bufio.NewScanner(os.Stdin)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var a, b, c int64
		_, _ = fmt.Sscanf(line, "%d,%d,%d", &a, &b, &c)
		fmt.Printf("%d:%d\n", m.MdTestFloor(a, b, c), m.MdTestCeil(a, b, c))
	}
}
"#;

    const TS_DRIVER: &str = r#"import { readFileSync } from "node:fs";
import { md_test_floor, md_test_ceil } from "./cairn_verified.ts";
const data = readFileSync(0, "utf8");
for (const line of data.split("\n")) {
  if (line.trim() === "") continue;
  const parts = line.split(",");
  const a = globalThis.BigInt(parts[0]);
  const b = globalThis.BigInt(parts[1]);
  const c = globalThis.BigInt(parts[2]);
  console.log(`${md_test_floor(a, b, c)}:${md_test_ceil(a, b, c)}`);
}
"#;

    const PY_DRIVER: &str = r#"import sys
from cairn_verified import md_test_floor, md_test_ceil
for line in sys.stdin:
    line = line.strip()
    if not line:
        continue
    a, b, c = (int(x) for x in line.split(","))
    print(f"{md_test_floor(a, b, c)}:{md_test_ceil(a, b, c)}")
"#;

    fn temp_dir(label: &str) -> PathBuf {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("cairn_muldiv_{label}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn tool(name: &str) -> PathBuf {
        if let Some(path) = std::env::var_os("PATH") {
            for dir in std::env::split_paths(&path) {
                let cand = dir.join(name);
                if cand.is_file() {
                    return cand;
                }
            }
        }
        if let Some(home) = std::env::var_os("HOME") {
            for sub in [".local/bin", ".cargo/bin"] {
                let cand = PathBuf::from(&home).join(sub).join(name);
                if cand.is_file() {
                    return cand;
                }
            }
        }
        for dir in ["/usr/local/go/bin", "/usr/bin"] {
            let cand = Path::new(dir).join(name);
            if cand.is_file() {
                return cand;
            }
        }
        panic!("required tool `{name}` not found");
    }

    fn run(cmd: &mut Command, input_path: &Path, label: &str) -> String {
        let input = fs::File::open(input_path).unwrap();
        let out = cmd
            .stdin(Stdio::from(input))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .unwrap_or_else(|e| panic!("spawn {label}: {e}"));
        assert!(
            out.status.success(),
            "{label} failed:\nstdout:{}\nstderr:{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap()
    }

    fn assert_cmd_ok(cmd: &mut Command, label: &str) {
        let out = cmd
            .output()
            .unwrap_or_else(|e| panic!("spawn {label}: {e}"));
        assert!(
            out.status.success(),
            "{label} failed:\nstdout:{}\nstderr:{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    fn oracle(a: i64, b: i64, c: i64, ceil: bool) -> i64 {
        if c == 0 {
            return 0;
        }
        let mut num = i128::from(a) * i128::from(b);
        let mut den = i128::from(c);
        if den < 0 {
            num = -num;
            den = -den;
        }
        let q = if ceil {
            -((-num).div_euclid(den))
        } else {
            num.div_euclid(den)
        };
        i64::try_from(q.clamp(i128::from(i64::MIN), i128::from(i64::MAX))).unwrap_or_default()
    }

    fn vectors() -> Vec<(i64, i64, i64)> {
        let mut out = vec![
            (i64::MIN, i64::MIN, 1),
            (i64::MIN, i64::MIN, -1),
            (i64::MIN, -1, 1),
            (i64::MIN, -1, -1),
            (i64::MIN, i64::MAX, 1),
            (i64::MAX, i64::MAX, 1),
            (i64::MAX, i64::MAX, -1),
            (i64::MAX, i64::MIN, 2),
            (i64::MAX, i64::MAX, i64::MAX),
            (i64::MIN, i64::MIN, i64::MIN),
            (3_037_000_500, 1_000, 10_000),
            (3_037_000_500, -1_000, 10_000),
            (-3_037_000_500, 1_000, -10_000),
            (i64::MAX, 1, 2),
            (i64::MIN, 1, 2),
            (i64::MAX, 1, -2),
            (i64::MIN, 1, -2),
            (i64::MAX, 1, 3),
            (i64::MIN, 1, 3),
            (i64::MAX - 1, 1, 2),
            (i64::MIN + 1, 1, 2),
            (i64::MIN + 1, 1, -2),
        ];
        let as_ = [
            0,
            1,
            -1,
            2,
            -2,
            7,
            -7,
            3_037_000_500,
            -3_037_000_500,
            i64::MIN,
            i64::MAX,
        ];
        let bs = [0, 1, -1, 3, -3, 6, -6, i64::MIN, i64::MAX];
        let cs = [0, 1, -1, 2, -2, 3, -3, 7, -7, i64::MIN, i64::MAX];
        for a in as_ {
            for b in bs {
                for c in cs {
                    out.push((a, b, c));
                }
            }
        }
        out
    }

    fn intrinsic_prog() -> ResolvedProgram {
        let mut prog = check_program(vec![parse_unit(SRC).unwrap()]).unwrap();
        let mut renamed = 0;
        for op in &mut prog.units[0].ops {
            let OpBody::Native(stmts) = &mut op.body else {
                continue;
            };
            for stmt in stmts {
                if let Stmt::Return { expr, .. } = stmt
                    && let Expr::Call { callee, .. } = expr
                {
                    match callee.as_str() {
                        "d_floor" => {
                            *callee = "i64_mul_div_floor".to_string();
                            renamed += 1;
                        }
                        "d_ceil" => {
                            *callee = "i64_mul_div_ceil".to_string();
                            renamed += 1;
                        }
                        _ => {}
                    }
                }
            }
        }
        assert_eq!(renamed, 2);
        prog
    }

    #[test]
    fn mul_div_helpers_execute_bit_identical_in_all_four_emitters() {
        let prog = intrinsic_prog();
        let tmp = temp_dir("exec");
        let input_path = tmp.join("vectors.txt");
        let vecs = vectors();
        assert!(vecs.len() > 50);
        let mut input = String::new();
        let mut expected = String::new();
        for (a, b, c) in &vecs {
            input.push_str(&format!("{a},{b},{c}\n"));
            expected.push_str(&format!(
                "{}:{}\n",
                oracle(*a, *b, *c, false),
                oracle(*a, *b, *c, true)
            ));
        }
        fs::write(&input_path, &input).unwrap();

        let rs = emit_rust_module(&prog).unwrap();
        assert!(rs.contains("fn cairn_i64_mul_div_floor("));
        assert!(rs.contains("fn cairn_i64_mul_div_ceil("));
        let rs_src = tmp.join("main.rs");
        fs::write(&rs_src, format!("{rs}\n{RUST_DRIVER}")).unwrap();
        let rs_bin = tmp.join("main_rs");
        assert_cmd_ok(
            Command::new(tool("rustc"))
                .args(["--edition=2024", "-D", "warnings"])
                .arg(&rs_src)
                .arg("-o")
                .arg(&rs_bin),
            "rustc emitted module",
        );
        assert_eq!(
            run(&mut Command::new(&rs_bin), &input_path, "rust run"),
            expected,
            "Rust helper output mismatch"
        );

        let go = emit_go_module(&prog, "mdpkg").unwrap();
        assert!(go.contains("import \"math/bits\""));
        let gdir = tmp.join("go");
        fs::create_dir_all(gdir.join("mdpkg")).unwrap();
        fs::write(gdir.join("go.mod"), "module cairn.md\n\ngo 1.20\n").unwrap();
        fs::write(gdir.join("mdpkg").join("cairn_verified.go"), &go).unwrap();
        fs::write(gdir.join("main.go"), GO_DRIVER).unwrap();
        let go_fmt = Command::new(tool("go"))
            .current_dir(&gdir)
            .args(["fmt", "./..."])
            .output()
            .unwrap();
        assert!(
            go_fmt.status.success() && go_fmt.stdout.is_empty(),
            "Go module is not gofmt-clean:\n{}{}",
            String::from_utf8_lossy(&go_fmt.stdout),
            String::from_utf8_lossy(&go_fmt.stderr)
        );
        assert_cmd_ok(
            Command::new(tool("go"))
                .current_dir(&gdir)
                .env("CGO_ENABLED", "0")
                .args(["vet", "./..."]),
            "go vet",
        );
        let go_bin = tmp.join("main_go");
        assert_cmd_ok(
            Command::new(tool("go"))
                .current_dir(&gdir)
                .env("CGO_ENABLED", "0")
                .args(["build", "-o"])
                .arg(&go_bin)
                .arg("."),
            "go build",
        );
        assert_eq!(
            run(&mut Command::new(&go_bin), &input_path, "go run"),
            expected,
            "Go helper output mismatch"
        );

        let ts = emit_ts_module(&prog).unwrap();
        assert!(ts.contains("function cairnI64MulDivFloor("));
        assert!(ts.contains("function cairnI64MulDivCeil("));
        let tdir = tmp.join("ts");
        fs::create_dir_all(&tdir).unwrap();
        fs::write(tdir.join("cairn_verified.ts"), &ts).unwrap();
        fs::write(tdir.join("main.ts"), TS_DRIVER).unwrap();
        assert_eq!(
            run(
                Command::new(tool("node")).arg(tdir.join("main.ts")),
                &input_path,
                "node run"
            ),
            expected,
            "TypeScript helper output mismatch"
        );

        let py = emit_py_module(&prog).unwrap();
        assert!(py.contains("def _cairn_i64_mul_div_floor("));
        assert!(py.contains("def _cairn_i64_mul_div_ceil("));
        let pdir = tmp.join("py");
        fs::create_dir_all(&pdir).unwrap();
        fs::write(pdir.join("cairn_verified.py"), &py).unwrap();
        fs::write(pdir.join("main.py"), PY_DRIVER).unwrap();
        assert_eq!(
            run(
                Command::new(tool("python3"))
                    .current_dir(&pdir)
                    .arg("main.py"),
                &input_path,
                "python run"
            ),
            expected,
            "Python helper output mismatch"
        );
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn mul_div_helpers_only_emitted_when_unshadowed_intrinsic_is_called() {
        let plain = check_program(vec![parse_unit(SRC).unwrap()]).unwrap();
        for (label, out) in [
            ("rust", emit_rust_module(&plain).unwrap()),
            ("go", emit_go_module(&plain, "mdpkg").unwrap()),
            ("ts", emit_ts_module(&plain).unwrap()),
            ("py", emit_py_module(&plain).unwrap()),
        ] {
            for needle in [
                "cairn_i64_mul_div",
                "cairnI64MulDiv",
                "_cairn_i64_mul_div",
                "math/bits",
            ] {
                assert!(
                    !out.contains(needle),
                    "{label} unexpectedly emitted `{needle}` for plain program"
                );
            }
        }

        let shadow_src = r#"unit md v1

op i64_mul_div_floor(a: i64, b: i64, c: i64) -> i64
  budget auto
{
  return a;
}

op test(a: i64, b: i64, c: i64) -> i64
  budget auto
{
  return i64_mul_div_floor(a, b, c);
}
"#;
        let shadow = check_program(vec![parse_unit(shadow_src).unwrap()]).unwrap();
        for (label, out) in [
            ("rust", emit_rust_module(&shadow).unwrap()),
            ("go", emit_go_module(&shadow, "mdpkg").unwrap()),
            ("ts", emit_ts_module(&shadow).unwrap()),
            ("py", emit_py_module(&shadow).unwrap()),
        ] {
            for needle in [
                "cairn_i64_mul_div_floor",
                "cairn_i64_mul_div_ceil",
                "cairnI64MulDivFloor",
                "cairnI64MulDivCeil",
                "_cairn_i64_mul_div_floor",
                "_cairn_i64_mul_div_ceil",
                "math/bits",
            ] {
                assert!(
                    !out.contains(needle),
                    "{label} emitted intrinsic `{needle}` despite user shadow"
                );
            }
        }
    }
}
