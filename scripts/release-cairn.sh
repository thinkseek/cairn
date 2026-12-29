#!/usr/bin/env bash
# Deterministic dual-arch static musl release builder for cairnc.
# Usage: release-cairn.sh --repo <path> --out-dir <dir> --version <ver>
set -euo pipefail
umask 022

die() { printf 'release-cairn: error: %s\n' "$*" >&2; exit 1; }
usage() { printf 'usage: %s --repo <path> --out-dir <dir> --version <ver>\n' "${0##*/}" >&2; exit "${1:-2}"; }

repo="" out_dir="" version=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --repo) [ "$#" -ge 2 ] || usage 2; repo=$2; shift 2 ;;
    --out-dir) [ "$#" -ge 2 ] || usage 2; out_dir=$2; shift 2 ;;
    --version) [ "$#" -ge 2 ] || usage 2; version=$2; shift 2 ;;
    -h|--help) usage 0 ;;
    *) die "unknown argument: $1" ;;
  esac
done
if [ -z "$repo" ] || [ -z "$out_dir" ] || [ -z "$version" ]; then usage 2; fi
[[ "$version" =~ ^[A-Za-z0-9][A-Za-z0-9._-]*$ ]] || die "invalid --version: $version"
[ -f "$repo/Cargo.toml" ] || die "missing Cargo.toml under --repo: $repo"
repo=$(cd -- "$repo" && pwd -P)
mkdir -p -- "$out_dir"; out_dir=$(cd -- "$out_dir" && pwd -P)
[ "$out_dir" != "$repo" ] || die "--out-dir must not equal --repo"

target_dir="${CARGO_TARGET_DIR:-${TMPDIR:-/tmp}/cairn-release-target}"
mkdir -p -- "$target_dir"; target_dir=$(cd -- "$target_dir" && pwd -P)
toolchain_root="${SPAWN_TOOLCHAIN_ROOT:-/data00/spawn-toolchain}"
targets=(x86_64-unknown-linux-musl aarch64-unknown-linux-musl)

# Locate Rust 1.95.0 toolchain and Zig 0.14.1.
base_sysroot=""
for cand in \
  "$toolchain_root/rustup/toolchains/1.95.0-x86_64-unknown-linux-gnu" \
  "$toolchain_root/toolchains/1.95.0-x86_64-unknown-linux-gnu"; do
  if [ -x "$cand/bin/rustc" ] && [ -x "$cand/bin/cargo" ]; then base_sysroot=$cand; break; fi
done
if [ -n "$base_sysroot" ]; then
  rustc_bin="$base_sysroot/bin/rustc" cargo_bin="$base_sysroot/bin/cargo"
else
  rustc_bin=$(command -v rustc || true) cargo_bin=$(command -v cargo || true)
  if [ ! -x "$rustc_bin" ] || [ ! -x "$cargo_bin" ]; then die "rustc/cargo not found"; fi
  base_sysroot=$("$rustc_bin" --print sysroot)
fi
zig_bin="$toolchain_root/bin/zig"
[ -x "$zig_bin" ] || zig_bin=$(command -v zig || true)
[ -x "$zig_bin" ] || die "zig not found under $toolchain_root/bin or PATH"
tar --version 2>/dev/null | grep -q 'GNU tar' || die "GNU tar is required for deterministic archives"

stage_root=$(mktemp -d "$target_dir/stage.XXXXXX")
cleanup() { python3 -I -c 'import shutil, sys; shutil.rmtree(sys.argv[1], ignore_errors=True)' "$stage_root"; }
trap cleanup EXIT

# Use base sysroot directly if both musl stdlibs exist; else maintain a cached overlay under target_dir.
sysroot="$base_sysroot"
if [ ! -d "$base_sysroot/lib/rustlib/x86_64-unknown-linux-musl/lib" ] || \
   [ ! -d "$base_sysroot/lib/rustlib/aarch64-unknown-linux-musl/lib" ]; then
  sysroot="$target_dir/sysroot"
  python3 -I - "$base_sysroot" "$sysroot" "${targets[@]}" <<'PY'
import hashlib, re, shutil, subprocess, sys, tempfile
from pathlib import Path
base, overlay, targets = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3:]
rustlib = overlay / "lib/rustlib"
rustlib.mkdir(parents=True, exist_ok=True)
host_link = rustlib / "x86_64-unknown-linux-gnu"
if not host_link.exists():
    host_link.symlink_to(base / "lib/rustlib/x86_64-unknown-linux-gnu")
manifest_path = base / "lib/rustlib/multirust-channel-manifest.toml"
manifest = manifest_path.read_text(encoding="utf-8") if manifest_path.is_file() else ""
for t in targets:
    dest = rustlib / t
    if (dest / "lib").is_dir():
        continue
    if (base / "lib/rustlib" / t / "lib").is_dir():
        dest.symlink_to(base / "lib/rustlib" / t); continue
    m = re.search(rf"\[pkg\.rust-std\.target\.{re.escape(t)}\](.*?)(?=\n\[|\Z)", manifest, re.S)
    if not m:
        raise SystemExit(f"missing rust-std manifest entry for {t} in {manifest_path}")
    url = re.search(r'^xz_url\s*=\s*"([^"]+)"', m.group(1), re.M).group(1)
    expected = re.search(r'^xz_hash\s*=\s*"([^"]+)"', m.group(1), re.M).group(1)
    with tempfile.TemporaryDirectory(dir=str(overlay)) as tmp:
        arc = Path(tmp) / f"rust-std-{t}.tar.xz"
        subprocess.run(["curl", "-fsSL", "-o", str(arc), url], check=True)
        actual = hashlib.sha256(arc.read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"sha256 mismatch for {t}: {actual} != {expected}")
        subprocess.run(["tar", "-xJf", str(arc), "-C", tmp], check=True)
        src = next(Path(tmp).glob(f"*/rust-std-{t}/lib/rustlib/{t}"))
        if dest.exists(): shutil.rmtree(dest)
        shutil.move(str(src), str(dest))
PY
fi

mkdir -p -- "$target_dir/bin" "$target_dir/zig-cache"
make_zig_linker() {
  local arch=$1 path="$target_dir/bin/zigcc-${1}-musl"
  printf '#!/usr/bin/env bash\nexport ZIG_GLOBAL_CACHE_DIR=%q\nexport ZIG_LOCAL_CACHE_DIR=%q\nexec %q cc -target %s-linux-musl "$@"\n' \
    "$target_dir/zig-cache" "$target_dir/zig-cache" "$zig_bin" "$arch" >"$path"
  chmod 0755 "$path"; printf '%s\n' "$path"
}

verify_static_elf() {
  python3 -I - "$1" "$2" <<'PY'
import struct, sys
path, triple = sys.argv[1], sys.argv[2]
exp_mach = {"x86_64-unknown-linux-musl": 62, "aarch64-unknown-linux-musl": 183}[triple]
data = open(path, "rb").read()
if len(data) < 64 or data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
    raise SystemExit(f"{path}: not a 64-bit LSB ELF")
e_type, e_mach, _, _, e_phoff, _, _, _, e_phentsize, e_phnum = struct.unpack_from("<HHIQQQIHHH", data, 16)
if e_mach != exp_mach or e_type not in (2, 3) or e_phentsize < 4 or e_phoff + e_phnum * e_phentsize > len(data):
    raise SystemExit(f"{path}: invalid ELF header (machine={e_mach} type={e_type}) for {triple}")
pt_interp = sum(1 for i in range(e_phnum) if struct.unpack_from("<I", data, e_phoff + i * e_phentsize)[0] == 3)
if pt_interp != 0:
    raise SystemExit(f"{path}: expected PT_INTERP=0, found {pt_interp}")
print(f"verified: {triple} bytes={len(data)} e_machine={e_mach} PT_INTERP={pt_interp}")
PY
}

tarballs=()
for triple in "${targets[@]}"; do
  arch="${triple%%-*}"
  linker=$(make_zig_linker "$arch")
  linker_var="CARGO_TARGET_${triple^^}_LINKER"; linker_var="${linker_var//-/_}"
  rustflags=$(printf '%s\x1f' \
    "--sysroot=$sysroot" "-C" "target-feature=+crt-static" "-C" "link-self-contained=no" \
    "-C" "strip=symbols" "-C" "debuginfo=0" "-C" "link-arg=-Wl,--build-id=none" \
    "--remap-path-prefix=$repo=/cairn" "--remap-path-prefix=$sysroot=/rustc" \
    "--remap-path-prefix=$target_dir=/target")
  env CARGO_TARGET_DIR="$target_dir" CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 \
    RUSTC="$rustc_bin" CARGO_ENCODED_RUSTFLAGS="${rustflags%$'\x1f'}" "$linker_var=$linker" \
    "$cargo_bin" build --release --locked --offline --manifest-path "$repo/Cargo.toml" --bin cairnc --target "$triple"
  bin_path="$target_dir/$triple/release/cairnc"
  verify_static_elf "$bin_path" "$triple"

  pkg="cairn-${version}-${triple}" pkg_dir="$stage_root/$pkg" tb="${pkg}.tar.gz"
  mkdir -p -- "$pkg_dir"; chmod 0755 "$pkg_dir"
  cp -- "$bin_path" "$pkg_dir/cairnc"; chmod 0755 "$pkg_dir/cairnc"
  if [ -f "$repo/LICENSE" ]; then cp -- "$repo/LICENSE" "$pkg_dir/LICENSE"; chmod 0644 "$pkg_dir/LICENSE"; fi
  tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - -C "$stage_root" "$pkg" \
    | gzip -n -9 >"$out_dir/${tb}.tmp.$$"
  mv -f -- "$out_dir/${tb}.tmp.$$" "$out_dir/$tb"
  tarballs+=("$tb")
done

mapfile -t sorted_tarballs < <(printf '%s\n' "${tarballs[@]}" | LC_ALL=C sort)
(cd -- "$out_dir" && sha256sum -- "${sorted_tarballs[@]}" >"SHA256SUMS.tmp.$$" \
  && mv -f -- "SHA256SUMS.tmp.$$" SHA256SUMS && sha256sum -c --strict SHA256SUMS)
printf 'release-cairn: done (%s)\n' "$out_dir"
