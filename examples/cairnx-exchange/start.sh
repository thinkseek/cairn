#!/usr/bin/env bash
set -euo pipefail

# CairnX Verified Derivatives Clearinghouse — One-Command Launcher
# Builds & Z3-proves the 5-unit Cairn kernel, emits Go/TS/Python/Rust zero-FFI
# targets, strips TS->ESM for live browser execution, and starts the Go engine.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
KERNEL_OUT="${SCRIPT_DIR}/cairn-out"
ADDR="${CAIRNX_ADDR:-127.0.0.1:18080}"
WAL_PATH="${CAIRNX_WAL:-/tmp/cairnx-live.wal.jsonl}"

CAIRNC_BIN="${REPO_ROOT}/target/release/cairnc"
if [[ ! -x "${CAIRNC_BIN}" ]]; then
  echo "[cairnx] Building cairnc compiler (release)..."
  (cd "${REPO_ROOT}" && cargo build --release --offline --bin cairnc)
fi

echo "[cairnx] Compiling & Z3-proving 5-unit CairnX kernel..."
CAIRN_REQUIRE_SMT=1 "${CAIRNC_BIN}" build \
  "${SCRIPT_DIR}/kernel/types.ca" \
  "${SCRIPT_DIR}/kernel/fees.ca" \
  "${SCRIPT_DIR}/kernel/risk.ca" \
  "${SCRIPT_DIR}/kernel/matching.ca" \
  "${SCRIPT_DIR}/kernel/liquidation.ca" \
  --out "${KERNEL_OUT}" \
  --emit-all \
  --go-package cairnxkernel \
  --json

echo "[cairnx] Verifying cryptographic chain proof..."
"${CAIRNC_BIN}" proof verify "${KERNEL_OUT}/cairn.proof.json" \
  --out "${KERNEL_OUT}" \
  --source-root "${SCRIPT_DIR}/kernel" \
  --json

printf 'module cairnxkernel\n\ngo 1.22\n' > "${KERNEL_OUT}/go.mod"

echo "[cairnx] Emitting browser-native ESM kernel from cairn_verified.ts..."
node -e '
  const fs = require("fs");
  const mod = require("module");
  const tsSrc = fs.readFileSync(process.argv[1], "utf8");
  fs.writeFileSync(process.argv[2], mod.stripTypeScriptTypes(tsSrc));
' "${KERNEL_OUT}/cairn_verified.ts" "${KERNEL_OUT}/cairn_verified.js"

echo "[cairnx] Starting CairnX Go Clearing Engine at http://${ADDR} (WAL: ${WAL_PATH})"
echo "[cairnx] Open http://${ADDR}/ in your browser."
cd "${SCRIPT_DIR}/services/engine-go"
exec env CGO_ENABLED=0 go run . \
  --addr "${ADDR}" \
  --wal "${WAL_PATH}" \
  --web-dir "${SCRIPT_DIR}/web" \
  --kernel-dir "${KERNEL_OUT}"
