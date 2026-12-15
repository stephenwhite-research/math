#!/usr/bin/env bash
set -euo pipefail

# Internal source verifier for the public, source-only repository.
# Uses only files inside this directory (zero external paths, zero network access).
#
# Usage:
#   bash verify-source.sh                  # Verify the source-only manifest.
#   bash verify-source.sh --check-manifest # Same explicit mode.
#   bash verify-source.sh --from-scratch   # Rebuild and kernel-check all sources.

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

if (( $# > 1 )); then
  echo "Usage: bash verify-source.sh [--from-scratch | --check-manifest]" >&2
  exit 2
fi
MODE="${1:---check-manifest}"
case "$MODE" in
  --from-scratch|--check-manifest) ;;
  *)
    echo "ERROR: Unknown option '$MODE'." >&2
    echo "Usage: bash verify-source.sh [--from-scratch | --check-manifest]" >&2
    exit 2
    ;;
esac

if command -v shasum >/dev/null 2>&1; then
  sha256_check() { shasum -a 256 -c --strict --quiet "$1"; }
elif command -v sha256sum >/dev/null 2>&1; then
  sha256_check() { sha256sum -c --strict --quiet "$1"; }
else
  echo "ERROR: 'shasum' or 'sha256sum' is required for manifest verification." >&2
  exit 1
fi

list_proof_files() {
  (
    cd "$ROOT"
    find . \
      \( -name '.git' -o -name 'build' -o -name '.lake' -o -name '.cache' -o -name '__pycache__' \) -prune -o \
      -type f \
      ! -name '.DS_Store' \
      ! -name '.MANIFEST.sha256.*' ! -name '.REPOSITORY-MANIFEST.sha256.*' \
      ! -name '*.aux' ! -name '*.bbl' ! -name '*.blg' ! -name '*.fdb_latexmk' \
      ! -name '*.fls' ! -name '*.log' ! -name '*.out' ! -name '*.synctex.gz' \
      ! -name '*.toc' ! -name '*.olean' ! -name '*.olean.private' ! -name '*.olean.server' \
      ! -name '*.ilean' ! -name '*.ir' ! -name '*.c' ! -name '*.o' \
      ! -name '*.zip' ! -name '*.tar' ! -name '*.tar.gz' \
      -print
  ) | sed 's#^\./##' | grep -Fxv 'MANIFEST.sha256' | LC_ALL=C sort
}

check_manifest_complete() {
  sha256_check "$ROOT/MANIFEST.sha256"
  local listed actual
  listed="$(awk '{print substr($0, 67)}' "$ROOT/MANIFEST.sha256" | LC_ALL=C sort)"
  if [[ "$(printf '%s\n' "$listed" | uniq -d | wc -l | tr -d ' ')" != "0" ]]; then
    echo "ERROR: Duplicate entries found in MANIFEST.sha256." >&2
    exit 1
  fi
  actual="$(list_proof_files)"
  if [[ "$listed" != "$actual" ]]; then
    echo "ERROR: MANIFEST.sha256 inventory does not match files on disk." >&2
    exit 1
  fi
}

if [[ "$MODE" == "--check-manifest" ]]; then
  echo "Checking SHA-256 manifest (MANIFEST.sha256)..."
  check_manifest_complete
  echo "MANIFEST CHECK PASSED ($(wc -l < "$ROOT/MANIFEST.sha256" | tr -d ' ') files verified, inventory complete)."
  exit 0
fi

export ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0"
export VERIFY_CPU=1
LEAN_MEM_MB="${LEAN_MEM_MB:-16384}"
LEAN_MAX_HEARTBEATS="${LEAN_MAX_HEARTBEATS:-800000}"
KERNEL_TIMEOUT="${KERNEL_TIMEOUT:-14400}"
JOBS="${JOBS:-1}"

if ! [[ "$JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "ERROR: JOBS must be a positive integer, got '$JOBS'." >&2
  exit 1
fi
for setting in LEAN_MEM_MB LEAN_MAX_HEARTBEATS KERNEL_TIMEOUT; do
  value="${!setting}"
  if ! [[ "$value" =~ ^[1-9][0-9]*$ ]]; then
    echo "ERROR: $setting must be a positive integer, got '$value'." >&2
    exit 1
  fi
done
if [[ -n "${LOW_CPU_TIMEOUT:-}" ]] && ! [[ "$LOW_CPU_TIMEOUT" =~ ^[1-9][0-9]*$ ]]; then
  echo "ERROR: LOW_CPU_TIMEOUT must be a positive integer, got '$LOW_CPU_TIMEOUT'." >&2
  exit 1
fi
if [[ "${NO_THROTTLE:-0}" != "0" && "${NO_THROTTLE:-0}" != "1" ]]; then
  echo "ERROR: NO_THROTTLE must be 0 or 1." >&2
  exit 1
fi
if [[ "${KEEP_TMP:-0}" != "0" && "${KEEP_TMP:-0}" != "1" ]]; then
  echo "ERROR: KEEP_TMP must be 0 or 1." >&2
  exit 1
fi
if [[ "${MONOLITHIC_CHECKER:-0}" != "0" && "${MONOLITHIC_CHECKER:-0}" != "1" ]]; then
  echo "ERROR: MONOLITHIC_CHECKER must be 0 or 1." >&2
  exit 1
fi

for tool in nice perl mktemp; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "ERROR: '$tool' is required for --from-scratch verification." >&2
    exit 1
  fi
done
if [[ "$JOBS" != "1" ]]; then
  if ! command -v python3 >/dev/null 2>&1; then
    echo "ERROR: python3 (>= 3.9) is required when JOBS is greater than 1." >&2
    exit 1
  fi
  if ! python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3, 9) else 1)'; then
    echo "ERROR: Python 3.9+ is required when JOBS is greater than 1." >&2
    exit 1
  fi
fi
check_not_elan_proxy() {
  local bin="$1"
  if [[ -x "$(dirname "$bin")/elan" ]] || [[ "$(basename "$(readlink "$bin" 2>/dev/null || echo "$bin")")" == elan* ]]; then
    echo "ERROR: '$bin' appears to be an elan proxy; refusing to risk network installation. Use a standalone Lean 4.36.0 binary or install $ELAN_TOOLCHAIN in elan." >&2
    exit 1
  fi
}
if [[ -n "${LEAN_BIN:-}" ]]; then
  check_not_elan_proxy "$LEAN_BIN"
elif command -v elan >/dev/null 2>&1; then
  if elan toolchain list | sed 's/ ([^)]*)$//' | grep -Fxq "$ELAN_TOOLCHAIN"; then
    LEAN_BIN="$(elan which lean)"
  else
    echo "ERROR: $ELAN_TOOLCHAIN is not installed in elan; refusing network installation. Install it first or set LEAN_BIN to a standalone Lean 4.36.0 binary." >&2
    exit 1
  fi
elif command -v lean >/dev/null 2>&1; then
  LEAN_BIN="$(command -v lean)"
  check_not_elan_proxy "$LEAN_BIN"
else
  echo "ERROR: 'lean' is required for --from-scratch verification (or set LEAN_BIN)." >&2
  exit 1
fi
if [[ ! -x "$LEAN_BIN" ]]; then
  echo "ERROR: Resolved lean ($LEAN_BIN) is not executable." >&2
  exit 1
fi
LEAN_VERSION="$("$LEAN_BIN" --version | head -n 1)"
if [[ ! "$LEAN_VERSION" =~ version\ 4\.36\.0(,|[[:space:]]|$) ]]; then
  echo "ERROR: Expected Lean 4.36.0, got: $LEAN_VERSION" >&2
  exit 1
fi
export LEAN_SYSROOT="$("$LEAN_BIN" --print-prefix)"
LEANCHECKER_BIN="$LEAN_SYSROOT/bin/leanchecker"
if [[ ! -x "$LEANCHECKER_BIN" ]]; then
  echo "ERROR: Expected leanchecker in $LEAN_SYSROOT/bin/leanchecker." >&2
  exit 1
fi

echo "Checking SHA-256 manifest before rebuilding..."
check_manifest_complete
BUILD_MODS_RAW="$(grep -ve '^[[:space:]]*$' "$ROOT/build-order.txt")"
BUILD_MODS_SORTED="$(printf '%s\n' "$BUILD_MODS_RAW" | LC_ALL=C sort)"
if [[ "$(printf '%s\n' "$BUILD_MODS_SORTED" | uniq -d | wc -l | tr -d ' ')" != "0" ]]; then
  echo "ERROR: Duplicate module entries found in build-order.txt." >&2
  exit 1
fi
DISK_MODS_SORTED="$(
  (cd "$ROOT/lean" && find . -type f -name '*.lean' -print) |
    sed 's#^\./##; s#\.lean$##; s#/#.#g' |
    LC_ALL=C sort
)"
if [[ "$BUILD_MODS_SORTED" != "$DISK_MODS_SORTED" ]]; then
  echo "ERROR: build-order.txt does not match the exact set of .lean files under lean/." >&2
  exit 1
fi
TOTAL_MODULES="$(printf '%s\n' "$BUILD_MODS_SORTED" | wc -l | tr -d ' ')"
if [[ "$TOTAL_MODULES" != "541" ]]; then
  echo "ERROR: Expected 541 unique modules in build-order.txt, found $TOTAL_MODULES." >&2
  exit 1
fi
echo "Source manifest and 541-module build order verified."

run_tracked() {
  "$@" <&0 &
  ACTIVE_PID=$!
  local rc=0
  wait "$ACTIVE_PID" || rc=$?
  ACTIVE_PID=""
  return "$rc"
}

run_cmd() {
  if [[ "${NO_THROTTLE:-0}" == "1" ]]; then
    run_tracked "$@"
  else
    run_tracked perl "$ROOT/check-low-cpu.pl" "$@"
  fi
}

REBUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/erdos1033-rebuild-XXXXXX")"
OLEAN_DIR="$REBUILD_DIR"
TMP_OUT=""
ACTIVE_PID=""
cleanup() {
  if [[ -n "$ACTIVE_PID" ]] && kill -0 "$ACTIVE_PID" 2>/dev/null; then
    kill -TERM "$ACTIVE_PID" 2>/dev/null || true
    wait "$ACTIVE_PID" 2>/dev/null || true
  fi
  if [[ "${KEEP_TMP:-0}" == "1" ]]; then
    [[ -n "$REBUILD_DIR" ]] && echo "Retained rebuild directory: $REBUILD_DIR"
    [[ -n "$TMP_OUT" ]] && echo "Retained checker directory: $TMP_OUT"
    return
  fi
  if [[ -n "$TMP_OUT" ]]; then rm -rf "$TMP_OUT"; fi
  if [[ -n "$REBUILD_DIR" ]]; then rm -rf "$REBUILD_DIR"; fi
}
on_signal() {
  if [[ -n "$ACTIVE_PID" ]] && kill -0 "$ACTIVE_PID" 2>/dev/null; then
    kill -TERM "$ACTIVE_PID" 2>/dev/null || true
    wait "$ACTIVE_PID" 2>/dev/null || true
  fi
  exit 130
}
trap cleanup EXIT
trap 'on_signal' INT TERM

MODULE_TIMEOUT="${LOW_CPU_TIMEOUT:-1800}"
if [[ "${NO_THROTTLE:-0}" == "1" && "$JOBS" == "1" ]]; then
  TIMEOUT_LABEL="timeouts disabled under NO_THROTTLE=1"
else
  TIMEOUT_LABEL="per-module timeout=${MODULE_TIMEOUT}s"
fi
echo "Rebuilding all $TOTAL_MODULES modules from lean/ into $OLEAN_DIR (NO_THROTTLE=${NO_THROTTLE:-0}, JOBS=${JOBS}, LEAN_MEM_MB=${LEAN_MEM_MB}, ${TIMEOUT_LABEL})..."
if [[ "$JOBS" == "1" ]]; then
  count=0
  total="$TOTAL_MODULES"
  while IFS= read -r mod || [[ -n "$mod" ]]; do
    [[ -z "$mod" ]] && continue
    count=$((count + 1))
    rel="${mod//.//}"
    out="$OLEAN_DIR/${rel}.olean"
    mkdir -p "$(dirname "$out")"
    LOW_CPU_TIMEOUT="$MODULE_TIMEOUT" LEAN_PATH="$OLEAN_DIR" run_cmd \
      "$LEAN_BIN" -j1 -DwarningAsError=true -DmaxHeartbeats="$LEAN_MAX_HEARTBEATS" -M "$LEAN_MEM_MB" -o "$out" "$ROOT/lean/${rel}.lean"
    if (( count % 50 == 0 || count == total )); then
      echo "  [$count/$total] compiled $mod"
    fi
  done < "$ROOT/build-order.txt"
  echo "Full rebuild complete ($total modules)."
else
  ROOT="$ROOT" LEAN_BIN="$LEAN_BIN" OLEAN_DIR="$OLEAN_DIR" MODULE_TIMEOUT="$MODULE_TIMEOUT" LEAN_MEM_MB="$LEAN_MEM_MB" LEAN_MAX_HEARTBEATS="$LEAN_MAX_HEARTBEATS" JOBS="$JOBS" NO_THROTTLE="${NO_THROTTLE:-0}" \
  run_tracked python3 - <<'PY'
import concurrent.futures, heapq, os, pathlib, re, signal, subprocess, sys, threading, time

root = pathlib.Path(os.environ["ROOT"])
lean_dir = root / "lean"
olean_dir = pathlib.Path(os.environ["OLEAN_DIR"])
jobs = max(1, int(os.environ["JOBS"]))
mem_mb = os.environ["LEAN_MEM_MB"]
max_hb = os.environ["LEAN_MAX_HEARTBEATS"]
timeout_s = int(os.environ["MODULE_TIMEOUT"])
no_throttle = os.environ.get("NO_THROTTLE", "0") == "1"

mods = [m.strip() for m in (root / "build-order.txt").read_text().splitlines() if m.strip()]
mod_set = set(mods)
import_re = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.']+)")

deps = {}
rdeps = {m: [] for m in mods}
indeg = {}
sizes = {}
for m in mods:
    src = lean_dir / (m.replace(".", "/") + ".lean")
    sizes[m] = src.stat().st_size
    d = set()
    for line in src.read_text().splitlines():
        match = import_re.match(line)
        if match and match.group(1) in mod_set:
            d.add(match.group(1))
    deps[m] = d
    indeg[m] = len(d)
    for dep in d:
        rdeps[dep].append(m)

# Critical-path byte weight so long chains (e.g. band2) start immediately.
cp_weight = {}
for m in reversed(mods):
    cp_weight[m] = sizes[m] + max((cp_weight[nxt] for nxt in rdeps[m]), default=0)

active_procs = set()
procs_lock = threading.Lock()
abort_ev = threading.Event()

def kill_all_workers():
    abort_ev.set()
    with procs_lock:
        procs = list(active_procs)
    for p in procs:
        for sig in (signal.SIGCONT, signal.SIGTERM):
            try:
                os.killpg(p.pid, sig)
            except ProcessLookupError:
                pass
    time.sleep(1.5)
    for p in procs:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

def _sig_handler(signum, _frame):
    kill_all_workers()
    raise KeyboardInterrupt(f"Received signal {signum}")

signal.signal(signal.SIGINT, _sig_handler)
signal.signal(signal.SIGTERM, _sig_handler)

def compile_mod(mod: str) -> tuple[str, float]:
    t0 = time.monotonic()
    rel = mod.replace(".", "/")
    src = lean_dir / f"{rel}.lean"
    out = olean_dir / f"{rel}.olean"
    out.parent.mkdir(parents=True, exist_ok=True)
    lean_bin = os.environ["LEAN_BIN"]
    cmd = [lean_bin, "-j1", "-DwarningAsError=true", f"-DmaxHeartbeats={max_hb}", "-M", mem_mb, "-o", str(out), str(src)]
    if not no_throttle:
        cmd = ["perl", str(root / "check-low-cpu.pl")] + cmd
    env = os.environ.copy()
    env["LEAN_PATH"] = str(olean_dir)
    env["LEAN_NUM_THREADS"] = "1"
    env["LOW_CPU_TIMEOUT"] = str(timeout_s)
    with procs_lock:
        if abort_ev.is_set():
            raise RuntimeError("Aborted")
        proc = subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
        active_procs.add(proc)
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s + 30)
    except subprocess.TimeoutExpired:
        for sig in (signal.SIGCONT, signal.SIGTERM):
            try:
                os.killpg(proc.pid, sig)
            except ProcessLookupError:
                pass
        try:
            proc.communicate(timeout=3)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait()
        raise RuntimeError(f"Timed out compiling {mod} after {timeout_s + 30}s")
    finally:
        with procs_lock:
            active_procs.discard(proc)
    if proc.returncode != 0:
        raise RuntimeError(f"Failed compiling {mod} (exit {proc.returncode}):\n{stdout}\n{stderr}")
    return mod, time.monotonic() - t0

ready = [(-cp_weight[m], -sizes[m], m) for m in mods if indeg[m] == 0]
heapq.heapify(ready)
total = len(mods)
done = 0
in_flight = {}
t_start = time.monotonic()

pool = concurrent.futures.ThreadPoolExecutor(max_workers=jobs)
try:
    while ready or in_flight:
        while ready and len(in_flight) < jobs:
            _, _, m = heapq.heappop(ready)
            in_flight[pool.submit(compile_mod, m)] = m
        completed, _ = concurrent.futures.wait(in_flight, return_when=concurrent.futures.FIRST_COMPLETED)
        for fut in completed:
            m = in_flight.pop(fut)
            mod_name, dt = fut.result()
            done += 1
            if done % 50 == 0 or done == total:
                elapsed = time.monotonic() - t_start
                print(f"  [{done}/{total}] compiled {mod_name} ({dt:.1f}s; elapsed {elapsed:.0f}s)", flush=True)
            for nxt in rdeps[m]:
                indeg[nxt] -= 1
                if indeg[nxt] == 0:
                    heapq.heappush(ready, (-cp_weight[nxt], -sizes[nxt], nxt))
except BaseException:
    kill_all_workers()
    for f in in_flight:
        f.cancel()
    pool.shutdown(wait=True, cancel_futures=True)
    raise
else:
    pool.shutdown(wait=True)

if done != total:
    sys.exit(f"ERROR: rebuilt {done}/{total} modules")
print(f"Full rebuild complete ({total} modules in {time.monotonic() - t_start:.0f}s).", flush=True)
PY
fi

TMP_OUT="$(mktemp -d "${TMPDIR:-/tmp}/erdos1033-verify-XXXXXX")"

echo "1/3 Compiling Erdos1033Proof.lean with Lean 4.36.0 (-DwarningAsError=true)..."
AXIOM_LOG="$TMP_OUT/axioms.txt"
LOW_CPU_TIMEOUT="$MODULE_TIMEOUT" LEAN_PATH="$OLEAN_DIR" run_cmd \
  "$LEAN_BIN" -j1 -DwarningAsError=true -DmaxHeartbeats="$LEAN_MAX_HEARTBEATS" -M "$LEAN_MEM_MB" \
  -o "$TMP_OUT/Erdos1033Proof.olean" \
  "$ROOT/Erdos1033Proof.lean" > "$AXIOM_LOG"
cat "$AXIOM_LOG"

echo "2/3 Checking axioms (must be strictly propext, Classical.choice, Quot.sound)..."
EXPECTED_AXIOMS="$(cat <<'EOF'
'erdos_1033_full_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_1033_scaled_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_1033_constant_y0_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_1033_septic_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_1033_strictly_below_erdos_laskar' depends on axioms: [propext, Classical.choice, Quot.sound]
'erdos_1033_semantics_check' does not depend on any axioms
EOF
)"
ACTUAL_AXIOMS="$(grep -ve '^[[:space:]]*$' "$AXIOM_LOG" || true)"
if [[ "$ACTUAL_AXIOMS" != "$EXPECTED_AXIOMS" ]]; then
  echo "ERROR: Unexpected or extra axiom output from Erdos1033Proof.lean!" >&2
  echo "--- Expected ---" >&2
  printf '%s\n' "$EXPECTED_AXIOMS" >&2
  echo "--- Actual ---" >&2
  cat "$AXIOM_LOG" >&2
  exit 1
fi
while IFS= read -r line; do
  echo "    PASS: $line"
done <<< "$EXPECTED_AXIOMS"

if [[ "$JOBS" == "1" || "${MONOLITHIC_CHECKER:-0}" == "1" ]]; then
  echo "3/3 Replaying all transitive declarations (including Lean toolchain libraries) from an empty environment with leanchecker --fresh -v Erdos1033Proof..."
  LOW_CPU_TIMEOUT="$KERNEL_TIMEOUT" LEAN_PATH="$TMP_OUT:$OLEAN_DIR" run_cmd \
    "$LEANCHECKER_BIN" --fresh -v Erdos1033Proof
  CHECKER_SUMMARY="monolithic fresh transitive kernel replay"
else
  echo "3/3 Replaying all $((TOTAL_MODULES + 1)) project modules in parallel with leanchecker against the pinned Lean 4.36.0 toolchain (JOBS=${JOBS}; set MONOLITHIC_CHECKER=1 for empty-environment --fresh replay including stdlib)..."
  ROOT="$ROOT" LEANCHECKER_BIN="$LEANCHECKER_BIN" CHECK_PATH="$TMP_OUT:$OLEAN_DIR" KERNEL_TIMEOUT="$KERNEL_TIMEOUT" JOBS="$JOBS" NO_THROTTLE="${NO_THROTTLE:-0}" \
  run_tracked python3 - <<'PY'
import concurrent.futures, os, pathlib, signal, subprocess, sys, threading, time

root = pathlib.Path(os.environ["ROOT"])
lean_dir = root / "lean"
lc_bin = os.environ["LEANCHECKER_BIN"]
check_path = os.environ["CHECK_PATH"]
jobs = max(1, int(os.environ["JOBS"]))
timeout_s = int(os.environ["KERNEL_TIMEOUT"])
no_throttle = os.environ.get("NO_THROTTLE", "0") == "1"

mods = [m.strip() for m in (root / "build-order.txt").read_text().splitlines() if m.strip()]
sizes = {}
for m in mods:
    sizes[m] = (lean_dir / (m.replace(".", "/") + ".lean")).stat().st_size
mods.append("Erdos1033Proof")
sizes["Erdos1033Proof"] = (root / "Erdos1033Proof.lean").stat().st_size

# Replay heaviest modules first to minimize parallel tail latency.
mods.sort(key=lambda m: -sizes[m])

active_procs = set()
procs_lock = threading.Lock()
abort_ev = threading.Event()

def kill_all_workers():
    abort_ev.set()
    with procs_lock:
        procs = list(active_procs)
    for p in procs:
        for sig in (signal.SIGCONT, signal.SIGTERM):
            try:
                os.killpg(p.pid, sig)
            except ProcessLookupError:
                pass
    time.sleep(1.5)
    for p in procs:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

def _sig_handler(signum, _frame):
    kill_all_workers()
    raise KeyboardInterrupt(f"Received signal {signum}")

signal.signal(signal.SIGINT, _sig_handler)
signal.signal(signal.SIGTERM, _sig_handler)

def check_mod(mod: str) -> tuple[str, float]:
    t0 = time.monotonic()
    cmd = [lc_bin, "-v", mod]
    if not no_throttle:
        cmd = ["perl", str(root / "check-low-cpu.pl")] + cmd
    env = os.environ.copy()
    env["LEAN_PATH"] = check_path
    env["LEAN_NUM_THREADS"] = "1"
    env["LOW_CPU_TIMEOUT"] = str(timeout_s)
    with procs_lock:
        if abort_ev.is_set():
            raise RuntimeError("Aborted")
        proc = subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
        active_procs.add(proc)
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s + 30)
    except subprocess.TimeoutExpired:
        for sig in (signal.SIGCONT, signal.SIGTERM):
            try:
                os.killpg(proc.pid, sig)
            except ProcessLookupError:
                pass
        try:
            proc.communicate(timeout=3)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait()
        raise RuntimeError(f"Timed out checking {mod} after {timeout_s + 30}s")
    finally:
        with procs_lock:
            active_procs.discard(proc)
    if proc.returncode != 0:
        raise RuntimeError(f"Failed leanchecker on {mod} (exit {proc.returncode}):\n{stdout}\n{stderr}")
    return mod, time.monotonic() - t0

total = len(mods)
done = 0
t_start = time.monotonic()
pool = concurrent.futures.ThreadPoolExecutor(max_workers=jobs)
in_flight = {}
try:
    it = iter(mods)
    while True:
        while len(in_flight) < jobs:
            try:
                m = next(it)
            except StopIteration:
                break
            in_flight[pool.submit(check_mod, m)] = m
        if not in_flight:
            break
        completed, _ = concurrent.futures.wait(in_flight, return_when=concurrent.futures.FIRST_COMPLETED)
        for fut in completed:
            in_flight.pop(fut)
            mod_name, dt = fut.result()
            done += 1
            if done % 50 == 0 or done == total:
                elapsed = time.monotonic() - t_start
                print(f"  [{done}/{total}] checked {mod_name} ({dt:.1f}s; elapsed {elapsed:.0f}s)", flush=True)
except BaseException:
    kill_all_workers()
    for f in in_flight:
        f.cancel()
    pool.shutdown(wait=True, cancel_futures=True)
    raise
else:
    pool.shutdown(wait=True)

if done != total:
    sys.exit(f"ERROR: checked {done}/{total} modules")
print(f"Parallel kernel replay complete ({total} modules in {time.monotonic() - t_start:.0f}s).", flush=True)
PY
  CHECKER_SUMMARY="parallel per-module kernel replay across all $((TOTAL_MODULES + 1)) project modules"
fi

echo "ALL CHECKS PASSED (from-scratch source rebuild + axiom check + ${CHECKER_SUMMARY}): Erdős Problem 1033 is verified in Lean 4.36.0."
