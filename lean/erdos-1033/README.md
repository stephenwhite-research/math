# Erdős Problem 1033 formal proof

This directory contains the complete source proof of the main theorem in
*The Butterfly Constant for Triangle Degree Sums*.

## Quick integrity check

```bash
bash verify.sh
```

This is equivalent to `bash verify.sh --check-manifest`.

## Full source verification

```bash
bash verify.sh --from-scratch
```

This rebuilds all 541 transitive dependency modules into a temporary
directory, compiles the entry file `Erdos1033Proof.lean` (542 Lean files
total), checks the exact axiom footprint, and independently replays all
transitive declarations with `leanchecker --fresh`.

The build is intentionally source-only and does not depend on bundled compiled
objects or a network connection. When `lean` is an Elan shim, the verifier
checks that the pinned toolchain is already installed and refuses to download
it.

## Requirements and resources

Required for the quick check:

- Bash
- `shasum` or `sha256sum`

Additionally required for `--from-scratch`:

- Perl
- `nice`
- Lean and `leanchecker` from `leanprover/lean4:v4.36.0`
- `mktemp`
- Python 3.9+ only when `JOBS` is greater than 1
- at least 4 GiB of free temporary disk space

The default build runs one low-priority worker (`nice -n 10`) wrapped by
`check-low-cpu.pl`, which duty-cycles each command's process group (30 ms run /
70 ms `SIGSTOP`, ~30% of one core), sets `VERIFY_CPU=1` (logging per-command
wall/CPU lines to stderr when `JOBS=1` and aborting if reaped worker CPU reaches
50% of available cores for at least 1 s), and caps each Lean process at 16 GiB. A
7-worker unthrottled rebuild compiles all 541 dependency modules in about 48
minutes (plus parallel per-module `leanchecker` replay—about 26 minutes on 16
workers—or single-threaded `leanchecker --fresh` replay when
`MONOLITHIC_CHECKER=1`); the default duty-cycled single-worker build can take
overnight on a busy host. The wrapper uses POSIX process groups and is intended
for macOS or Linux.

Environment controls:

- `JOBS=N`: compile independent modules concurrently using a critical-path
  priority scheduler and replay all 542 project modules in parallel with
  `leanchecker` against the pinned Lean 4.36.0 toolchain; requires Python 3.9+
  when `N>1` and increases peak memory and CPU use.
- `MONOLITHIC_CHECKER=1`: force single-process `leanchecker --fresh -v Erdos1033Proof`
  in Step 3/3 (replaying all transitive declarations including Lean's standard
  libraries from an empty environment), even when `JOBS>1` (default when
  `JOBS=1`).
- `NO_THROTTLE=1`: bypass `check-low-cpu.pl` (disables `nice -n 10`,
  `SIGSTOP` duty-cycling, and `VERIFY_CPU=1`; disables timeouts when `JOBS=1`,
  for `Erdos1033Proof.lean`, and for monolithic `leanchecker --fresh`, whereas
  `JOBS>1` still enforces `LOW_CPU_TIMEOUT` per dependency module and
  `KERNEL_TIMEOUT` per parallel `leanchecker` module). Recommended on dedicated
  workstations or 1-core VMs.
- `LEAN_MEM_MB=N`: change the per-process memory cap in MiB (default: `16384`,
  i.e., 16 GiB).
- `LEAN_MAX_HEARTBEATS=N`: change the per-command Lean heartbeat limit
  (default: `800000`).
- `LOW_CPU_TIMEOUT=N`: change the per-module compile timeout in seconds
  (default: `1800` in `verify.sh`, `900` if `check-low-cpu.pl` is called
  standalone; applies to each dependency module, and to `Erdos1033Proof.lean`
  when throttled).
- `KERNEL_TIMEOUT=N`: change the kernel-replay timeout in seconds (default:
  `14400`, or four hours; applies to monolithic `leanchecker --fresh` when
  throttled and per module during parallel `leanchecker` replay).
- `TMPDIR=/path`: place the temporary build directory (requiring at least
  4 GiB free) outside `/tmp`.
- `LEAN_BIN=/path/to/lean`: explicitly select a standalone Lean 4.36.0 binary
  (required if Elan is installed without the pinned toolchain or `lean` on
  `PATH` is an Elan proxy without `elan` on `PATH`).
- `KEEP_TMP=1`: retain temporary build and checker directories for inspection.

For example, on a dedicated workstation:

```bash
NO_THROTTLE=1 JOBS=4 bash verify.sh --from-scratch
```

The generated certificate modules retain compressed `originalTrace` strings.
They preserve the exact certificate-generation provenance represented in the
source package and are intentionally included in the manifests.

This source-only repository is the single authoritative artifact for the formal
proof; see [`../../ARTIFACTS.md`](../../ARTIFACTS.md).

## Layout

- `Erdos1033Proof.lean`: headline theorem exports.
- `lean/`: complete transitive source tree.
- `build-order.txt`: exact topological compile order.
- `lean-toolchain`: pinned Lean release.
- `verify.sh`: public integrity and source-verification entry point.
- `verify-source.sh`: full underlying verifier.
- `check-low-cpu.pl`: POSIX low-priority and timeout wrapper.
- `MANIFEST.sha256`: source-tree integrity manifest.
- `FORMAL-STATEMENT-INDEX.md`: paper-to-formal-statement crosswalk.
