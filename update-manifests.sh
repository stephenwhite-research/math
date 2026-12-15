#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
PROOF="$ROOT/lean/erdos-1033"

for tool in find mktemp; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "ERROR: '$tool' is required to update manifests." >&2
    exit 1
  fi
done

if command -v shasum >/dev/null 2>&1; then
  sha256_hash() { shasum -a 256 "$@"; }
  sha256_check() { shasum -a 256 -c --strict --quiet "$@"; }
elif command -v sha256sum >/dev/null 2>&1; then
  sha256_hash() { sha256sum "$@"; }
  sha256_check() { sha256sum -c --strict --quiet "$@"; }
else
  echo "ERROR: 'shasum' or 'sha256sum' is required to update manifests." >&2
  exit 1
fi

PROOF_TMP=""
REPO_TMP=""
PROOF_OLD=""
REPO_OLD=""
HAVE_PROOF_OLD=0
HAVE_REPO_OLD=0
COMMIT_IN_PROGRESS=0
restore_old_manifests() {
  local ok=1
  if [[ "$HAVE_PROOF_OLD" == "1" ]]; then
    if [[ -f "$PROOF_OLD" ]]; then
      mv -f "$PROOF_OLD" "$PROOF/MANIFEST.sha256" || ok=0
    fi
  else
    rm -f "$PROOF/MANIFEST.sha256" || ok=0
  fi
  if [[ "$HAVE_REPO_OLD" == "1" ]]; then
    if [[ -f "$REPO_OLD" ]]; then
      mv -f "$REPO_OLD" "$ROOT/REPOSITORY-MANIFEST.sha256" || ok=0
    fi
  else
    rm -f "$ROOT/REPOSITORY-MANIFEST.sha256" || ok=0
  fi
  return $((1 - ok))
}
cleanup() {
  local preserve_backups=0
  if [[ "$COMMIT_IN_PROGRESS" == "1" ]]; then
    if ! restore_old_manifests; then
      echo "WARNING: Rollback incomplete; backups left at $PROOF_OLD / $REPO_OLD" >&2
      preserve_backups=1
    fi
  fi
  rm -f "$PROOF_TMP" "$REPO_TMP"
  if [[ "$preserve_backups" == "0" ]]; then
    rm -f "$PROOF_OLD" "$REPO_OLD"
  fi
}
trap cleanup EXIT
trap 'exit 130' INT TERM

PROOF_TMP="$(mktemp "$PROOF/.MANIFEST.sha256.tmp.XXXXXX")"
REPO_TMP="$(mktemp "$ROOT/.REPOSITORY-MANIFEST.sha256.tmp.XXXXXX")"
PROOF_OLD="$(mktemp "$PROOF/.MANIFEST.sha256.bak.XXXXXX")"
REPO_OLD="$(mktemp "$ROOT/.REPOSITORY-MANIFEST.sha256.bak.XXXXXX")"

list_public_files() {
  local base="$1"
  (
    cd "$base"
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
  ) | sed 's#^\./##' | LC_ALL=C sort
}

list_public_files "$PROOF" |
  grep -Fxv 'MANIFEST.sha256' |
  while IFS= read -r path; do
    (cd "$PROOF" && sha256_hash "$path")
  done > "$PROOF_TMP"

PROOF_DIGEST="$(sha256_hash "$PROOF_TMP" | awk '{print $1}')"

{
  list_public_files "$ROOT" |
    grep -Fxv 'REPOSITORY-MANIFEST.sha256'
  printf '%s\n' 'lean/erdos-1033/MANIFEST.sha256'
} |
  LC_ALL=C sort -u |
  while IFS= read -r path; do
    if [[ "$path" == "lean/erdos-1033/MANIFEST.sha256" ]]; then
      printf '%s  ./%s\n' "$PROOF_DIGEST" "$path"
    else
      (cd "$ROOT" && sha256_hash "./$path")
    fi
  done > "$REPO_TMP"

(cd "$PROOF" && sha256_check "$PROOF_TMP")
grep -Fxv "$PROOF_DIGEST  ./lean/erdos-1033/MANIFEST.sha256" "$REPO_TMP" |
  (cd "$ROOT" && sha256_check -)
grep -Fxq "$PROOF_DIGEST  ./lean/erdos-1033/MANIFEST.sha256" "$REPO_TMP"

chmod 0644 "$PROOF_TMP" "$REPO_TMP"

if [[ -f "$PROOF/MANIFEST.sha256" ]]; then
  cp "$PROOF/MANIFEST.sha256" "$PROOF_OLD"
  chmod 0644 "$PROOF_OLD"
  HAVE_PROOF_OLD=1
fi
if [[ -f "$ROOT/REPOSITORY-MANIFEST.sha256" ]]; then
  cp "$ROOT/REPOSITORY-MANIFEST.sha256" "$REPO_OLD"
  chmod 0644 "$REPO_OLD"
  HAVE_REPO_OLD=1
fi

COMMIT_IN_PROGRESS=1
mv -f "$PROOF_TMP" "$PROOF/MANIFEST.sha256"
mv -f "$REPO_TMP" "$ROOT/REPOSITORY-MANIFEST.sha256"
(cd "$ROOT" && sha256_check REPOSITORY-MANIFEST.sha256)
COMMIT_IN_PROGRESS=0

cleanup
trap - EXIT INT TERM
echo "Updated lean/erdos-1033/MANIFEST.sha256 and REPOSITORY-MANIFEST.sha256."
