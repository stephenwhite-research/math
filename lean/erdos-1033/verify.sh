#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"

if (( $# > 1 )); then
  echo "Usage: bash verify.sh [--from-scratch | --check-manifest]" >&2
  exit 2
fi

case "${1:-}" in
  "")
    exec bash "$ROOT/verify-source.sh" --check-manifest
    ;;
  --from-scratch)
    exec bash "$ROOT/verify-source.sh" --from-scratch
    ;;
  --check-manifest)
    exec bash "$ROOT/verify-source.sh" --check-manifest
    ;;
  *)
    echo "Usage: bash verify.sh [--from-scratch | --check-manifest]" >&2
    exit 2
    ;;
esac
