#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.."
proof_dir=$(mktemp -d)
trap 'rm -rf -- "$proof_dir"' EXIT

lake build +PrefixCertificate:olean
lake env bash -c '
  set -eu
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  proof_root=docs/bounded-precision
  lean -DautoImplicit=false --root="$proof_root" \
    -o "$1/SvpBoundedPrecision.olean" "$proof_root/SvpBoundedPrecision.lean"
  lean -DautoImplicit=false --root="$proof_root" "$proof_root/SvpTriangularRounding.lean"
' bash "$proof_dir"
