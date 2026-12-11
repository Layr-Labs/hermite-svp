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
  for module in SvpTriangularRounding SvpRationalBasis SvpQR; do
    lean -DautoImplicit=false --root="$proof_root" \
      -o "$1/$module.olean" "$proof_root/$module.lean"
  done
' bash "$proof_dir"
