#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  echo "usage: $0 PATH_TO_HEX_LLL_THEORY_ON_MATCHING_TOOLCHAIN" >&2
  exit 2
fi

hex_root=$(cd -- "$1" && pwd)
svp_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
proof_dir=$(mktemp -d)
trap 'rm -rf -- "$proof_dir"' EXIT

cd -- "$svp_root"
lake build +PrefixCertificate:olean
svp_lean_path=$(lake env printenv LEAN_PATH)
cd -- "$hex_root"
lake build +HexLLLTheory.Reduction:olean \
  +HexGramSchmidtTheory.Basic:olean +HexMatrixTheory.Gram:olean
lake env bash -c '
  set -eu
  export LEAN_PATH="$2:$3${LEAN_PATH:+:$LEAN_PATH}"
  proof_root="$1/docs/bounded-precision"
  for module in SvpBoundedPrecision SvpTriangularRounding SvpRationalBasis SvpQR SvpHexRows SvpHexQR SvpHexLLL; do
    lean -DautoImplicit=false --root="$proof_root" \
      -o "$2/$module.olean" "$proof_root/$module.lean"
  done
' bash "$svp_root" "$proof_dir" "$svp_lean_path"
