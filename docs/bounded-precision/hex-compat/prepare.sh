#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "usage: $0 WARMED_HERMITE_SVP_CHECKOUT NEW_HEX_CHECKOUT" >&2
  exit 2
fi

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
svp=$(cd -- "$1" && pwd)
dest=$2
hex_revision=536b47408ad334646b9d3d0c0acf68be4f8c15d4

# Use a fresh directory. Do not adjust pins in the Hermite-SVP checkout.
mkdir -- "$dest"
dest=$(cd -- "$dest" && pwd)
git -C "$dest" init -q
git -C "$dest" fetch -q --depth=1 https://github.com/leanprover/hex-lll-theory.git "$hex_revision"
git -C "$dest" switch --detach FETCH_HEAD

mkdir -p -- "$dest/.lake/packages"
while IFS=$'\t' read -r name url rev; do
  pkg="$dest/.lake/packages/$name"
  git init -q "$pkg"
  git -C "$pkg" fetch -q --depth=1 "$url" "$rev"
  git -C "$pkg" switch --detach FETCH_HEAD
done < <(jq -r '.packages[] | select(.name | startswith("Hex")) | [.name, .url, .rev] | @tsv' "$dest/lake-manifest.json")

python3 - "$svp" "$dest" <<'PY'
import json
from pathlib import Path
import sys

svp, hex_root = map(Path, sys.argv[1:])
manifest_path = hex_root / "lake-manifest.json"
manifest = json.loads(manifest_path.read_text())
svp_manifest = json.loads((svp / "lake-manifest.json").read_text())
hex_deps = [p for p in manifest["packages"] if p["name"].startswith("Hex")]
svp_deps = [p for p in svp_manifest["packages"] if p["name"] not in {"VCVio", "«riscv-zkvm»", "riscv-zkvm"}]
manifest["packages"] = hex_deps + svp_deps
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
for p in svp_deps:
    name = p["name"].removeprefix("«").removesuffix("»")
    target = svp / ".lake/packages" / name
    if not target.is_dir():
        raise SystemExit(f"Missing {target}. Build the Hermite-SVP dependencies first.")
    (hex_root / ".lake/packages" / name).symlink_to(target, target_is_directory=True)
mathlib = next(p for p in svp_deps if p["name"] == "mathlib")
cfg = hex_root / "lakefile.toml"
cfg.write_text(cfg.read_text()
    .replace("https://github.com/leanprover-community/mathlib4.git", mathlib["url"])
    .replace("6b7abb3c7686292736be2955bd3eb9ebf63b456a", mathlib["inputRev"]))
(hex_root / "lean-toolchain").write_text((svp / "lean-toolchain").read_text())
PY

git -C "$dest/.lake/packages/HexMatrixTheory" apply "$here/hex-matrix-theory.patch"
git -C "$dest/.lake/packages/HexDeterminantTheory" apply "$here/hex-determinant-theory.patch"
git -C "$dest/.lake/packages/HexGramSchmidtTheory" apply "$here/hex-gram-schmidt-theory.patch"
