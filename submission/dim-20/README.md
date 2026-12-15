# Deterministic Primal BKZ-20 (`T = 1`, native `δ = 99/100`) on RV64IM through Dimension 20

The entry theorem in `RiscvMain.lean` binds a fixed 5,140-instruction (`20,560`-byte) RV64IM image to a deterministic `RiscvPrefixCertificate` solving every admitted full-rank integer lattice basis across all prefix dimensions and precision levels `1 <= k <= p <= 20`.

```json
{
  "n": 20,
  "W": 79228162514264337593543950336,
  "S": 5863300000,
  "gammaNumerator": 1201,
  "gammaDenominator": 500
}
```

## Architecture

- **Zero-edit base engine (`ref-dim-256-99`)**: Preserves all 494 base Lean files and RV64IM instructions `0..3561` from accepted `dim-256` native `LLL(δ = 99/100)` submission `4ec6908c-da1e-45f3-ad1d-875e8c5e2bdf` (`.basis` capacity 4 limbs, `EntryBound < 2^80`, `.constant[2..3] = (50, 99)` preserved), patching only instruction `2989` to `JAL x0, pcAt 3562`.
- **Appended Primal BKZ-20 coroutine (`pcAt 3562..5139`)**: Implements cleared-denominator exact integer Schnorr-Euchner block SVP enumeration (`BlockEnumeration.lean`, `MinkowskiBall.lean`), bottom-up pairwise unimodular Euclidean insertion (`EuclideanInsert.lean`), `Initializer64` re-entry (`pcAt 337`), and an embedded 15-instruction 64-bit `Digit32InputWord` helper from `4513c2fa-d49e-4c8e-b706-572972575f64` (`code[3493:3508]`).
- **Verification hygiene**: Zero `sorry`, zero `axiom`, zero `native_decide`; `#print axioms HermiteSVP.RiscvChallenge.certificate` depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Vendored Dependency Provenance

Retains the Apache-2.0 `Submission/Vendor/Hex*` Lean 4 libraries (by Lean FRO, LLC / Kim Morrison) carried verbatim from `4ec6908c-da1e-45f3-ad1d-875e8c5e2bdf` and `4513c2fa-d49e-4c8e-b706-572972575f64`; full Apache-2.0 license in `Submission/Vendor/License.lean`.
