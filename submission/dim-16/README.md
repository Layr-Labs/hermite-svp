# Deterministic Primal BKZ-8 (`T = 81`, δ = 3/4) on RV64IM through Dimension 16

The entry theorem in `RiscvMain.lean` binds a fixed 5,086-instruction (`20,344`-byte) RV64IM image to a deterministic `RiscvPrefixCertificate` solving every admitted full-rank integer lattice basis across all prefix dimensions and precision levels `1 <= k <= p <= 16`.

```json
{
  "n": 16,
  "W": 17143512339017670924396,
  "S": 470792768,
  "gammaNumerator": 391,
  "gammaDenominator": 125
}
```

## Architecture

- **Zero-edit base engine (`dim-128`)**: Preserves all 477 base Lean files and base RV64IM instructions from accepted submission `4513c2fa-d49e-4c8e-b706-572972575f64` (`EntryBound < 2^48`), patching only instruction `2989` to `JAL x0, pcAt 3524`.
- **Appended Primal BKZ-8 coroutine**: Implements cleared-denominator exact integer Schnorr-Euchner block SVP enumeration (`BlockEnumeration.lean`, `MinkowskiBall.lean`), bottom-up pairwise unimodular Euclidean insertion (`EuclideanInsert.lean`), and `Initializer64` re-entry (`pcAt 337`).
- **Verification hygiene**: Zero `sorry`, zero `axiom`, zero `native_decide`; `#print axioms HermiteSVP.RiscvChallenge.certificate` depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Vendored Dependency Provenance

Retains the Apache-2.0 `Submission/Vendor/Hex*` Lean 4 libraries (by Lean FRO, LLC / Kim Morrison) carried verbatim from `4513c2fa-d49e-4c8e-b706-572972575f64` and `4513c2fa-d49e-4c8e-b706-572972575f64`; full Apache-2.0 license in `Submission/Vendor/License.lean`.
