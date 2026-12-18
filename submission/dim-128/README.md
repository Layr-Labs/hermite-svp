# Deterministic Primal BKZ-24 (`T = 1760`, native δ = 99/100, Blichfeldt-Tightened) on RV64IM through Dimension 128

The entry theorem in `RiscvMain.lean` binds a fixed 5,398-instruction (`21,592`-byte) RV64IM image to a deterministic `RiscvPrefixCertificate` solving every admitted full-rank integer lattice basis across all prefix dimensions and precision levels `1 <= k <= p <= 128`.

```json
{
  "n": 128,
  "W": 126493607631616907893906244544737788239211,
  "S": 81258260608,
  "gammaNumerator": 1307,
  "gammaDenominator": 25
}
```

## Architecture

- **Zero-edit base engine (`dim-512-99`)**: Preserves all 494 base Lean files and base RV64IM instructions from accepted submission `53f68829-8e9a-4766-bd2e-f82c950b96fe` (`EntryBound < 2^144`), patching only instruction `2989` to `JAL x0, pcAt 3562`.
- **Appended Primal BKZ-24 coroutine**: Implements cleared-denominator exact integer Schnorr-Euchner block SVP enumeration (`BlockEnumeration.lean`, `MinkowskiBall.lean`, `Blichfeldt.lean`), bottom-up pairwise unimodular Euclidean insertion (`EuclideanInsert.lean`), and `Initializer64` re-entry (`pcAt 337`).
- **Blichfeldt (1914) density tightening (`Blichfeldt.lean`)**: Formalizes Blichfeldt's parabolic density integral bound `gammaBarBlich d = (2 / pi) * Gamma(d / 2 + 2)^(2 / d)` (strictly tighter than Minkowski's `(4 / pi) * Gamma(d / 2 + 1)^(2 / d)` for every `d >= 3`) directly in Lean 4.36.0 via `ZSpan.setFinite_inter`, `IsAddFundamentalDomain.lintegral_eq_tsum`, and layer-cake integration, tightening certified `gamma` with zero RV64IM binary changes.
- **Verification hygiene**: Zero `sorry`, zero `axiom`, zero `native_decide`; `#print axioms HermiteSVP.RiscvChallenge.certificate` depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Vendored Dependency Provenance

Retains the Apache-2.0 `Submission/Vendor/Hex*` Lean 4 libraries (by Lean FRO, LLC / Kim Morrison) carried verbatim from `53f68829-8e9a-4766-bd2e-f82c950b96fe` and `4513c2fa-d49e-4c8e-b706-572972575f64`; full Apache-2.0 license in `Submission/Vendor/License.lean`.
