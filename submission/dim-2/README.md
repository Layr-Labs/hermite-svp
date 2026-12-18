# Deterministic Primal BKZ-4 (`T = 1`, δ = 3/4, Blichfeldt-Tightened) on RV64IM through Dimension 4, restricted to the dim-2 cutoff

The entry theorem in `RiscvMain.lean` binds a fixed 5,086-instruction (`20,344`-byte) RV64IM image to a deterministic `RiscvPrefixCertificate` solving every admitted full-rank integer lattice basis across all prefix dimensions and precision levels `1 <= k <= p <= 4`.

```json
{
  "n": 2,
  "W": 56392931679990097728,
  "S": 469968448,
  "gammaNumerator": 1249,
  "gammaDenominator": 1000
}
```

## Architecture

- **Zero-edit base engine (`dim-128`)**: Preserves all 477 base Lean files and base RV64IM instructions from accepted submission `4513c2fa-d49e-4c8e-b706-572972575f64` (`EntryBound < 2^48`), patching only instruction `2989` to `JAL x0, pcAt 3524`.
- **Appended Primal BKZ-4 coroutine**: Implements cleared-denominator exact integer Schnorr-Euchner block SVP enumeration (`BlockEnumeration.lean`, `MinkowskiBall.lean`, `Blichfeldt.lean`), bottom-up pairwise unimodular Euclidean insertion (`EuclideanInsert.lean`), and `Initializer64` re-entry (`pcAt 337`).
- **Blichfeldt (1914) density tightening (`Blichfeldt.lean`)**: Formalizes Blichfeldt's parabolic density integral bound `gammaBarBlich d = (2 / pi) * Gamma(d / 2 + 2)^(2 / d)` (strictly tighter than Minkowski's `(4 / pi) * Gamma(d / 2 + 1)^(2 / d)` for every `d >= 3`) directly in Lean 4.36.0 via `ZSpan.setFinite_inter`, `IsAddFundamentalDomain.lintegral_eq_tsum`, and layer-cake integration, tightening certified `gamma` with zero RV64IM binary changes.
- **Verification hygiene**: Zero `sorry`, zero `axiom`, zero `native_decide`; `#print axioms HermiteSVP.RiscvChallenge.certificate` depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Vendored Dependency Provenance

Retains the Apache-2.0 `Submission/Vendor/Hex*` Lean 4 libraries (by Lean FRO, LLC / Kim Morrison) carried verbatim from `4513c2fa-d49e-4c8e-b706-572972575f64` and `4513c2fa-d49e-4c8e-b706-572972575f64`; full Apache-2.0 license in `Submission/Vendor/License.lean`.
