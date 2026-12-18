# Deterministic Primal BKZ-24 (`T = 573`, native δ = 99/100, Blichfeldt-Tightened) on RV64IM through Dimension 64

The entry theorem in `RiscvMain.lean` binds a fixed 5,140-instruction (`20,560`-byte) RV64IM image to a deterministic `RiscvPrefixCertificate` solving every admitted full-rank integer lattice basis across all prefix dimensions and precision levels `1 <= k <= p <= 64`.

```json
{
  "n": 64,
  "W": 1680170924407485386061515006063139002854,
  "S": 5885112640,
  "gammaNumerator": 909,
  "gammaDenominator": 125
}
```

## Architecture

- **Zero-edit base engine (`dim-256-99`)**: Preserves all 494 base Lean files and base RV64IM instructions from accepted submission `4ec6908c-da1e-45f3-ad1d-875e8c5e2bdf` (`EntryBound < 2^80`), patching only instruction `2989` to `JAL x0, pcAt 3562`.
- **Appended Primal BKZ-24 coroutine**: Implements cleared-denominator exact integer Schnorr-Euchner block SVP enumeration (`BlockEnumeration.lean`, `MinkowskiBall.lean`, `Blichfeldt.lean`), bottom-up pairwise unimodular Euclidean insertion (`EuclideanInsert.lean`), and `Initializer64` re-entry (`pcAt 337`).
- **Blichfeldt (1914) density tightening (`Blichfeldt.lean`)**: Formalizes Blichfeldt's parabolic density integral bound `gammaBarBlich d = (2 / pi) * Gamma(d / 2 + 2)^(2 / d)` (strictly tighter than Minkowski's `(4 / pi) * Gamma(d / 2 + 1)^(2 / d)` for every `d >= 3`) directly in Lean 4.36.0 via `ZSpan.setFinite_inter`, `IsAddFundamentalDomain.lintegral_eq_tsum`, and layer-cake integration, tightening certified `gamma` with zero RV64IM binary changes.
- **Verification hygiene**: Zero `sorry`, zero `axiom`, zero `native_decide`; `#print axioms HermiteSVP.RiscvChallenge.certificate` depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Vendored Dependency Provenance

Retains the Apache-2.0 `Submission/Vendor/Hex*` Lean 4 libraries (by Lean FRO, LLC / Kim Morrison) carried verbatim from `4ec6908c-da1e-45f3-ad1d-875e8c5e2bdf` and `4513c2fa-d49e-4c8e-b706-572972575f64`; full Apache-2.0 license in `Submission/Vendor/License.lean`.
