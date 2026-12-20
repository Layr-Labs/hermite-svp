# Deterministic Primal BKZ-48 (`T = 22`, Cohn–Elkies + Gauss–Seidel + Poisson-`θ₃`) through Dimension 128

The entry theorem in `RiscvMain.lean` binds a fixed 5,398-instruction (`21,592`-byte) RV64IM image to a deterministic `RiscvPrefixCertificate` solving every admitted full-rank integer lattice basis across all prefix dimensions and precision levels `1 <= k <= p <= 128`.

```json
{
  "n": 128,
  "W": 47187918414675662234694198562009513203240545754396164911438781701395707862573,
  "S": 81305151560,
  "gammaNumerator": 13835,
  "gammaDenominator": 1000
}
```

## Architecture & Proof Highlights

- **Verified Cohn–Elkies (2003) Hermite Bounds (`CohnElkies.lean`, `CohnElkiesBounds.lean`)**: Formalizes Poisson summation and rational linear-programming certificates for all block dimensions `d = 2..49`.
- **Exact Finite-Tour Gauss–Seidel Vector Recurrence (`Blichfeldt.lean`, `CohnElkiesBounds.lean`)**: Replaces loose asymptotic/geometric decay with exact scaled-`Nat` tour-by-tour `gsIterList` iteration and a proved dimension-monotonicity theorem (`gsIterList_mono_k`), tightening `γ` to `13.835`.
- **Per-Position Weighted Poisson-`θ₃` Chernoff Tree Bounds (`BkzChernoff.lean`, `BkzEnumExecution.lean`)**: Applies `c = 20` Poisson-`θ₃` upper bounds with per-index Hadamard–LLL determinant limb caps (`detLimbAt 128 j ≤ 413`).
- **Geometric-Series `L1` Post-Insertion Bound (`BkzCoroutineExecution.lean`)**: Certifies native `< 2^144` entry bounds across all `1 <= k <= 128` via `postInsertBoundCheck99Geom`.
- **Verification hygiene**: Zero `sorry`, zero `axiom`, zero `native_decide`; `#print axioms HermiteSVP.RiscvChallenge.certificate` depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Vendored Dependency Provenance

Retains the Apache-2.0 `Submission/Vendor/Hex*` Lean 4 libraries (by Lean FRO, LLC / Kim Morrison) carried verbatim from `bd70d3f3-bd46-4069-9fa5-96f889ae094a`; full Apache-2.0 license in `Submission/Vendor/License.lean`.
