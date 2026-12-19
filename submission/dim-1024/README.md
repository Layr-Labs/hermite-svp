# Hermite-SVP Pareto `dim-1024` — Deterministic Primal BKZ-45 (`T = 1608`)

Formally verified deterministic RV64IM implementation of Primal BKZ-45 (`δ = 99/100`, `β = 45`, `T = 1608` tours) on the `dim-1024` Hermite-SVP Pareto track in Lean 4.36.0.

## Certified Claim (`claim.json`)

- **Dimension (`n`)**: `1024` (full prefix certificate `1 ≤ k ≤ p ≤ 1024`)
- **Hermite Length Factor (`γ`)**: `4,546,992,842 / 1` (`≈ 4.547 × 10^9`)
- **Worst-Case Cycles (`W`)**: `24897098250215884989725118142700367464710300247570698994247771156662759460299` (`≈ 2.490 × 10^76`, `4.65×` below `2^256`)
- **Worst-Case Space (`S`)**: `2,386,928,747,912` bits (`< 2^60`)
- **Program Image**: `5,398` RV64IM words (`21,592` bytes), SHA-256 `a15130230dfdc08901390f3295bcdf2c8b85745281480806fb17239e9f3bc48b`

## Key Mathematical & Proof Components

1. **Exact Gauss–Seidel `O(k² / β²)` Tour Contraction (`Submission/BkzMath/Blichfeldt.lean`)**:
   - Retains the already-contracted left endpoint `(1 - 1 / N_GS) * c` inside the upward tour prefix induction (`bkzTourPrefixRel_inv_blich_gs`), proving `martingaleWeight_gs_step_le` with `bkzNGS k β = ⌈k² / (4 β (β - 1))⌉ + 1` (`bkzNGS 1024 45 = 134`, a `44.5×` contraction speedup over the Jacobi `O(k² / β)` timescale `bkzN 1024 45 = 5958`).
   - Reduces the `12`-timescale tour budget for `β = 45` from `71,496` tours to `T = 1,608` tours while preserving the full asymptotic Blichfeldt quality bound (`γ = 4,546,992,842 / 1`).
2. **Exact Poisson-Summation Jacobi `θ₃` Chernoff–Gaussian Enumeration Bound (`Submission/Bkz/BkzChernoff.lean`)**:
   - Proves via `Complex.tsum_exp_neg_quadratic` that every shifted 1D Gaussian lattice sum is bounded above by the centered Jacobi theta function `θ₃(a) = ∑_{n ∈ ℤ} exp(-a n²)` and applies Poisson duality `θ₃(a) = √(π / a) θ₃(π² / a)` (`c = 18`), certifying `chernoffSpec_45.nodeUB = 3.067 × 10^57`.
3. **Blichfeldt 1914 Upper-Triangular Short-Vector Bound (`Submission/BkzMath/Blichfeldt.lean`)**:
   - Extends `gammaBarRatBlich` and `min_gammaBar_blich_le_rat` through `d = 45` (`gammaBarRatBlich 45 = 676959 / 100000`) with exact rational Taylor certificates (`betaCertBlich_45`, `target_blich_dim1024_beta45_gs`).
4. **End-to-End RV64IM Coroutine Execution (`Submission/Bkz/BkzCoroutineExecution.lean`, `Submission/Bkz/BkzTargets.lean`)**:
   - Proves `HermiteSVP.RiscvChallenge.certificate` and `image_matches_artifact` using only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
