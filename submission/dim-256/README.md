# Certified RV64IM Fixed-Point Dual-BKZ-21 Hermite-SVP Solver (`dim-256`)

This submission certifies Hermite-SVP across all `1 ≤ k ≤ p ≤ 256` with peak space
`S = 76,995,232` bits and worst-case cycles
`W = 3,546,157,197,047,517,489,148,694,591`.

- **Fixed-point parameters:** `P = 1280` bits (`FP_P_WORDS = 20`), `FP_L_B = 5`,
  `FP_L_BTMP = 17`, `FP_L_MU = 21`, `FP_L_W = 47`, Cholesky `δ = 2046/2047`
  (`α ≤ 1336/1000`), relative fixed-point error `η = 1/10000`.
- **Dual-BKZ-21:** word-aligned fixed-point Cholesky LLL, exact `<< 128`
  Fincke-Pohst block-21 primal and dual enumeration, unimodular primal/dual
  Euclidean insertions, and the tour schedule `dbkzTours k = floor((k^2 + 4094) / 112)`.
- **Hermite certificate:** `cohnElkiesWitness_dim21_ce` (`γ̄_21 ≤ 364288/100000`,
  `h_21 ≤ 190864/100000`), fixed-point error certificate `L = 22`,
  `ε = 5311/1000000`, certifying `γ = 382020/100 = 3820.20` for all
  `1 ≤ k ≤ p ≤ 256`.

The Lean certificate (`RiscvMain.lean` plus `Submission/`) is built from
`programs.json` by the challenge artifact generator and checked on Colab.
