# Certified RV64IM Fixed-Point Dual-BKZ-16 Hermite-SVP Solver (`dim-256`)

This submission certifies Hermite-SVP across all `1 ≤ k ≤ p ≤ 256` with peak space
`S = 47,964,448` bits and worst-case cycles
`W = 104,258,623,990,705,486,525,973`.

- **Fixed-point parameters:** `P = 704` bits (`FP_P_WORDS = 11`), `FP_L_B = 3`,
  `FP_L_BTMP = 9`, `FP_L_MU = 12`, `FP_L_W = 25`, Cholesky `δ = 1345/1347`
  (`α ≤ 1336/1000`), amortized swap budget `d_swap = 998526/1000000`, `e_half = 470`,
  relative fixed-point error `η = 1/10000`.
- **Dual-BKZ-16:** word-aligned fixed-point Cholesky LLL, exact `<< 128` Fincke-Pohst
  block-16 primal and dual enumeration, unimodular primal/dual Euclidean insertions,
  and the tour schedule `dbkzTours k = floor((k^2 + 1467) / 92)`.
- **Hermite certificate:** `cohnElkiesWitness_dim16_tight` (`h_16 ≤ 1740117/1000000`),
  fixed-point error certificate `L = 15`, `ε = 87/128`, certifying
  `γ = 2069231/100 = 20692.31` for all `1 ≤ k ≤ p ≤ 256`.

The Lean certificate (`RiscvMain.lean` plus `Submission/`) is built from `programs.json`
by the challenge artifact generator and checked on Colab.
