# Certified RV64IM Fixed-Point Dual-BKZ-24 Hermite-SVP Solver (`dim-256`)

This submission certifies Hermite-SVP across all `1 ≤ k ≤ p ≤ 256` with peak space
`S = 47,866,656` bits and worst-case cycles
`W = 1,758,234,829,157,144,032,880,256,883,440`.

- **Fixed-point parameters:** `P = 704` bits (`FP_P_WORDS = 11`), `FP_L_B = 3`,
  `FP_L_BTMP = 9`, `FP_L_MU = 12`, `FP_L_W = 19`, Cholesky `δ = 2046/2047`
  (`α ≤ 133423/100000`), relative fixed-point error `η = 1/10000`,
  amortized swap budget `d_swap = 999522/1000000`, `e_half = 1450`,
  LLL potential growth `2^461`, initial potential bound `2^168`.
- **Dual-BKZ-24:** word-aligned fixed-point Cholesky LLL, exact `<< 128`
  Fincke-Pohst block-24 primal and dual enumeration, unimodular primal/dual
  Euclidean insertions, and the tour schedule `dbkzTours k = floor((k^2 + 4094) / 147)`.
- **Hermite certificate:** `cohnElkiesWitness_dim24_tight` (`h_24 ≤ 2001801/1000000`),
  fixed-point error certificate `L = 22`,
  `ε = 5311/1000000`, certifying `γ = 221119/100 = 2211.19` for all
  `1 ≤ k ≤ p ≤ 256`.

The Lean certificate (`RiscvMain.lean` plus `Submission/`) is built from
`programs.json` by the challenge artifact generator and checked on Colab.
