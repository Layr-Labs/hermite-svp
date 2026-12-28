# Certified RV64IM Fixed-Point Dual-BKZ-20 Hermite-SVP Solver (`dim-256`)

This submission certifies Hermite-SVP across all `1 ≤ k ≤ p ≤ 256` with peak space
`S = 39,307,424` bits and worst-case cycles
`W = 50,449,261,165,161,840,741,567,967`.

- **Fixed-point parameters:** `P = 704` bits (`FP_P_WORDS = 11`), `FP_L_B = 3`,
  `FP_L_BTMP = 9`, `FP_L_MU = 12`, `FP_L_W = 19`, Cholesky `δ = 2046/2047`
  (`α ≤ 133423/100000`), relative fixed-point error `η = 1/10000`, amortized swap budget.
- **Dual-BKZ-20:** word-aligned fixed-point Cholesky LLL, exact `<< 128` Fincke-Pohst
  block-20 primal and dual enumeration, unimodular primal/dual Euclidean insertions, and
  the tour schedule `dbkzTours k = floor((k^2 + 4094) / 102)`.
- **Memory reuse:** the input and output buffers are overlaid with the scratch Cholesky
  `MU` triangle; the entry trampoline derives the scratch base `sb = inBase + 48 +
  8·(k(k-1)/2·FP_L_MU)` at runtime, and the block-enumeration scratch base `eb` is
  computed from the stored `muStore` pointer.
- **Hermite certificate:** `cohnElkiesWitness_dim20_tight` (`h_20 ≤ 1876372/1000000`),
  fixed-point error certificate `L = 22`, `ε = 5311/1000000`, certifying
  `γ = 469001/100 = 4690.01` for all `1 ≤ k ≤ p ≤ 256`.

The Lean certificate (`RiscvMain.lean` plus `Submission/`) is built from
`programs.json` by the challenge artifact generator and checked on Colab.
