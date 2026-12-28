# Certified RV64IM Fixed-Point `Dual-BKZ-16` Hermite-SVP Solver (`dim-128`)

Certifies a deterministic (100%) worst-case RV64IM Hermite-SVP solver for
`dim-128`, covering every dimension `1 <= k <= p <= 128` and every eligible
input `RiscvDimensionInput p basis`.

| Metric | Value |
| --- | ---: |
| Dimension (`n`) | `128` |
| Worst-case cycles (`W`) | `673,180,845,239,457,374,727` (`~2^69.19`) |
| Peak space (`S`, bits) | `11,448,608` (`~11.45 Mb`) |
| Certified Hermite factor (`gamma`) | `132009057 / 1000000` (`132.009057`) |
| Program | `2,837` RV64IM instructions (`11,348` bytes) |

## Algorithm

Track-128 retarget of the certified Fixed-Point Dual-BKZ-16 solver
(`P = 704 = 11 * 64` bit Cholesky LLL, `FP_L_B = 3`, `FP_L_BTMP = 9`,
`FP_L_MU = 12`, `FP_L_W = 19`, `delta = 1033/1039`, `alpha = 1344/1000`):
- exact fixed-point Fincke-Pohst block-16 enumeration (`fp_enum_block`) for
  primal blocks `[a, a + 16)` and reversed dual blocks `(0, 16)`,
- unimodular primal and dual Euclidean block insertions,
- certified Cohn-Elkies block-16 Hermite bound `h_16 <= 1740117/1000000`,
  fixed-point relative-error bound `eta = 1/10000`, Dual-BKZ tour count
  `dbkzTours k = floor((k^2 + 1160) / 183)`, certifying
  `gamma = 132009057/1000000` across all `1 <= k <= p <= 128`.

The dim-128 specialization tightens the layout at `k <= 128` (`inL <= 1`,
`outL <= 2`), the O(1) monotone cycle bound at `k = 128`, and the Hermite
exponent `(k-1)/15 <= 127/15`, with input bit bound `B = 54`, precision
`L = 15`, and relative error slack `epsilon = 27/128`.

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, zero
`axiom`, and standard axioms `[propext, Classical.choice, Quot.sound]`.
