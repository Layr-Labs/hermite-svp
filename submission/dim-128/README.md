# Certified RV64IM Fixed-Point `Dual-BKZ-27` Hermite-SVP Solver (`dim-128`)

Certifies a deterministic (100%) worst-case RV64IM Hermite-SVP solver for
`dim-128`, covering every dimension `1 <= k <= p <= 128` and every eligible
input `RiscvDimensionInput p basis`.

| Metric | Value |
| --- | ---: |
| Dimension (`n`) | `128` |
| Worst-case cycles (`W`) | `10,188,193,858,634,824,558,616,139,716,803,264` (`~2^112.97`) |
| Peak space (`S`, bits) | `35,003,296` (`~35.00 Mb`, `4.17 MiB`) |
| Certified Hermite factor (`gamma`) | `36679252 / 1000000` (`36.679252`) |
| Program | `2,837` RV64IM instructions (`11,348` bytes) |

## Algorithm

Track-128 retarget of the certified Fixed-Point Dual-BKZ-27 solver
(`P = 2432 = 38 * 64` bit Cholesky LLL, `FP_L_B = 9`, `FP_L_BTMP = 30`,
`FP_L_MU = 39`, `FP_L_W = 63`):
- exact fixed-point Fincke-Pohst block-27 enumeration (`fp_enum_block`) for
  primal blocks `[a, a + 27)` and reversed dual blocks `(0, 27)`,
- unimodular primal and dual Euclidean block insertions,
- certified Cohn-Elkies block-27 Hermite bound `hEff <= 2090439/1000000`,
  fixed-point relative-error bound `eta = 1/10000`, Dual-BKZ tour count
  `dbkzTours k = floor((k^2 + 3138) / 334)`, certifying
  `gamma = 36.679252` across all `1 <= k <= p <= 128`.

The dim-128 specialization tightens the layout at `k <= 128` (`inL <= 1`,
`outL <= 2`), the O(1) monotone cycle bound at `k = 128`, and the Hermite
exponent `(k-1)/26 <= 127/26`, with the input bit bound `B = 54`, precision
`L = 24`, and relative error slack `epsilon = 412/1000000`.

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, zero
`axiom`, and standard axioms `[propext, Classical.choice, Quot.sound]`.
