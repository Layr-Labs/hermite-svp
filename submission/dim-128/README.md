# Certified RV64IM Fixed-Point `Dual-BKZ-24` Hermite-SVP Solver (`dim-128`)

Certifies a deterministic (100%) worst-case RV64IM Hermite-SVP solver for
`dim-128`, covering every dimension `1 <= k <= p <= 128` and every eligible
input `RiscvDimensionInput p basis`.

| Metric | Value |
| --- | ---: |
| Dimension (`n`) | `128` |
| Worst-case cycles (`W`) | `232,239,882,292,895,225,453,032,448,810` (`~2^97.55`) |
| Peak space (`S`, bits) | `11,707,168` (`~11.71 Mb`, `1.40 MiB`) |
| Certified Hermite factor (`gamma`) | `46234854 / 1000000` (`46.234854`) |
| Program | `2,837` RV64IM instructions (`11,348` bytes) |

## Algorithm

Track-128 retarget of the certified Fixed-Point Dual-BKZ-24 solver
(low-limb `FP_L_W = 19`, `alpha = 133423/100000`, `delta = 2046/2047`):
- `P = 704 = 11 * 64` bit fixed-point Cholesky LLL,
- exact fixed-point Fincke-Pohst block-24 enumeration (`fp_enum_block`) for
  primal blocks `[a, a + 24)` and reversed dual blocks `(0, 24)`,
- unimodular primal and dual Euclidean block insertions,
- certified Cohn-Elkies block-24 Hermite bound `hEff <= 10010011/5000000`,
  fixed-point relative-error bound `eta = 1/10000`, track-128 Dual-BKZ tour
  count `dbkzTours k = floor((k^2 + 4094) / 147)`, certifying
  `gamma = 46.234854` across all `1 <= k <= p <= 128`.

The dim-128 specialization tightens the layout at `k <= 128` (`inL <= 1`,
`outL <= 2`), the O(1) monotone cycle bound at `k = 128`, and the Hermite
exponent `(k-1)/23 <= 127/23`, with the input bit bound `B = 54`, precision
`L = 23`, and relative error slack `epsilon = 824/1000000`.

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, zero
`axiom`, and standard axioms `[propext, Classical.choice, Quot.sound]`.
