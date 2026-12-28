# Certified RV64IM Fixed-Point `Dual-BKZ-21` Hermite-SVP Solver (`dim-128`)

Certifies a deterministic (100%) worst-case RV64IM Hermite-SVP solver for
`dim-128`, covering every dimension `1 <= k <= p <= 128` and every eligible
input `RiscvDimensionInput p basis`.

| Metric | Value |
| --- | ---: |
| Dimension (`n`) | `128` |
| Worst-case cycles (`W`) | `142,971,679,250,685,177,292,911,231` (`~2^86.89`) |
| Peak space (`S`, bits) | `11,823,904` (`~11.82 Mb`, `1.41 MiB`) |
| Certified Hermite factor (`gamma`) | `60819 / 1000` (`60.819`) |
| Program | `2,837` RV64IM instructions (`11,348` bytes) |

## Algorithm

Track-128 retarget of the certified Fixed-Point Dual-BKZ-21 solver:
- `P = 704 = 11 * 64` bit fixed-point Cholesky LLL (`delta = 991/1000`,
  certified Lovasz ratio `alpha = 1356/1000`),
- exact fixed-point Fincke-Pohst block-21 enumeration (`fp_enum_block`) for
  primal blocks `[a, a + 21)` and reversed dual blocks `(0, 21)`,
- unimodular primal and dual Euclidean block insertions,
- certified Cohn-Elkies block-21 Hermite bound, fixed-point relative-error
  bound `eta = 1/10000`, and track-128 Dual-BKZ tour count
  `dbkzTours k = floor((k^2 + 4094) / 112)`, certifying `gamma = 60.819` across
  all `1 <= k <= p <= 128`.

The Hermite-factor certificate is tightened from the dim-256 exponent
`(k-1)/20 <= 255/20` to the dim-128 exponent `(k-1)/20 <= 127/20`
(`(19088309/10000000)^(127/20) * (1 + 2656/1000000) <= 60819/1000`), the
layout certificate specializes the scratch bound to `k <= 128` (`inL <= 1`,
`outL <= 2`), and the O(1) monotone cycle bound is evaluated at `k = 128`
(`W = cyDBKZMainFast 128 + 1`).

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, zero
`axiom`, and standard axioms `[propext, Classical.choice, Quot.sound]`.
