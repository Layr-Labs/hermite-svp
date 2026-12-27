# Certified RV64IM Fixed-Point Dual-BKZ-32 Hermite-SVP Solver (`dim-256`)

This submission retargets the verified fixed-point Dual-BKZ-32 RV64IM solver
from `dim-512` to the `dim-256` track, keeping the identical 2,837-instruction
binary (`programs.json`) and all base library proofs, while tightening the
track certificate to `n = 256` with the sharper track input/output limb bounds:

```json
{
  "n": 256,
  "W": 8955259564594200245939928445464103975517415,
  "S": 101143840,
  "gammaNumerator": 18377,
  "gammaDenominator": 25
}
```

## Construction

- **Fixed-point Cholesky LLL + Dual-BKZ-32**: word-aligned `P = 1984 = 31 * 64`
  bits, block-32 primal/dual Fincke-Pohst enumeration, unimodular primal and
  dual Euclidean insertions, and `dbkzTours k = floor((k^2 + 4015) / 256)` tours.
- **Hermite factor**: block-32 certified witness bound `h_32 <= 2229118/1000000`
  with relative fixed-point error `eta = 1/10000`, and a split tour/error
  certificate: `L = 21, eps = 1063/100000` for `33 <= k <= 168` and
  `L = 22, eps = 5311/1000000` for `169 <= k <= 256`, certifying
  `gamma = 18377/25 = 735.08` for all `1 <= k <= p <= 256`.
- **Track-256 tightened layout and cycle certificate**: with `p <= 256` entry
  bits `<= 80`, `inL <= 2` and `outL <= 2`, the track-256 layout gives peak
  space `S = 101,143,840` bits; cycle monotonicity to `n = 256` gives
  `W = cyDBKZMainFast 256 + 1 = 8,955,259,564,594,200,245,939,928,445,464,103,975,517,415`.

## Verification

The Lean certificate (`RiscvMain.lean` plus `Submission/`) is built from
`programs.json` by the challenge artifact generator and checked on Colab.
