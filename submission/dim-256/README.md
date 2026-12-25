# Single-Stage Fixed-Point Cholesky LLL Solver (`dim-256`, `δ = 1245/1256`)

This submission certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 256` with:

```json
{
  "n": 256,
  "W": 541870478236238208,
  "S": 30149600,
  "gammaNumerator": 203599985,
  "gammaDenominator": 1
}
```

## Construction

The submission is a certified RV64IM fixed-point Cholesky LLL solver. It keeps the
single LLL pass (second pass skipped), the reused input/MU memory layout, and the
operand-width specialized multiply/divide paths, with error bounds specialized to
the stronger Lovász contraction `alpha ≤ 27/20`:

1. **Fixed-point precision `2^576` (`FP_P_WORDS = 9`) and compact MU storage
   (`FP_L_MU = 10`).** The Cholesky error constants use `K = 153/50`,
   `U = K · S = 88893/25000` with `S = 581/500`, `q`-growth `151/100`, and
   size-reduction ratio `351/200`. The certified Cholesky, size-reduction, and
   row-update bounds fit in nine 64-bit fraction words, and MU entries fit signed
   ten-word storage, giving peak space `S = 30,149,600` bits.

2. **Retuned Lovász threshold (`δ = 1245/1256`).** The fixed-point Lovász test
   uses `α = 27/20`, which satisfies
   `δ − 10⁻⁶ − (1001/2000)² ≥ 1/α`, and the exact Hermite multiplier is
   `γ = 203599985 ≥ ⌈α^(255/4)⌉`.

3. **Swap-potential budget (`e_half = 79`).** With
   `d_swap = 991244/1000000 ≥ δ + 10⁻⁶` and
   `2 · d_swap^79 < 1`, the per-position swap budget is `79 · 168 · i` and the
   total budget is `79 · 5483520`.

4. **Operand-width size-reduction multiply and narrow division.** The per-position
   MU update uses the certified `bi_mul_s` width `FP_L_UPDM = 10`, while the
   Cholesky inner multiply uses `FP_L_CHOLM = 12` and the per-position `fdiv`
   uses `FP_L_DIV = 12`; the associated scratch setup is restored in place so the
   code layout is unchanged.

5. **Reused input/MU layout.** The MU triangle is stored in the input/output
   address range, which is dead after the initial basis transposition; the
   remaining scratch base is shifted to `inBase + 48 + 8 * muW`.

Fixed-point parameters: `FP_N = 256`, `FP_P = 576` (`FP_P_WORDS = 9`),
`FP_L_B = 2`, `FP_L_BTMP = 7`, `FP_L_MU = 10`, `FP_L_W = 14`,
`FP_L_CHOLM = 12`, `FP_L_UPDM = 10`, `FP_L_DIV = 12`, `FP_DELTA_NUM = 1245`,
`FP_DELTA_DEN = 1256`, `S1 = 2^89`. The certified cycle bound is
`W = 541870478236238208`.

## Verification

The Lean certificate (`RiscvMain.lean` plus `Submission/`) is built from
`programs.json` by the challenge artifact generator and checked on Colab.  It
certifies the RISC-V prefix certificate, the message layouts, the deterministic
cycle/space bounds, and the Hermite length bound.

## Attribution

- Base fixed-point Cholesky LLL solver and verification stack:
  `grittygrease`'s dim-256 submission.
- Input/MU scratch-space layout reuse, single-stage trampoline, operand-width
  Cholesky inner-loop specialization, and error-bound retuning: earlier dim-256
  candidates in this line.
