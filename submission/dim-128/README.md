# Single-Stage Fixed-Point Cholesky LLL Solver (`dim-128`, `δ = 2045/2046`)

This submission certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 128` with:

```json
{
  "n": 128,
  "W": 240000000000000000,
  "S": 4459616,
  "gammaNumerator": 9662,
  "gammaDenominator": 1
}
```

## Construction

The submission is a certified RV64IM fixed-point Cholesky LLL solver for
`dim-128`. It keeps the single LLL pass (second pass skipped), the reused
input/MU memory layout, and operand-width specialized multiply/divide paths,
with error bounds specialized to the Lovász contraction `alpha ≤ 27/20`:

1. **Fixed-point precision `2^320` (`FP_P_WORDS = 5`) and compact MU storage
   (`FP_L_MU = 6`).** The Cholesky error constants use `K = 153/50`,
   `U = K · S = 88893/25000` with `S = 581/500`, `q`-growth `151/100`, and
   size-reduction ratio `351/200`. The certified Cholesky, size-reduction, and
   row-update bounds fit in five 64-bit fraction words, and MU entries fit
   signed six-word storage, giving peak space `S = 4,459,616` bits.

2. **Retuned Lovász threshold (`δ = 2045/2046`).** The fixed-point Lovász test
   uses `α = 13351/10000`, which satisfies
   `δ − 10⁻⁶ − (1001/2000)² ≥ 1/α`, and the exact Hermite multiplier is
   `γ = 9662 ≥ ⌈α^(127/4)⌉`.

3. **Swap-potential budget (`e_half = 1424`).** With
   `d_swap = 2050/2051 ≥ δ + 10⁻⁶` and
   `2 · d_swap^1424 < 1`, the per-position swap budget is `1424 · 103 · i` and the
   total budget is `1424 · 837184`.

4. **Operand-width size-reduction multiply and narrow division.** The per-position
   MU update uses the certified `bi_mul_s` width `FP_L_UPDM = 6`, while the
   Cholesky inner multiply uses `FP_L_CHOLM = 7` and the per-position `fdiv`
   uses `FP_L_DIV = 7`; the associated scratch setup is restored in place so the
   code layout is unchanged.

5. **Reused input/MU layout.** The MU triangle is stored in the input/output
   address range, which is dead after the initial basis transposition; the
   remaining scratch base is shifted to `inBase + 48 + 8 * muW`. For `p ≤ 128`
   the output has two limbs, so the certified output width is `2` limbs.

Fixed-point parameters: `FP_N = 128`, `M_sq_0 = 2^103`, `S1 = 2^57`,
`FP_P = 320` (`FP_P_WORDS = 5`), `FP_L_B = 1`, `FP_L_BTMP = 4`,
`FP_L_MU = 6`, `FP_L_W = 8`, `FP_L_CHOLM = 7`, `FP_L_UPDM = 6`,
`FP_L_DIV = 7`, `FP_DELTA_NUM = 2045`, `FP_DELTA_DEN = 2046`. The certified
cycle bound is `W = 240000000000000000` (`≈ 2^57.74`).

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
  candidates in this line; dim-128 specialization (`P = 320`, `L_W = 8`,
  `S1 = 2^57`, `M = 2^103`, `γ = 13744`) added in this candidate.
