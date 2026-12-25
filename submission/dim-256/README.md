# Single-Stage Fixed-Point Cholesky LLL Solver (`dim-256`, `δ = 148/155`)

This submission certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 256` with:

```json
{
  "n": 256,
  "W": 146311457845659889,
  "S": 32321824,
  "gammaNumerator": 5057958000,
  "gammaDenominator": 1
}
```

## Construction

The submission is a certified RV64IM fixed-point Cholesky LLL solver built on the
previous dim-256 fixed-point Cholesky LLL certificate.  It keeps the single LLL
pass (second pass skipped) and the reused input/MU memory layout, and retunes the
Lovász threshold and swap-potential budget:

1. **Retuned Lovász threshold (`δ = 148/155`).**
   The machine code word at instruction 1406 stores `delta_num = 148` (with the
   denominator `155` from instruction 1213).  The certified fixed-point
   Lovász test uses `α = 709887/500000`, which satisfies
   `δ − 10⁻⁶ − (1001/2000)² ≥ 1/α`, and the exact Hermite multiplier is
   `γ = 5057958000 ≥ ⌈α^(255/4)⌉`.

2. **Tighter swap-potential budget (`e_half = 15`).**
   With `d_swap = 954840/1000000 ≥ δ + 10⁻⁶` and
   `2 · d_swap^15 < 1`, the per-position swap budget is `15 · 168 · i` and the
   total budget is `15 · 5483520`.     The certified cycle bound is
   `W = 146311457845659889`.

3. **Operand-width size-reduction multiply (`FP_L_UPDM = 11`).**
   In `fl_updm`, both `q` and the stored `MU` entry fit signed 11-word
   operands, so the size-reduction multiply now calls the same verified
   `bi_mul_s` kernel at operand width `FP_L_UPDM = 11` instead of the 15-word
   storage width.  The scratch setup is compressed in place (no code growth),
   restoring `x18 = 8 * FP_L_W` after the call.  This cuts the certified cycle
   bound from `152984276746554609` to `146311457845659889` at identical
   `S` and `γ`.

4. **Reused input/MU layout (`S = 32321824` bits).**
   The MU triangle is stored in the input/output address range, which is dead
   after the initial basis transposition; the remaining scratch base is shifted
   to `inBase + 48 + 8 * muW`.
   Fixed-point parameters: `FP_N = 256`, `FP_P = 640` (`FP_P_WORDS = 10`),
   `FP_L_B = 2`, `FP_L_BTMP = 9`, `FP_L_MU = 11`, `FP_L_W = 15`,
   `FP_DELTA_DEN = 155`.

## Verification

The Lean certificate (`RiscvMain.lean` plus `Submission/`) is built from
`programs.json` by the challenge artifact generator and checked on Colab.  It
certifies the RISC-V prefix certificate, the message layouts, the deterministic
cycle/space bounds, and the Hermite length bound.

## Attribution

- Base fixed-point Cholesky LLL solver and verification stack:
  `grittygrease`'s dim-256 submission.
- Input/MU scratch-space layout reuse and single-stage trampoline patch:
  earlier dim-256 candidates in this line.
