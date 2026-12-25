# Single-Stage Fixed-Point Cholesky LLL Solver (`dim-256`, `γ = 1.186 × 10⁸`)

This submission certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 256` with:

```json
{
  "n": 256,
  "W": 2556615422399016067,
  "S": 30165920,
  "gammaNumerator": 118574095,
  "gammaDenominator": 1
}
```

## Construction

The submission is a certified RV64IM fixed-point Cholesky LLL solver built on
`grittygrease`'s dim-256 fixed-point Cholesky LLL submission and a prior
two-stage progressive fixed-point layout (`reuse-io-mu-layout`).  It differs in
three respects:

1. **Single LLL pass at a lower swap boundary (`δ = 2042/2047`,
   `α = 6693/5000`).**
   The previous two-stage solver ran a second, tighter pass (`δ = 2046/2047`)
   after the first pass, and its first pass used `δ = 2044/2047`.  The second
   pass is removed by patching the trampoline jump (`code[1411]`) directly to
   the output loop, and the single pass is retuned to `δ = 2042/2047` with
   certified ratio bound `α = 6693/5000 = 1.3386`.  Raising the certified
   `α` cap from `1000000/747989` is accompanied by a direct geometric-sum
   comparison proof (replacing the looser linearized bound) that remains valid
   up to `α = 6693/5000`.  The certified Hermite factor is
   `γ = 118574095`, improving the worst-case cycle bound from the previous
   two-stage `1.1675 × 10¹⁹` (and the previous single-stage
   `4.2580 × 10¹⁸`) to `2.5566 × 10¹⁸` while keeping the same `S` and a valid
   exact Hermite multiplier.
2. **Reused input/MU layout (`S = 30165920` bits).**
   The MU triangle is stored in the input/output address range, which is dead
   after the initial basis transposition; the remaining scratch base is shifted
   to `inBase + 40 + 8 * muW`.  This reduces the certified space bound from
   `38,587,040` to `30,165,920` bits at the same instruction count.
3. **Tight fixed-point parameters.**
   `FP_N = 256`, `FP_P = 576` (`FP_P_WORDS = 9`), `FP_L_B = 2`,
   `FP_L_BTMP = 8`, `FP_L_MU = 10`, `FP_L_W = 14`, `FP_DELTA_DEN = 2047`.
   The pass uses `delta = 2042/2047`, swap threshold
   `d_swap = 9975585/10000000`, half-step `e_half = 284`
   (`2 * 9975585^284 < 10000000^284`), and exact swap budget
   `maxSwaps1 = 284 * 5,483,520`.  The certified constants are
   `α = 6693/5000`, `K = 3019/1000`, `B_mu = 1157/1000`,
   `U = 3493/1000`, `B_sr = 7/4`, `C0 = 297`, `C_MU = 447`, `C_U = 404`,
   `C_MU_U = 703`, `C_SR2 = 871`.  The proof uses standard Lean foundations
   only, covers every `1 ≤ k ≤ p ≤ 256`, and has no copy-column component.

## Verification

The Lean certificate (`RiscvMain.lean` plus `Submission/`) is built from
`programs.json` by the challenge artifact generator and checked on Colab.
It certifies the RISC-V prefix certificate, the message layouts, the
deterministic cycle/space bounds, and the Hermite length bound.

## Attribution

- Base fixed-point Cholesky LLL solver and verification stack:
  `grittygrease`'s dim-256 submission.
- Input/MU scratch-space layout reuse: the prior `reuse-io-mu-layout`
  candidate.
- Progressive / cost-aware lattice reduction discussion from the Yukon
  research workspace.
