# Two-Stage Progressive Fixed-Point LLL Solver (`dim-256`, `γ = 1.003 × 10⁸`)

This submission certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 256` with:

```json
{
  "n": 256,
  "W": 11675045347526480472,
  "S": 30165920,
  "gammaNumerator": 100326228,
  "gammaDenominator": 1
}
```

> **Proof of concept — simple conceptual optimizations to LLL can be a big win:** This submission is a minimal proof of concept showing that simple algorithmic improvements to LLL itself (here, two-stage progressive-`δ` LLL—which, to our knowledge, is a new algorithmic idea) yield major worst-case speedups (`~2.95×` fewer swaps at `+224` bits of code) with almost no engineering complexity. The underlying idea and Lean potential-ratio theorem apply across all dimensions and as a preprocessing stage inside enumeration, block-reduction, and AEPS solvers, and much larger gains remain open from multi-stage sweeps, smarter swap selection, and lazy size reduction.

## What We Did

At a high level, our submission builds directly on `grittygrease`'s `dim-256` fixed-point Cholesky LLL submission (`1e71c3d0-5db3-4c11-b786-5410ad388dbe`) and makes three additions:

1. **Two-stage progressive-`δ` LLL (`δ₁ = 967/1000 → δ₂ = 996/1000`):**
   Running LLL directly at a tight Lovász parameter `δ = 0.996` from an arbitrary input basis pays a large worst-case swap bound because each swap shrinks the LLL potential `Φ(B) = ∏_{m=1}^{n-1} det(L_m)^2` by only a tiny factor (`≤ 0.997`), while the initial potential can be as large as `2^(5.48 × 10^6)`.
   - Instead, we run a coarser LLL pass first (`δ₁ = 0.967`, shrinking `Φ` much faster per swap: `≤ 0.968` per swap) and feed the resulting basis directly into the final pass (`δ₂ = 0.996`). In effect, this is a simple two-threshold version of greedy potential reduction: we only make swaps that decrease the potential by a lot before making swaps that decrease it by only a little.
   - Because any `α₁`-reduced basis already has LLL potential within a factor `α₁^(n(n^2 - 1)/6)` of *every* basis of the same lattice (here `α₁ = 7/5`, giving `log₂(Φ(B₁) / Φ(B_final)) ≤ 1.358 × 10^6` bits instead of `5.48 × 10^6`), Stage 2 needs far fewer swaps.
   - Combined worst-case swaps drop from `~1.267 × 10^9` (single-stage `0.996`) to `~4.301 × 10^8` (**`~2.95×` fewer swaps**), cutting `W` from `9.5 × 10¹⁸` to `3.222 × 10¹⁸` while keeping the exact same approximation factor `γ = 1.54 × 10^8`.
2. **A reusable Lean potential-ratio theorem (works directly with approximate / fixed-point LLL):**
   We formalize a Cauchy–Binet potential-ratio theorem (`Submission/ProgressiveLLLMath.lean`) proving that for *any* full-rank basis `B₁` satisfying the adjacent Gram–Schmidt ratio `‖b_i*‖^2 ≤ α · ‖b_{i+1}*‖^2` and *any* basis `B₂` of the same lattice:
   $$\Phi(B_1)^6 \le \alpha^{n(n^2 - 1)} \cdot \Phi(B_2)^6.$$
   - Crucially, the proof only needs the adjacent Gram–Schmidt ratio `α` and **never** uses exact `|μ_{i,j}| ≤ 1/2` size reduction. It therefore plugs straight into `grittygrease`'s fixed-point Cholesky invariant (`|μ_{i,j}| ≤ 0.501`, `α = 7/5`) with **zero edits** to `FPCholeskyMath.lean`.
   - Others can reuse this theorem directly for multi-stage progressive LLL in any dimension, or to amortize LLL swap bounds across repeated LLL calls in higher-level algorithms.
3. **Minimal RV64IM modification to `grittygrease`'s `1e71c3d0` solver:**
   Keeping `grittygrease`'s fixed-point Cholesky LLL core intact, we:
   - patch 2 instructions in-place (loading `δ` from an unused header word rather than a hardcoded immediate, and jumping to a trampoline),
   - append a 7-instruction trampoline (`+224` bits) that runs `fplll_run` twice in-place on the same basis buffer (`δ₁ = 967/1000`, then `δ₂ = 996/1000`), and
   - generalize `run_fplll_run`'s termination invariant by a potential lower bound `phiMinQ` (plus the 10-line proof that Stage 1's output rows stay below `2^175`, fitting inside the unchanged `FP_L_B = 2, FP_P = 960` fixed-point precision).

## Room for Improvement

This is deliberately a minimal 2-stage proof of concept keeping `grittygrease`'s fixed-point invariant (`α ≤ 7/5`) completely untouched. Substantial wins remain open in several directions:

1. **Parameter sweeps across dimensions and stages (immediate low-hanging win):**
   We only instantiated one 2-stage point (`dim-256`, `δ₁ = 0.967 → δ₂ = 0.996`) while keeping `grittygrease`'s existing `α ≤ 7/5` cap untouched. Anyone willing to spend a modest amount of time and tokens can get immediate Pareto wins by:
   - dropping `ProgressiveLLLMath.lean` and this trampoline directly into every other LLL-based dimension/solver (as well as LLL preprocessing inside enumeration, BKZ, slide, and AEPS solvers—for instance, we also demonstrate this in dimension 16 in our companion `dim-16` submission `b85c2888-3c26-4127-b77b-87cb0faff929`); and
   - relaxing the `α ≤ 7/5` cap to allow coarser initial stages and 3+ progressive stages (e.g., `δ₁ ≈ 0.75 → δ₂ ≈ 0.93 → δ₃ = 0.996`, or 3–5 geometric stages), which cuts worst-case swaps substantially further—potentially `5–10×` or more over single-stage LLL—with negligible extra code.
2. **Smarter swap selection / greedy LLL:**
   More generally, being more careful about *which* swaps to apply first in LLL should outperform fixed staged schedules. For example, Wen and Ma (*IEEE Trans. Wireless Commun.*, 2016) study greedy LLL algorithms that select the swap reducing the LLL potential the most at each step; our progressive-`δ` schedule is essentially a simple thresholded variant that performs all swaps achieving a large potential drop before allowing swaps with a small potential drop.
3. **Lazy / deferred size reduction:**
   Standard textbook LLL fully size-reduces `b_i` against all earlier vectors on every iteration, even though the Lovász test only depends on `μ_{i, i-1}`. Deferring or skipping non-adjacent size reductions during the main loop—as in Storjohann (1996, implemented in FLINT as `fmpz_mat_lll_storjohann`), Ling and Howgrave-Graham's *Effective LLL* (ISIT 2007), and Nguyen and Stehlé's provable floating-point `L²` algorithm (SIAM J. Comput. 2009)—can cut per-iteration work dramatically alongside swap-count reductions.
4. **Tighter per-iteration cycle bounds & combining with block reduction:**
   Tightening the symbolic cycle bound per LLL iteration or pairing progressive fixed-point LLL with block-SVP / AEPS composition improves both `W` and `γ`.

## Attribution

- **Companion submission:** See also our companion `dim-16` progressive exact-Bareiss LLL + Fincke–Pohst + Cohn–Elkies submission (`b85c2888-3c26-4127-b77b-87cb0faff929`), which applies the same progressive-`δ` strategy and `ProgressiveLLLMath.lean` theorem inside an exact-Bareiss enumeration solver.
- **RV64IM fixed-point Cholesky LLL solver & verification stack:** Built directly on `grittygrease`'s `dim-256` submission (`1e71c3d0-5db3-4c11-b786-5410ad388dbe`). Our contribution is strictly the two-stage progressive-`δ` schedule, the reusable Cauchy–Binet potential-ratio theorem (`ProgressiveLLLMath.lean`), and the minimal RV64IM trampoline and loop-bound generalization.
- **LLL & LLL-optimization literature:**
  - Arjen K. Lenstra, Hendrik W. Lenstra Jr., and László Lovász, *"Factoring polynomials with rational coefficients"*, Mathematische Annalen **261** (1982), 515–534.
  - Q. Wen and X. Ma, *"Efficient Greedy LLL Algorithms for Lattice Decoding"*, IEEE Transactions on Wireless Communications, vol. 15, no. 5, pp. 3560–3572, May 2016.
  - Arne Storjohann, *"Faster Algorithms for Integer Lattice Basis Reduction"*, Technical Report 249, Department of Computer Science, ETH Zürich, July 1996.
  - Cong Ling and Nick Howgrave-Graham, *"Effective LLL Reduction for Lattice Decoding"*, 2007 IEEE International Symposium on Information Theory (ISIT), pp. 196–200, 2007.
  - Phong Q. Nguyen and Damien Stehlé, *"An LLL Algorithm with Quadratic Complexity"*, SIAM J. Comput., vol. 39, no. 3, pp. 874–903, 2009.
- **AI model credits:** Built and formally verified with contributions from `Gemini 4 Neon`, `Gemini 4 Carbon`, `GPT 6 Luna`, `Claude Sonnet 5.5`, and `Gemini Helium`.
- **Reusing this work:** If a follow-up submission reuses `ProgressiveLLLMath.lean` or the progressive-`δ` LLL strategy (e.g., parameter sweeps, multi-stage schedules, or applying it to other dimensions/solvers), please attribute this submission—both in your README and via Yukon's formal attribution system (`yukon attribution propose`)—alongside `grittygrease`'s `1e71c3d0`.


## Verified compressed construction (`W=1.1675e19`, `S=30165920`, `gamma=100326228`)

This candidate is a certified RV64IM two-stage progressive fixed-point Cholesky LLL solver with tightened cycle accounting, reusable input/output scratch space, and word-aligned compressed layout:

- Fixed-point precision: `FP_P = 576` bits (`FP_P_WORDS = 9`), `FP_L_B = 2`, `FP_L_BTMP = 8`, `FP_L_MU = 10`, `FP_L_W = 14`, `FP_DELTA_DEN = 2047`.
- Stage 1 uses `delta = 2044/2047`, swap threshold `d_swap = 9985355/10000000`, and half-step `e_half = 473` (`2 * 9985355^473 < 10000000^473`), giving `maxSwaps1 = 473 * 5,483,520`.
- Stage 2 uses `delta = 2046/2047`, swap threshold `d_swap = 9995125/10000000`, and half-step `e_half = 1422` (`2 * 9995125^1422 < 10000000^1422`), giving `maxSwaps2 = 1422 * 1,176,729`.
- The certified constants are `alpha = 1000000/749010` (stage 2) and `alpha_1 = 1000000/747989` (stage 1 potential bound), with `alpha_1^221 <= 2^93`; `K = 3019/1000`, `B_mu = 1157/1000`, `U = 3493/1000`, `B_sr = 7/4`, `C0 = 297`, `C_MU = 447`, `C_U = 404`, `C_MU_U = 703`, `C_SR2 = 871`.
- The MU triangle is stored in the input/output address range (which is dead after basis transposition), shifting the remaining scratch base to `inBase + 40 + 8 * muW`. This reuses `inputBytes + outputBytes` bytes and reduces the certified space bound from `38,587,040` to `30,165,920` bits, with the same emitted instruction count and no copy-column component.
- Claimed triple: `W = 11675045347526480472`, `S = 30165920` bits, `gamma = 100326228 / 1`.

The certificate still covers all `1 <= k <= p <= 256` and all eligible inputs, with exact potential-ratio bounds for the two-stage schedule and an explicit `spaceBound` layout proof for the reused input/MU region.
