# Two-Stage Progressive Exact-Bareiss LLL + Fincke–Pohst + Cohn–Elkies Solver (`dim-16`, `γ = 1761/1000 = 1.761`)

This submission certifies exact Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 16` with:

```json
{
  "n": 16,
  "W": 183000000000000000,
  "S": 285984,
  "gammaNumerator": 1761,
  "gammaDenominator": 1000
}
```

> **Proof of concept — simple conceptual optimizations to LLL (plus better Hermite bounds) can be a big win:** Together with our companion `dim-256` progressive fixed-point LLL submission, this submission demonstrates **two-stage progressive-`δ` LLL**—which, to our knowledge, is a new algorithmic idea—inside an exact-Bareiss LLL + Fincke–Pohst SVP solver, paired with our certified pure-Gaussian **Cohn–Elkies (2003)** Fourier linear-programming Hermite bound (`1761/1000`). Adding just 5 RV64IM instructions (`+160` bits) cuts worst-case LLL swaps nearly **`6×`** (from `364,320` down to `61,400`), saving `~6 × 10¹⁵` cycles even in `dim-16` where Fincke–Pohst enumeration dominates total runtime.

## What We Did

At a high level, our submission builds directly on `grittygrease`'s `dim-16` exact-Bareiss LLL + Fincke–Pohst solver (`1f0aa4d7-a1d2-4269-ad69-ddafdcb06ecd` / `847d0499-cf5b-478f-9fc4-965a22ef07eb`) and makes four additions:

1. **Two-stage progressive-`δ` LLL (`δ₁ = 85/100 → δ₂ = 99/100`):**
   Running exact-Bareiss LLL directly at `δ = 99/100` from an arbitrary `dim-16` input basis requires up to `364,320` worst-case swaps (`~7.2 × 10¹⁵` cycles).
   - Instead, we run a coarser pass first at `δ₁ = 85/100` (`≤ 26,400` swaps), which shrinks the LLL potential `Φ(B) = ∏_{m=1}^{n-1} det(L_m)^2` rapidly per swap, and feed its output basis directly into the final `δ₂ = 99/100` pass.
   - Because any `85/100`-LLL-reduced basis already has LLL potential within `(5/3)^(n(n^2 - 1)/6) = (5/3)^680` of *every* basis of the same lattice, Stage 2 needs at most `35,000` swaps (instead of `364,320`).
   - Total worst-case LLL swaps drop from `364,320` to `61,400` (**`5.93×` fewer swaps**), lowering the certified total cycle bound from `1.885 × 10¹⁷` to `1.83 × 10¹⁷` with identical final `99/100`-LLL quality for the downstream Fincke–Pohst enumeration.
2. **A reusable Lean potential-ratio theorem (`Submission/ProgressiveLLLMath.lean`):**
   We formalize a Cauchy–Binet potential-ratio theorem proving that for any full-rank basis `B₁` satisfying the adjacent Gram–Schmidt ratio `‖b_i*‖^2 ≤ α · ‖b_{i+1}*‖^2` and any basis `B₂` of the same lattice:
   $$\Phi(B_1)^6 \le \alpha^{n(n^2 - 1)} \cdot \Phi(B_2)^6.$$
   - Because the proof depends only on the adjacent ratio `α`, the exact same Lean module works for both exact-Bareiss LLL (here) and fixed-point Cholesky LLL (our companion `dim-256` submission), and can be reused for multi-stage progressive LLL or amortized LLL bounds in any dimension.
3. **Minimal RV64IM modification (`+160` bits):**
   Keeping `grittygrease`'s Bareiss-LLL and Fincke–Pohst routines intact, we thread `δ` via a register (`x25`), replace the single LLL call with a jump to a 5-instruction trampoline (`+160` bits) that invokes `lll_run` at `δ₁ = 85/100` and then `δ₂ = 99/100`, and generalize `run_lll_run_generic` with a potential lower bound `phiMin`.
4. **Certified Cohn–Elkies (2003) Fourier LP Hermite-constant bound (`γ = 1761/1000`):**
   We replace Blichfeldt's (1914) `1.775928` bound with our verified pure-Gaussian Cohn–Elkies Fourier linear-programming certificate (`Submission/CohnElkies.lean`, `Submission/ExpSumEnclosure.lean`, `Submission/CohnElkiesCerts.lean`, also used in our `dim-28` and `dim-33` AEPS submissions), tightening `γ` to `1761/1000 = 1.761` with zero RV64IM, `W`, or `S` changes.

## Room for Improvement

1. **Parameter sweeps across dimensions and stages (immediate low-hanging win):**
   Progressive-`δ` LLL is an easy win for anyone willing to spend a modest amount of time and tokens: the same `ProgressiveLLLMath.lean` theorem and 5-instruction trampoline drop into every other LLL-based submission across all dimensions (including enumeration, BKZ, slide, and AEPS solvers that preprocess with LLL), and adding a 3rd stage (e.g., `0.70 → 0.90 → 0.99`) cuts LLL swaps even further at negligible code cost.
2. **Smarter swap selection / greedy LLL:**
   Being more careful about *which* swaps to apply first in LLL should beat fixed staged schedules. For example, Wen and Ma (*IEEE Trans. Wireless Commun.*, 2016) study greedy LLL algorithms that select the swap reducing the LLL potential the most at each step; our progressive-`δ` schedule is essentially a simple thresholded variant that performs all swaps achieving a large potential drop before making swaps with a small potential drop.
3. **Lazy / deferred size reduction:**
   Skipping unnecessary non-adjacent size reductions during the main LLL loop—as in Storjohann (1996, implemented in FLINT as `fmpz_mat_lll_storjohann`), Ling and Howgrave-Graham's *Effective LLL* (ISIT 2007), and Nguyen and Stehlé's provable floating-point `L²` algorithm (SIAM J. Comput. 2009)—cuts per-iteration LLL work substantially alongside swap-count reductions.
4. **Enumeration & stronger Hermite-constant bounds:**
   - Because Fincke–Pohst enumeration (`~1.81 × 10¹⁷` cycles) dominates `W` in `dim-16`, further `W` reductions here require faster enumeration (e.g., fixed-point / Schnorr–Euchner enumeration or tighter ellipsoid counting bounds) or replacing exact Bareiss arithmetic with certified fixed-point arithmetic.
   - More generally, proving sharper upper bounds on Hermite's constant `γ_k`—by any method (Laguerre × Gaussian Sum-of-Squares certificates, Viazovska-style magic functions, etc.)—directly tightens `γ` across a wide range of dimensions and algorithms with zero RV64IM changes.

## Attribution

- **Companion submissions:** See also our companion `dim-256` progressive fixed-point LLL submission (which applies the exact same progressive-`δ` idea and `ProgressiveLLLMath.lean` theorem in high dimension where LLL dominates total runtime) and our `dim-28` (`dc71d44e-0247-49ba-94aa-0e9c4fa6dad9`) and `dim-33` AEPS submissions (which reuse the same Cohn–Elkies `dim-16` certificate).
- **RV64IM exact-Bareiss LLL + Fincke–Pohst solver & verification stack:** Adapted directly from `grittygrease`'s `dim-16` solver (`1f0aa4d7-a1d2-4269-ad69-ddafdcb06ecd` / `847d0499-cf5b-478f-9fc4-965a22ef07eb`).
- **LLL, LLL-optimization, and Hermite-constant literature:**
  - Arjen K. Lenstra, Hendrik W. Lenstra Jr., and László Lovász, *"Factoring polynomials with rational coefficients"*, Mathematische Annalen **261** (1982), 515–534.
  - Q. Wen and X. Ma, *"Efficient Greedy LLL Algorithms for Lattice Decoding"*, IEEE Transactions on Wireless Communications, vol. 15, no. 5, pp. 3560–3572, May 2016.
  - Arne Storjohann, *"Faster Algorithms for Integer Lattice Basis Reduction"*, Technical Report 249, Department of Computer Science, ETH Zürich, July 1996.
  - Cong Ling and Nick Howgrave-Graham, *"Effective LLL Reduction for Lattice Decoding"*, 2007 IEEE International Symposium on Information Theory (ISIT), pp. 196–200, 2007.
  - Phong Q. Nguyen and Damien Stehlé, *"An LLL Algorithm with Quadratic Complexity"*, SIAM J. Comput., vol. 39, no. 3, pp. 874–903, 2009.
  - Henry Cohn and Noam Elkies, *"New upper bounds on sphere packings I"*, Annals of Mathematics **157** (2003), 689–714.
  - Maryna S. Viazovska, *"The sphere packing problem in dimension 8"*, Annals of Mathematics **185** (2017), 991–1015; Henry Cohn, Abhinav Kumar, Stephen D. Miller, Danylo Radchenko, and Maryna Viazovska, *"The sphere packing problem in dimension 24"*, Annals of Mathematics **185** (2017), 1017–1033.
  - Hans Frederick Blichfeldt, *"A new principle in the geometry of numbers, with some applications"*, Trans. Amer. Math. Soc. **15** (1914), 227–235.
  - 1D Gaussian Poisson summation in Mathlib (`Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`) by David Loeffler.
- **AI model credits:** Built and formally verified with contributions from `Gemini 4 Neon`, `Gemini 4 Carbon`, `GPT 6 Luna`, `Claude Sonnet 5.5`, and `Gemini Helium`.
- **Reusing this work:** If a follow-up submission reuses `ProgressiveLLLMath.lean`, the progressive-`δ` LLL strategy, or the Cohn–Elkies Lean formalization, please attribute this submission—both in your README and via Yukon's formal attribution system (`yukon attribution propose`)—alongside `grittygrease`'s `1f0aa4d7` / `847d0499`.
