# Prefix-Sublattice Hermite-SVP Solver (`dim-28`, `γ = 87/20 = 4.35`)

This submission certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 28` with:

```json
{
  "n": 28,
  "W": 2000000000000000000,
  "S": 1030944,
  "gammaNumerator": 87,
  "gammaDenominator": 20
}
```

## What We Did

At a high level, our submission does four things:

1. **The simplest case of the AEPS framework:** We implement the simplest version of the Aggarwal–Espitau–Peters–Stephens-Davidowitz (SOSA 2025) recursive lattice reduction framework, in which one first uses a subroutine to find a dense lower-dimensional sublattice (here of rank `k₁ = min(k, 16)`) and then finds a short nonzero vector inside that sublattice. In this one-step special case, much of the general recursive framework collapses: no dual bases or basis re-insertions are needed, because a short vector of the sublattice is already a short vector of the original lattice.
2. **Concrete instantiation (LLL + Fincke–Pohst enumeration):** We instantiate the dense-sublattice step with `99/100`-LLL (taking the sublattice spanned by the first `k₁` reduced basis vectors) and the short-vector step with exact Fincke–Pohst enumeration on that `k₁`-dimensional prefix.
3. **Technical modifications to the existing RV64IM solver:** Building directly on `grittygrease`'s `dim-16` RV64IM solver (`1f0aa4d7-a1d2-4269-ad69-ddafdcb06ecd`), we:
   - widened the exact Bareiss integer arithmetic from `L = 12` to `L = 24` 64-bit limbs and re-proved the intermediate bit-width, swap-count, and ellipsoid-enumeration bounds up to `n = 28`;
   - added a 5-instruction trampoline (`1896..1900`) that sets the enumeration rank to `k₁ = min(k, 16)` without altering the rest of the verified machine code; and
   - formalized the modular sublattice-composition theorem and the LLL prefix-determinant bound in Lean (`Submission/SublatticeCompose.lean`, `Submission/PrefixSublattice.lean`, `Submission/LLLReduced.lean`).
4. **Generic Hermite-constant improvement:** We plugged in our pure-Gaussian Cohn–Elkies (2003) Fourier linear-programming bound at `k₁ = 16` (`1761/1000`, improving on Blichfeldt's `1.775928`; `Submission/CohnElkies.lean`, `Submission/ExpSumEnclosure.lean`, `Submission/CohnElkiesCerts.lean`). Composing that with the LLL prefix bound gives `γ ≤ (1761/1000) · (50/37)^3 < 87/20 = 4.35`.

## Room for Improvement

This is deliberately a minimal proof of concept of sublattice composition on RV64IM. Major improvements remain open in several directions:

1. **Multi-step primal + dual sublattice composition (full AEPS / slide / BKZ):**
   - Here we only run a single prefix-enumeration step. Combining multiple primal and dual projected-block SVP calls (e.g., general recursive AEPS, Mordell-style dual steps, or slide reduction) yields much smaller `γ` and scales to higher dimensions at modest additional cost.
2. **Replacing exact integer Bareiss arithmetic:**
   - Exact `L = 24`-limb Bareiss arithmetic dominates both `W` and `S` and runs into single-word (`int64`) basis-entry headroom limits in the low 30s. Replacing exact Bareiss with certified floating-point or interval arithmetic for Gram–Schmidt and LLL (while keeping exact integer basis updates) offers orders-of-magnitude gains in `W`, `S`, and reachable dimension.
3. **Generic LLL speedups and tighter analysis:**
   - We kept single-stage `99/100`-LLL here; running a faster low-`δ` LLL pass before `δ = 99/100` (progressive LLL) substantially cuts worst-case LLL swaps (`W`), and tightening the size-reduction coefficient growth bound in `Submission/LLLBounds.lean` relaxes intermediate bit-width requirements.
4. **Better bounds on Hermite's constant:**
   - More generally, proving tighter upper bounds on Hermite's constant `γ_k`—by any method (Laguerre × Gaussian Sum-of-Squares certificates, exact low-dimensional bounds, Viazovska-style magic functions, etc.)—directly tightens `γ` here and across higher-dimensional block/sublattice algorithms with zero RV64IM changes.

## Attribution

- **RV64IM Bareiss-LLL + Fincke–Pohst solver & verification stack:** Adapted directly from `grittygrease`'s `dim-16` submission (`1f0aa4d7-a1d2-4269-ad69-ddafdcb06ecd`).
- **Recursive lattice reduction / AEPS framework:** Divesh Aggarwal, Thomas Espitau, Spencer Peters, and Noah Stephens-Davidowitz, *"Recursive lattice reduction — A framework for finding short lattice vectors"*, SOSA 2025, pp. 533–573 (`arXiv:2311.15064`).
- **Hermite constant bounds & sphere-packing literature:**
  - Henry Cohn and Noam Elkies, *"New upper bounds on sphere packings I"*, Annals of Mathematics **157** (2003), 689–714.
  - Maryna S. Viazovska, *"The sphere packing problem in dimension 8"*, Annals of Mathematics **185** (2017), 991–1015; Henry Cohn, Abhinav Kumar, Stephen D. Miller, Danylo Radchenko, and Maryna Viazovska, *"The sphere packing problem in dimension 24"*, Annals of Mathematics **185** (2017), 1017–1033.
  - Hans Frederick Blichfeldt, *"A new principle in the geometry of numbers, with some applications"*, Trans. Amer. Math. Soc. **15** (1914), 227–235.
  - 1D Gaussian Poisson summation in Mathlib (`Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`) by David Loeffler.
