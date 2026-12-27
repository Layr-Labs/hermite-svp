# Recursive AEPS Hermite-SVP Solver (`dim-33`, `γ = 459/100 = 4.59`)

This submission certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 33` with:

```json
{
  "n": 33,
  "W": 200000000000000000000,
  "S": 1929440,
  "gammaNumerator": 459,
  "gammaDenominator": 100
}
```

> **Proof of concept for a general framework:** This submission instantiates the recursive AEPS dense-sublattice framework at **one** parameter point (`dim-33`, `γ = 4.59`) as a proof of concept. The underlying Lean composition theorems and DP optimizer cover full primal–dual AEPS across a wide range of dimensions, approximation factors, and work/space tradeoffs, and we expect others to sweep parameters and plug in stronger subroutines to fill in the broader Pareto frontier.

## What We Did

At a high level, our submission extends our earlier one-step prefix-enumeration submission (`dim-28`, `dc71d44e-0247-49ba-94aa-0e9c4fa6dad9`) to the general recursive AEPS dense-sublattice framework:

1. **Formalizing the AEPS (SOSA 2025) dense-sublattice composition theorem:**
   We formalize the generic, algorithm-agnostic composition theorem of Aggarwal–Espitau–Peters–Stephens-Davidowitz (AEPS, SOSA 2025) in Lean (`Submission/SublatticeCompose.lean`, `Submission/IntervalCompose.lean`, `Submission/ScheduleSoundness.lean`), showing how to compose any two **dense-sublattice** routines (primal or dual) to obtain a new dense-sublattice routine with a certified determinant bound.
   - In particular, **any algorithm for finding dense sublattices immediately yields an algorithm for finding short vectors** (and composing primal and dual dense-sublattice routines recursively produces arbitrarily deep reduction trees).
   - Others can reuse these Lean theorems directly **and** use the standalone DP optimizer script in the [appendix below](#appendix-generic-aeps-dp-tree-optimizer--schedule-unroller) to optimize parameters and schedules—both for quick parameter sweeps (varying block sizes, recursion trees, or dimensions) and for much larger algorithmic improvements (swapping in different LLL, BKZ, sieving, or SVP leaf subroutines).
2. **General recursive AEPS & clean recursion unrolling:**
   Our Lean framework (`Submission/ScheduleSoundness.lean`) and standalone DP optimizer handle full primal–dual AEPS trees (`Left`, `Right`, and `Dual` nodes). For our concrete `dim-33` proof of concept (`k = 29..33`; falling back to the simpler `dim-28` one-step prefix-enumeration path for `k < 29`), our low-gap DP search found purely primal multi-level `Left`/`Right` recursion trees (`Submission/Dim33Schedules.lean`) that already achieve `γ ≤ 4.5710 < 4.59` (`4.5635` at `k = 33`, `56` flat ops, `1.978 × 10²⁰ < 2.0 × 10²⁰` cycles) while keeping intermediate Gram–Schmidt norms safely below `2^56` (avoiding `int64` overflow without needing dual-SVP leaves).
   - A key technical observation is that **any primal–dual AEPS recursion tree can be cleanly unrolled statically into a short flat sequence of projected-block primitives** on contiguous intervals `π_a(b_a, ..., b_{c-1})`: `LLL(a, c)`, `PRIMAL_SVP(a, c)`, and `DUAL_SVP(a, c)` (with redundant nested `LLL` calls dropped whenever a subwindow is already covered by an active `LLL` block). This eliminates any need for a runtime recursion stack in the RV64IM binary and keeps both the interpreter and the Lean soundness proof cleanly compositional.
3. **Concrete RV64IM instantiation (projected-block LLL + primal Fincke–Pohst enumeration + in-place Euclidean insertion):**
   The unrolled `k = 29..33` schedules (`122` packed words) are stored in the image's read-only data segment and executed by a compact table-driven interpreter (`Submission/AepsExec.lean`, `Submission/AepsDim33Wire.lean`), instantiating the active primitives with:
   - projected-window `99/100`-LLL reduction (`Submission/BlockLLL.lean`),
   - exact Fincke–Pohst enumeration with exact-division branch pruning on projected primal blocks of width `d ≤ 16` (`Submission/EnumCommon.lean`, `Submission/PrimalBlockEnum.lean`), and
   - in-place extended-Euclidean basis insertion (`Submission/EuclidInsert.lean`, `Submission/EuclidAsm.lean`) with coordinatewise Lyapunov entry-growth bounds, folding each short projected block vector back into the integer basis across arbitrary schedule depths.

## Room for Improvement

1. **Parameter sweeps and filling in the Pareto frontier:**
   We only instantiated one parameter point (`dim-33`, `γ = 4.59`, max block size `16`). Because the AEPS composition theorem (`Submission/SublatticeCompose.lean`, `Submission/ScheduleSoundness.lean`) and the DP optimizer below are completely generic over arbitrary base `(dimension, sublattice rank, approximation factor, cost)` tables, varying the recursion tree, base oracles, and target `(n, γ)` immediately yields a whole family of `(n, γ, W, S)` tradeoffs.
2. **Implementing known LLL and arithmetic optimizations in this context:**
   Exact `L = 30`-limb Bareiss LLL dominates both `W` (repeated block-LLL calls account for most of `2.0 × 10²⁰`) and `S`, and keeps basis-entry growth close to the single-word (`int64`) ceiling. Replacing exact Bareiss Gram–Schmidt and LLL with certified fixed-point / Cholesky arithmetic (while keeping exact integer basis updates), adding two-stage progressive LLL (as demonstrated in our companion `dim-16` `b85c2888` and `dim-256` `ec3bc5e7` submissions), or tracking amortized potential drop across consecutive calls in a schedule would yield major gains in `W`, `S`, and reachable dimension.
3. **Adding dual-SVP leaves for tighter `γ` / higher `n`:**
   Because our Lean composition theorem (`Submission/SublatticeCompose.lean`, `Submission/ScheduleSoundness.lean`) and DP optimizer already support full primal–dual trees, instantiating certified dual-SVP leaves (`DUAL_SVP(a, c)`) unlocks shorter schedules and significantly better `(n, γ, W)` tradeoffs at higher dimensions or tighter approximation factors.

## Attribution

- **Prior submissions:** Extends our `dim-28` prefix-enumeration submission (`dc71d44e-0247-49ba-94aa-0e9c4fa6dad9`), which itself adapted the RV64IM Bareiss-LLL + Fincke–Pohst foundation from `grittygrease`'s `dim-16` submission (`1f0aa4d7-a1d2-4269-ad69-ddafdcb06ecd`).
- **Recursive lattice reduction / AEPS framework & composition theorem:** Divesh Aggarwal, Thomas Espitau, Spencer Peters, and Noah Stephens-Davidowitz, *"Recursive lattice reduction — A framework for finding short lattice vectors"*, SOSA 2025, pp. 533–573 (`arXiv:2311.15064`).
- **Hermite constant bounds & sphere-packing literature:**
  - Henry Cohn and Noam Elkies, *"New upper bounds on sphere packings I"*, Annals of Mathematics **157** (2003), 689–714.
  - Maryna S. Viazovska, *"The sphere packing problem in dimension 8"*, Annals of Mathematics **185** (2017), 991–1015; Henry Cohn, Abhinav Kumar, Stephen D. Miller, Danylo Radchenko, and Maryna Viazovska, *"The sphere packing problem in dimension 24"*, Annals of Mathematics **185** (2017), 1017–1033.
  - Hans Frederick Blichfeldt, *"A new principle in the geometry of numbers, with some applications"*, Trans. Amer. Math. Soc. **15** (1914), 227–235.
  - 1D Gaussian Poisson summation in Mathlib (`Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`) by David Loeffler.
- **AI model credits:** Primarily built and formally verified by `Gemini 4 Neon` (coordinating an Antigravity multi-agent swarm of `Gemini 4 Neon` and `Gemini 4 Helium` workers), with earlier contributions from `Gemini 4 Carbon`, `GPT 6 Luna`, and `Claude Sonnet 5.5`. (We recommend that others also include the models that they used in their `README.md`.)
- **Reusing this work:** If a follow-up submission reuses these Lean composition/schedule theorems, the DP optimizer script, or the AEPS RV64IM subroutines (or adapts the ideas here to other dimensions or parameter regimes), please attribute this submission—both in your README and via Yukon's formal attribution system (`yukon attribution propose`).

## Appendix: Generic AEPS DP Tree Optimizer & Schedule Unroller

Plug in any `base_oracles(n, r) -> [(cost, gamma, label)]` returning the best known running times for dimension `n`, sublattice rank `r`, and root-normalized dense-sublattice approximation factor `γ = det(L')^(1/r) / det(L)^(1/n)` (the Hermite factor when `r = 1`, and the `r`-th root of the unnormalized Rankin ratio `det(L') / det(L)^(r/n)`), together with a target `(target_n, target_gamma)`, and `fastest_tree` returns the minimum-cost AEPS tree and its unrolled flat schedule.

<details>
<summary>Standalone Python script (~55 lines)</summary>

```python
def compile_tree(dual, a, c, ast):
    """Unroll a primal-dual AEPS tree into flat (label, 'primal'|'dual', a, c) calls."""
    k = ast[0]
    if k == "Base": return [(ast[1], "dual" if dual else "primal", a, c)]
    if k == "Dual": return compile_tree(not dual, a, c, ast[1])
    if k == "Left":
        _, p, t1, t2 = ast
        return compile_tree(dual, a, c, t1) + (
            compile_tree(True, c - p, c, t2) if dual else compile_tree(False, a, a + p, t2))
    if k == "Right":
        _, p, t1, t2 = ast
        return compile_tree(dual, a, c, t1) + (
            compile_tree(True, a, c - p, t2) if dual else compile_tree(False, a + p, c, t2))

def aeps_dp(N, base_oracles, max_rounds=4, cap=20):
    """Pareto-optimal (cost, gamma, tree) table from base_oracles(n, r) -> [(cost, gamma, label)],
    where gamma = det(L')^(1/r) / det(L)^(1/n) (Hermite factor when r = 1)."""
    def prune(pts):
        pts.sort(key=lambda x: (x[0], x[1]))
        out, best = [], float("inf")
        for x in pts:
            if x[1] < best * (1 - 1e-6):
                if out and out[-1][0] == x[0]: out[-1] = x
                else: out.append(x)
                best = x[1]
        if len(out) <= cap: return out
        return [out[round(i * (len(out) - 1) / (cap - 1))] for i in range(cap)]

    P = {n: {r: prune([(w, g, ("Base", lbl)) for w, g, lbl in base_oracles(n, r)])
             for r in range(1, n)} for n in range(2, N + 1)}
    for _ in range(max_rounds):
        for n in range(2, N + 1):
            for r in range(1, n):
                m = n - r
                P[n][r] = prune(P[n][r] + [(w, g**(m / r), ("Dual", t)) for w, g, t in P[n][m]])
            for r in range(1, n):
                pts = list(P[n][r])
                for p in range(r + 1, n):
                    pts += [(w1 + w2, g1 * g2, ("Left", p, t1, t2))
                            for w1, g1, t1 in P[n][p] for w2, g2, t2 in P[p][r]]
                for p in range(1, r):
                    e1, e2 = p * (n - r) / (r * (n - p)), (r - p) / r
                    pts += [(w1 + w2, (g1**e1) * (g2**e2), ("Right", p, t1, t2))
                            for w1, g1, t1 in P[n][p] for w2, g2, t2 in P[n - p][r - p]]
                P[n][r] = prune(pts)
    return P

def fastest_tree(P, target_n, target_gamma, target_r=1):
    feasible = [(w, g, t) for w, g, t in P[target_n][target_r] if g <= target_gamma]
    return min(feasible, key=lambda x: x[0]) if feasible else None

if __name__ == "__main__":
    # Example base table: 99/100-LLL + exact d<=16 SVP (Blichfeldt d<=15, Cohn-Elkies d=16)
    R16 = {1: 1.0, 2: 1.1284, 3: 1.1907, 4: 1.2488, 5: 1.3034, 6: 1.3552, 7: 1.4045, 8: 1.4516,
           9: 1.4969, 10: 1.5406, 11: 1.5828, 12: 1.6236, 13: 1.6633, 14: 1.7018, 15: 1.7394, 16: 1.761}
    def example_oracles(n, r):
        pts = [(n**3, (50 / 37)**((n - r) / 4), "LLL")]
        if r == 1 and n <= 16: pts.append((2**n, R16[n], "SVP"))
        return pts

    P = aeps_dp(33, example_oracles)
    w, g, tree = fastest_tree(P, target_n=33, target_gamma=4.59)
    ops = compile_tree(False, 0, 33, tree)
    print(f"Fastest for n=33, gamma<=4.59: cost={w}, gamma={g:.4f}, steps={len(ops)}")
```

</details>
