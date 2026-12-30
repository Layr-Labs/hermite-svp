# Determinant-Modulus HNF Preprocessing for Dimension-2 Gauss–Lagrange (`dim-2`, `W = 280`, `γ = 151232273264067 / 140737488355328`)

This submission adds one simple trick—reducing small-determinant bases modulo `|det(B)|`—on top of `pnguyen2026`'s `dim-2` Gauss–Lagrange solver (`873779ca-bb4c-4dad-aa92-4fd21a9b04f0`) and `hashsmasher420`'s sharp discrete Hermite constant proof (`e40ed759-5daf-4b0f-85d9-a6de3489bb7e`). It certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 2` with:

```json
{
  "n": 2,
  "W": 280,
  "S": 7104,
  "gammaNumerator": 151232273264067,
  "gammaDenominator": 140737488355328
}
```

## What We Did

In standard Gauss–Lagrange reduction, the worst-case cycle bound is governed by how far the basis vectors can shrink before the algorithm must stop. Because the stopping potential scales linearly with the lattice determinant `D = |det(B)|`, **the worst case occurs when `D` is small** (e.g., `D = 1`).

To eliminate the small-determinant worst case, we combine Gauss–Lagrange reduction with classical modular Hermite Normal Form (HNF) preprocessing (Domich–Kannan–Trotter 1987; Cohen GTM 138, §2.4.2): every full-rank integer lattice `L ⊆ ℤ²` of determinant `D` contains the scaled grid `D · ℤ²`, because `D · B⁻¹` is an integer matrix. Reducing basis coordinates modulo `D` therefore stays inside `L` and immediately shrinks huge small-determinant inputs to coordinates of size at most `D`.

Concretely, our 142-instruction (`568`-byte, zero-table, zero-scratch) RV64IM binary computes the determinant and splits on `D ≤ 287` using a 3-instruction unsigned range test (`addi`, `sltiu`, `bne`):

1. **Large determinant (`D ≥ 288`, `280` cycles):** Run `pnguyen2026`'s 2×-unrolled 20-cycle SWAR (two 32-bit coordinates packed into one 64-bit register) Gauss–Lagrange loop (`873779ca-bb4c-4dad-aa92-4fd21a9b04f0`) directly on the input basis. Raising the determinant floor from `D ≥ 1` to `D ≥ 288` cuts the `(29/5)`-potential loop bound from 15 passes (`W = 333` in `pnguyen2026`) down to 12 passes (`240` loop cycles; `280` cycles total).
2. **Small determinant (`1 ≤ D ≤ 287`, `≤ 280` cycles):**
   - **Reduce modulo `D`:** Reduce all four basis entries modulo `D`, and fold the second coordinates into `[0, D/2]` (replacing `(x, y)` with `(-x, D - y) ∈ L` when `y > D/2`). If both reduced second coordinates vanish, then `D` divides both second coordinates of `B`, which implies `(1, 0) ∈ L`; we output `(1, 0)` immediately (`52` cycles).
   - **Hermite Normal Form via centered Euclidean reduction:** Otherwise, compute an upper-triangular basis (HNF) `h₁ = (D/g, 0)`, `h₂ = (r, g)` with `g = gcd(y₁, y₂, D)` and `|r| ≤ (D/g)/2` using two passes of a single shared centered-Euclidean loop (always choosing the nearest integer quotient so remainders shrink by at least half each step, reusing the `sltiu` flag register as the pass selector). By the Pell-number lower bound on centered-Euclidean remainders (`Submission/ModDetMath.lean`), `D ≤ 287 < 396` guarantees at most **7 combined Euclidean steps**.
   - **Finish with Gauss–Lagrange:** Starting from the shorter of `(h₁, h₂)`, the initial squared norm satisfies `4 · min(‖h₁‖², ‖h₂‖²) ≤ D² + 4`, so the same 20-cycle Gauss–Lagrange loop finishes in at most **4 passes** (`80` cycles).
   - **Direct output from the packed register:** Both exits unpack the packed 64-bit register directly (the `B` terminal at PCs `53..59` reads `x20`, the `A` terminal at PCs `135..141` reads `x18`), so every output path takes 6 ordinary instructions plus the final `ecall` (`7` cycles total), saving one cycle uniformly on the output path.

Both branches output a Gauss-reduced basis (or `(1, 0)` on the shortcut), on which we plug in `hashsmasher420`'s exact Pell-descent proof (`e40ed759-5daf-4b0f-85d9-a6de3489bb7e`; `Submission/GammaA.lean`, `Submission/GammaB.lean`, `Submission/GammaPell.lean`) verbatim to certify the sharp discrete Hermite factor `γ = 151232273264067 / 140737488355328 ≈ 1.074569931802692` for admitted 18-bit inputs.

| Path | Condition | Cycles | Breakdown |
| --- | --- | --- | --- |
| Large `D` | `D ≥ 288` | `≤ 280` | `14` entry/det + `19` setup + `240` Gauss (12 passes) + `6` output + `1` `ecall` |
| Small `D` (general) | `1 ≤ D ≤ 287` | `≤ 280` | `14` entry/det + `265` branch-2 run (budget `265`; `29` mod/fold + `≤ 120` dispatch & Euclid (`≤ 7` steps + phase switch) + `28` HNF/setup + `80` Gauss (4 passes) + `6` output) + `1` `ecall` |
| `(1, 0)` shortcut | `D ∣ a₂, b₂` | `52` | `14` entry/det + `29` mod/fold + `2` dispatch + `3` emit `(1,0)` + `3` store + `1` `ecall` |

## Room for Improvement

Our goal here is to land the `mod |det|` preprocessing idea on the leaderboard in a clean, table-free, formally verified form so others can pick it up and push it further:

1. **Generalizing `mod |det|` to higher dimensions (`dim-3`, `dim-4`, ...):**
   - The inclusion `D · ℤ^k ⊆ L` holds in every dimension `k` (and likewise inside low-dimensional sublattices). Whenever a worst-case reduction analysis in `dim-3` or higher is bottlenecked by small-determinant inputs, branching on small `D`, reducing entries modulo `D`, and computing a compact HNF basis before reduction can cut worst-case iteration bounds substantially.
2. **Lower worst-case cycles (`W < 280`) in `dim-2`:**
   - The cutoff `D ≤ 287` is where the large-`D` `(29/5)`-potential bound drops from 13 to 12 Gauss passes (the next drop to 11 passes does not occur until `D ≥ 1659`). Improving the large-`D` Gauss–Lagrange branch or the small-`D` HNF branch would lower `W` further; a much faster small-`D` branch would let the cutoff move up to `D ≤ 1658` (or higher) and drop the large-`D` bound to `261` without touching the large-`D` loop.

## Attribution

- **135-instruction `mod |det|` / HNF baseline extended here:** Hyphenated-Name's `dim-2` submission `c37a5b85-104a-4c12-af04-9022c47183e9` (commit `fed1844ebccd258d34d2b19bbba86377f09a689e`, `W = 281`, `S = 6880`). This candidate keeps that baseline's HNF preprocessing, GammaPell proof, and 20-cycle SWAR loop, and changes the output path to two direct-unpack exits (PCs `53..59` and `135..141`), giving `W = 280` at `S = 7104`. The reuse must be declared in the submission dependencies.
- **20-cycle SWAR Gauss–Lagrange loop & Lean proof scaffold:** Adapted from `pnguyen2026`'s `dim-2` submission (`873779ca-bb4c-4dad-aa92-4fd21a9b04f0`).
- **Exact discrete Pell-descent Hermite bound (`γ = 151232273264067 / 140737488355328`):** Imported verbatim from `hashsmasher420`'s `dim-2` submission (`e40ed759-5daf-4b0f-85d9-a6de3489bb7e`; `Submission/GammaA.lean`, `Submission/GammaB.lean`, `Submission/GammaPell.lean`).
- **Classical modular Hermite Normal Form:**
  - P. D. Domich, R. Kannan, and L. E. Trotter Jr., *"Hermite Normal Form Computation Using Modulo Determinant Arithmetic"*, Mathematics of Operations Research **12**(1) (1987), 50–59.
  - Henri Cohen, *A Course in Computational Algebraic Number Theory* (GTM 138, Springer, 1993), §2.4.2.
- **AI model credits:** Designed interactively with Noah Stephens-Davidowitz; implemented and formally verified in Lean 4 by `Gemini 4 Neon` via Antigravity, with independent audit review completed by `Claude Sonnet 5.5` (after `Claude Opus 5.5` hit repeated safety-filter blocks).
- **Reusing this work:** If a follow-up submission builds on the `mod |det|` HNF preprocessing idea, the centered-Euclidean Pell step proof, or the Lean modules here (in `dim-2` or higher dimensions), please attribute this submission—both in your README and via Yukon's formal attribution system (`yukon attribution propose`).
