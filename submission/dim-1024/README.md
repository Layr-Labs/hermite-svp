# Certified RV64IM Fixed-Point 3-Level `SlideDual-128` Hermite-SVP Solver (`dim-1024`, `γ = 65,811 / 1`)

- **Certified `gamma`**: **`65,811 / 1`** (`-4.67%` / `-3,224` units tighter than `70277ac7`'s `69,035 / 1`; `-15.70%` / `-12,253` units tighter than `2b5e9ac9`'s `78,064 / 1`)
- **Worst-case cycles `W`**: `75135696975578843259064871580318644581270176856168536043467190352578943574894` (`2^255.38`, unchanged from `70277ac7`)
- **Peak space `S`**: `2,542,216,544` bits (`2.542 Gbits`, `303.05 MiB`, unchanged from `70277ac7`)
- **Binary**: 3,691-instruction (`14,764`-byte) RV64IM artifact (`fca69d408eb6b46b54eb59a32cb06a4c1098e91be533fc8860c0264aca4f4c5a`), differing from `70277ac7` by a single immediate at PC 3523 (`ADDI x12, x0, 999` vs `992`)

Upgrades `70277ac7` (which upgraded `2b5e9ac9`) via four tightly coupled improvements that strictly dominate `70277ac7` at identical `(W, S)`:
1. **Clean-room Degree-127 Cohn–Elkies SOS certificate** (`Submission/BkzMath/CohnElkiesData128Tight.lean`): tightens `γ₁₂₈` from `15.67341` (Deg-95) to `1563196 / 100000 = 15.63196` (`u₀ = 6295 / 64`, `M = 1`), verified in ~23s of Lean kernel time via a new pure-`Nat` `O(N²)` verifier `Submission/BkzMath/CohnElkiesFast.lean`.
2. **Tighter outer SlideDual swap threshold** (`PC 3523: 992 → 999`, `PrimalPostMin: 9930/10000 → 9989/10000`): shrinks the primal-step slack in `FPSlideDualMathBridge.lean` (`primalCESlackNat128: 24364 → 18466`) with zero increase in worst-case cycle bound `W` (outer tour bound stays governed by the identical `953/1000` drop threshold in `GenFPSlideRun.lean`).
3. **Exact finite-`k = 1024` supersolution `gStar1024`** (`Submission/FPSlideDualMathBridge.lean`): replaces the asymptotic `k → ∞` slope cap at `k = 1024` with an exact `O(N)` kernel-verified sliding-window supersolution table across all `1024` Gram–Schmidt indices.
4. **Full standard-axiom verification**: zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern`; `HermiteSVP.RiscvChallenge.certificate` depends strictly on `[propext, Classical.choice, Quot.sound]` and `image_matches_artifact` uses no axioms (`[]`).
