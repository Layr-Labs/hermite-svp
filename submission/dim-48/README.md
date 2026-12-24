# Certified RV64IM Compact 384-bit Fixed-Point `FP-AEPS25` Solver (`dim-48`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-48` (`1 <= k <= p <= 48`) fusing our **Compact 384-bit Fixed-Point Cholesky LLL + Primal/Dual Enumeration Engine** with **Primal/Dual AEPS25 Recursive Schedules (`Qmax = 16`)**:

- **Certified length multiplier (`gamma`)**: `560 / 100 = 5.60`
- **Peak space (`S`)**: `1,483,840` bits (`1.484 Mbits`, `181.1 KiB`)
- **Worst-case cycles (`W`)**: `2,099,578,079,257,772,135` (`~2.100e18`, `2^60.86`)

## Key Improvements & Provenance

1. **FP-AEPS25 Architecture (Compact 384-bit Fixed-Point Cholesky + Primal/Dual AEPS25 Schedules)**: Replaces the `L = 30`-limb exact Bareiss matrix workspace of prior AEPS25 solvers with our compact 384-bit fixed-point Cholesky engine (`FP_P = 384`, `FP_P_WORDS = 6`, `FP_L_B = 2`, `FP_L_BTMP = 5`, `FP_L_MU = 7`, `FP_L_W = 14`, `FP_MAX_Q = 16`), cutting peak memory to `1,483,840` bits while driving `Qmax = 16` primal and dual projected-block reductions via a 4-ops-per-word read-only schedule table (`328` 64-bit words = `2,624` bytes for all `k = 32..48`, max `334` ops at `k = 48`).
2. **Monotone Prefix-Determinant AEPS25 Soundness (`Submission/MonotoneAepsSoundness.lean`)**: Proves that full-basis `50/37`-LLL restoration after each primal or dual `[a, c)` block step preserves non-increasing prefix Gram determinants `bD(R', m) <= bD(R, m)` outside `(a, c)` while certifying exact `d = 2..16` primal and dual Hermite bounds (`ExactHermite` `d = 2..4`, `CohnElkiesData8` `d = 8`, and Nina Zubrilina's `arXiv:2610.35830` polynomials `ZubrilinaDataA`/`ZubrilinaDataB` `d = 5..7, 9..16`).
3. **Tight Pure-LLL Chernoff Enumeration Bounds (`c = 7`)**: Every `[a, c)` block (`2 <= c - a <= 16`) runs 128-bit Fincke–Pohst enumeration directly on a `50/37`-LLL basis under verified `c = 7` Chernoff node caps (`nodeCapLLL 16 = 844,413,374`) and tour-independent `M_sq_0 = 2^204` LLL swap bounds, keeping total worst-case work at `2^60.86` cycles.
4. **Credits**: Builds on Noah Stephens-Davidowitz's AEPS25 DP-tree formalization (`a1ff099e`, `2ef94ddd`), Nina Zubrilina's sphere-packing bounds (`arXiv:2610.35830`), `benbuschmann`'s RV64IM fixed-point/dual-BKZ infrastructure (`c8a658ef`), and our prior fixed-point SlideDual / Cohn–Elkies milestones (`379aa095`, `12e15109`, `8898320d`).
