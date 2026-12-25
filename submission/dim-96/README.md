# Certified RV64IM Compact 448-bit Fixed-Point `FP-AEPS25` Solver (`dim-96`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-96` (`1 <= k <= p <= 96`) fusing our **Compact 448-bit Fixed-Point Cholesky LLL + Primal/Dual Enumeration Engine** with **Primal/Dual AEPS25 Recursive Schedules (`Qmax = 20`)**:

- **Certified length multiplier (`gamma`)**: `2780 / 100 = 27.80`
- **Peak space (`S`)**: `5,111,104` bits (`5.111 Mbits`, `623.9 KiB`)
- **Worst-case cycles (`W`)**: `4,667,714,901,546,313,875,066` (`~4.668e21`, `2^71.98`)

## Key Improvements & Provenance

1. **FP-AEPS25 Architecture (Compact 448-bit Fixed-Point Cholesky + Primal/Dual AEPS25 Schedules)**: Calibrates fixed-point Cholesky precision to `FP_P = 448` (`FP_P_WORDS = 7`, `FP_L_B = 2`, `FP_L_BTMP = 5`, `FP_L_MU = 8`, `FP_L_W = 14`, `FP_MAX_Q = 20`), keeping peak memory at `5,111,104` bits while driving `Qmax = 20` primal and dual projected-block reductions via a 4-ops-per-word read-only schedule table (`3,936` 64-bit words = `31,488` bytes with zero padding for all `k = 56..96`, `15,526` total ops across the prefix, max `2,244` ops at `k = 96`).
2. **Monotone Prefix-Determinant AEPS25 Soundness (`Submission/MonotoneAepsSoundness.lean`)**: Proves that full-basis `50/37`-LLL restoration after each primal or dual `[a, c)` block step preserves non-increasing prefix Gram determinants `bD(R', m) <= bD(R, m)` outside `(a, c)` while certifying exact `d = 2..20` primal and dual Hermite bounds (`ExactHermite` `d = 2..4`, `CohnElkiesData8` `d = 8`, Nina Zubrilina's `arXiv:2610.35830` polynomials `ZubrilinaDataA`/`ZubrilinaDataB` `d = 5..7, 9..16`, and Cohn–Elkies polynomials `CohnElkiesData1720` `d = 17..20`).
3. **Tight Pure-LLL Chernoff Enumeration Bounds (`c = 7`)**: Every `[a, c)` block (`2 <= c - a <= 20`) runs 128-bit Fincke–Pohst enumeration directly on a `50/37`-LLL basis under verified `c = 7` Chernoff node caps (`nodeCapLLL 20 = 6,420,537,243,620`) and tour-independent `M_sq_0 = 2^209` LLL swap bounds, keeping total worst-case work at `2^71.98` cycles.
4. **Credits**: Builds on Noah Stephens-Davidowitz's AEPS25 DP-tree formalization (`a1ff099e`, `2ef94ddd`), Nina Zubrilina's sphere-packing bounds (`arXiv:2610.35830`), `benbuschmann`'s RV64IM fixed-point/dual-BKZ infrastructure (`c8a658ef`), and our prior fixed-point SlideDual / Cohn–Elkies / FP-AEPS25 milestones (`379aa095`, `12e15109`, `8898320d`, `e23f9463`, and `dim-64` `FP-AEPS25`).
