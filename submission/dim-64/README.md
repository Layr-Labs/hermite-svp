# Certified RV64IM Compact 320-bit Fixed-Point `FP-AEPS25` Solver (`dim-64`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-64` (`1 <= k <= p <= 64`) fusing our **Compact 320-bit Fixed-Point Cholesky LLL + Primal/Dual Enumeration Engine** with **Primal/Dual AEPS25 Recursive Schedules (`Qmax = 18`)**:

- **Certified length multiplier (`gamma`)**: `1005 / 100 = 10.05`
- **Peak space (`S`)**: `2,126,656` bits (`2.127 Mbits`, `259.6 KiB`)
- **Worst-case cycles (`W`)**: `12,380,065,490,431,531,672` (`~1.238e19`, `2^63.42`)

## Key Improvements & Provenance

1. **FP-AEPS25 Architecture (Compact 320-bit Fixed-Point Cholesky + Primal/Dual AEPS25 Schedules)**: Tightens fixed-point Cholesky precision to `FP_P = 320` (`FP_P_WORDS = 5`, `FP_L_B = 2`, `FP_L_BTMP = 4`, `FP_L_MU = 6`, `FP_L_W = 11`, `FP_MAX_Q = 18`), cutting peak memory to `2,126,656` bits while driving `Qmax = 18` primal and dual projected-block reductions via a 4-ops-per-word read-only schedule table (`756` 64-bit words = `6,048` bytes for all `k = 41..64`, `2,875` total ops across the prefix, max `591` ops at `k = 64`).
2. **Monotone Prefix-Determinant AEPS25 Soundness (`Submission/MonotoneAepsSoundness.lean`)**: Proves that full-basis `50/37`-LLL restoration after each primal or dual `[a, c)` block step preserves non-increasing prefix Gram determinants `bD(R', m) <= bD(R, m)` outside `(a, c)` while certifying exact `d = 2..18` primal and dual Hermite bounds (`ExactHermite` `d = 2..4`, `CohnElkiesData8` `d = 8`, Nina Zubrilina's `arXiv:2610.35830` polynomials `ZubrilinaDataA`/`ZubrilinaDataB` `d = 5..7, 9..16`, and Cohn–Elkies polynomials `CohnElkiesData1718` `d = 17..18`).
3. **Tight Pure-LLL Chernoff Enumeration Bounds (`c = 7`)**: Every `[a, c)` block (`2 <= c - a <= 18`) runs 128-bit Fincke–Pohst enumeration directly on a `50/37`-LLL basis under verified `c = 7` Chernoff node caps (`nodeCapLLL 18 = 54,487,053,617`) and tour-independent `M_sq_0 = 2^178` LLL swap bounds, keeping total worst-case work at `2^63.42` cycles.
4. **Credits**: Builds on Noah Stephens-Davidowitz's AEPS25 DP-tree formalization (`a1ff099e`, `2ef94ddd`), Nina Zubrilina's sphere-packing bounds (`arXiv:2610.35830`), `benbuschmann`'s RV64IM fixed-point/dual-BKZ infrastructure (`c8a658ef`), and our prior fixed-point SlideDual / Cohn–Elkies / FP-AEPS25 milestones (`379aa095`, `12e15109`, `8898320d`, `e23f9463`).
