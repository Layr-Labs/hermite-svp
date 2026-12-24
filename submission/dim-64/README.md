# Certified RV64IM Fixed-Point 2-Level `SlideDual-64` (`dim-64`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-64` (`1 <= k <= p <= 64`) achieving:

- **Certified length multiplier (`gamma`)**: `2933856 / 1000000 = 2.933856`
- **Peak space (`S`)**: `3,968,480` bits (`3.97 Mbits`, `484.4 KiB`)
- **Worst-case cycles (`W`)**: `579,713,336,855,731,301,973,422,911,131,614,825,246` (`~5.797e38`, `~2^128.78`)

## Key Improvements

1. **Compact 384-bit Fixed-Point Cholesky 2-Level `SlideDual` (`19 -> 38 -> 64`)**: Specializes the fixed-point widths to `FP_P = 384`, `FP_P_WORDS = 6`, `FP_L_B = 2`, `FP_L_BTMP = 5`, `FP_L_MU = 7`, `FP_L_W = 14`, cutting peak space from `26.89 Mbits` to `3.97 Mbits` (`6.78x` smaller) at the same machine image size (`14092` bytes).
2. **Tighter Split Direct-Step Thresholds**: Uses `2046/2047` at top-level `q > 38` and `2031/2047` (`397/400` LLL drop) on recursive `q <= 38`, with `c = 7` pure-LLL Chernoff certificates and tighter L2 secant cut trees (`nodeCapL2 = 466643920453032443379439421263334`).
3. **Degree-67 Cohn-Elkies `d = 64` SOS Certificate**: Certifies `gamma_64 <= 860328 / 100000 = 8.60328` in `Submission/BkzMath/CohnElkiesData6.lean`; combined with the `1000000/999509` direct-step slack at `38 < k <= 64` gives the checked bound `sqrt((1000000/999509) * 8.60328) = 2.9338552... <= 2933856 / 1000000`.
4. **Relative Sublattice-Volume Fuel Bound**: Uses `bD(R_init) m <= (50/37)^(m(k-m)) * bD(R) m` with `sdFuel1_64 = 40960`, `sdFuel3_L1 = 122880`, and `sdFuel3_L2 = 39520`.
