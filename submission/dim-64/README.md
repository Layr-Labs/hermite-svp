# Certified RV64IM Fixed-Point 2-Level `SlideDual-64` + Degree-69 Cohn–Elkies (`dim-64`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-64` (`1 <= k <= p <= 64`) achieving:

- **Certified length multiplier (`gamma`)**: `2933649 / 1000000 = 2.933649`
- **Peak space (`S`)**: `3,968,480` bits (`3.97 Mbits`, `484.4 KiB`)
- **Worst-case cycles (`W`)**: `579,713,336,855,731,301,973,422,911,131,614,825,246` (`~5.797e38`, `~2^128.78`)

## Key Improvements & Provenance

1. **Clean-Room Degree-69 Cohn–Elkies `d = 64` SOS Certificate**: Replaces the degree-67 certificate (`gNum = 860328`) with a clean-room degree-69 (`K = 69`) Cohn–Elkies pure-integer SOS certificate synthesized via two-stage Chebyshev-center LP + 120-digit Aberth–Ehrlich root splitting (`Submission/BkzMath/CohnElkiesData6.lean`), certifying `gamma_64 <= 860207 / 100000 = 8.60207` (`sqrt = 2.932929`). Combined with the `1000000/999509` direct-step slack at `38 < k <= 64`, this yields `sqrt((1000000/999509) * 8.60207) = 2.9336489... <= 2933649 / 1000000` with zero RV64IM bytecode change (`W` and `S` preserved identically).
2. **Compact 384-bit Fixed-Point Cholesky 2-Level `SlideDual` (`19 -> 38 -> 64`)** *(building on `sean-regents` `379aa095-1139-4c36-b4df-c8cb91eff402` and `benbuschmann` `c8a658ef-bbd5-4509-8699-68444e1ed39e`)*: Uses `FP_P = 384`, `FP_P_WORDS = 6`, `FP_L_B = 2`, `FP_L_BTMP = 5`, `FP_L_MU = 7`, `FP_L_W = 14`, split direct-step thresholds (`2046/2047` top-level `q > 38` vs `2031/2047` recursive `q <= 38`), `c = 7` pure-LLL Chernoff certificates, and relative sublattice-volume fuel bounds (`sdFuel1_64 = 40960`, `sdFuel3_L1 = 122880`, `sdFuel3_L2 = 39520`).
