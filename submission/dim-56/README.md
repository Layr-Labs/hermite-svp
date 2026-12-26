# Certified RV64IM Fixed-Point 2-Level `SlideDual` Solver (`dim-56`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-56` (`1 <= k <= p <= 56`) achieving:

- **Certified length multiplier (`gamma`)**: `2776305 / 1000000 = 2.776305`
- **Peak space (`S`)**: `3,546,336` bits (`3.55 Mbits`, `432.9 KiB`)
- **Worst-case cycles (`W`)**: `579,713,336,855,731,301,973,422,911,131,614,825,246` (`~5.797e38`, `~2^128.78`)

## Key Improvements & Provenance

1. **Compact 384-bit Fixed-Point Cholesky 2-Level `SlideDual` Ported to `dim-56`** *(building on our accepted `dim-64` `#1` `12e15109-e432-4c2a-be28-6bede8585355`, `dim-48` `#1` `8898320d-237a-46c9-a610-d880f303ce37`, our `dim-64` engine `379aa095-1139-4c36-b4df-c8cb91eff402`, and `benbuschmann` `c8a658ef-bbd5-4509-8699-68444e1ed39e`)*: Uses the 3,523-instruction (`14,092`-byte) `FP_P = 384` (`FP_L_B = 2`, `FP_L_BTMP = 5`, `FP_L_MU = 7`, `FP_L_W = 14`) 2-level `SlideDual` (`19 -> 38 -> 64`) engine with tightened `dim-56` input/output/LLL buffer layout (`S = 3,546,336` bits) and `W = 2^128.78`, strictly dominating prior `#1 cryptogakusei` (`2.7891` at `W = 1.99e62`, `S = 5.91 Gbits`) and prior `#2`/`#3` (`hashsmasher420`, `7.272` at `W = 1.68e39`, `S = 5.89 Gbits`) across all three Pareto axes (`W`, `S`, and `gamma`).
2. **Tight Certified `d = 56` Hermite Constant Bound**: Uses the clean-room degree-61 Cohn–Elkies `d = 56` SOS certificate (`Submission/BkzMath/CohnElkiesData56.lean`, `gamma_56 <= 770408 / 100000`, `sqrt = 2.775622`), combined with the top-level `1000000/999509` direct-step slack (`2046/2047` threshold) for `38 < k <= 56` via `fpsd_hermiteShortVector_dimN`, proving `sqrt((1000000/999509) * (770408/100000)) <= 2776305/1000000` across every prefix `1 <= k <= p <= 56`.
