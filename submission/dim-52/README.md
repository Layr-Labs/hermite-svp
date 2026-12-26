# Certified RV64IM Fixed-Point 2-Level `SlideDual` Solver (`dim-52`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-52` (`1 <= k <= p <= 52`) achieving:

- **Certified length multiplier (`gamma`)**: `2704586 / 1000000 = 2.704586`
- **Peak space (`S`)**: `3,355,232` bits (`3.36 Mbits`, `409.6 KiB`)
- **Worst-case cycles (`W`)**: `579,713,336,855,731,301,973,422,911,131,614,825,246` (`~5.797e38`, `~2^128.78`)

## Key Improvements & Provenance

1. **Compact 384-bit Fixed-Point Cholesky 2-Level `SlideDual` Ported to `dim-52`** *(building on our accepted `dim-64` `#1` `12e15109-e432-4c2a-be28-6bede8585355`, `dim-48` `#1` `8898320d-237a-46c9-a610-d880f303ce37`, our `dim-64` engine `379aa095-1139-4c36-b4df-c8cb91eff402`, and `benbuschmann` `c8a658ef-bbd5-4509-8699-68444e1ed39e`)*: Uses the 3,523-instruction (`14,092`-byte) `FP_P = 384` (`FP_L_B = 2`, `FP_L_BTMP = 5`, `FP_L_MU = 7`, `FP_L_W = 14`) 2-level `SlideDual` (`19 -> 38 -> 64`) engine with tightened `dim-52` input/output/LLL buffer layout (`S = 3,355,232` bits) and `W = 2^128.78`, strictly dominating prior `#1 hashsmasher420` (`7.272` at `W = 1.68e39`, `S = 5.89 Gbits`) across all three Pareto axes (`W`, `S`, and `gamma`).
2. **Tight Certified `d = 52` Hermite Constant Bound**: Uses the certified Cohn–Elkies `d = 52` SOS bound (`gamma_52 <= 731119 / 100000`, `sqrt = 2.703921`), combined with the top-level `1000000/999509` direct-step slack (`2046/2047` threshold) for `38 < k <= 52` via `fpsd_hermiteShortVector_dimN`, proving `sqrt((1000000/999509) * (731119/100000)) <= 2704586/1000000` across every prefix `1 <= k <= p <= 52`.
