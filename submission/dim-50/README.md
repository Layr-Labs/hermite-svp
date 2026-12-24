# Certified RV64IM Fixed-Point 2-Level `SlideDual` + Degree-65 Cohn–Elkies Solver (`dim-50`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-50` (`1 <= k <= p <= 50`) achieving:

- **Certified length multiplier (`gamma`)**: `2650381 / 1000000 = 2.650381`
- **Peak space (`S`)**: `3,264,672` bits (`3.26 Mbits`, `398.5 KiB`)
- **Worst-case cycles (`W`)**: `579,713,336,855,731,301,973,422,911,131,614,825,246` (`~5.797e38`, `~2^128.78`)

## Key Improvements & Provenance

1. **Compact 384-bit Fixed-Point Cholesky 2-Level `SlideDual` Ported to `dim-50`** *(building on our accepted `dim-64` `#1` `12e15109-e432-4c2a-be28-6bede8585355`, `dim-48` `#1` `8898320d-237a-46c9-a610-d880f303ce37`, `379aa095-1139-4c36-b4df-c8cb91eff402`, and `benbuschmann` `c8a658ef-bbd5-4509-8699-68444e1ed39e`)*: Strictly dominates prior `dim-50` `#1` (`cryptogakusei`, `2.6595` at `W = 2^205`, `S = 5.90 Gbits`) and prior `#2`/`#3` (`hashsmasher420`, `7.272` at `W = 2^130`, `S = 5.89 Gbits`) on ALL 3 axes simultaneously.
2. **Clean-Room Degree-65 Cohn–Elkies `d = 50` SOS Certificate (`Submission/BkzMath/CohnElkiesData50.lean`)**: Certifies `gamma_50 <= 702107 / 100000` (`sqrt = 2.649730`), combined with the top-level `1000000/999509` slack via `fpsd_hermiteShortVector_dimN` to prove `gamma <= 2650381/1000000`.
