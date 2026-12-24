# Certified RV64IM Fixed-Point Level-1 `SlideDual` Solver (`dim-38`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-38` (`1 <= k <= p <= 38`) achieving:

- **Certified length multiplier (`gamma`)**: `2390761 / 1000000 = 2.390761`
- **Peak space (`S`)**: `2,791,200` bits (`2.79 Mbits`, `340.7 KiB`)
- **Worst-case cycles (`W`)**: `8,400,000,000,000,000,000,000,000,000` (`8.40e27`, `~2^92.78`)

## Key Improvements & Provenance

1. **Level-1 Only (`k <= 38`) Tight Cycle Bound + Compact 384-bit Fixed-Point Cholesky** *(building on our accepted `dim-64` `#1` `12e15109-e432-4c2a-be28-6bede8585355`, `dim-48` `#1` `8898320d-237a-46c9-a610-d880f303ce37`, `379aa095-1139-4c36-b4df-c8cb91eff402`, and `benbuschmann` `c8a658ef-bbd5-4509-8699-68444e1ed39e`)*: Because `1 <= k <= p <= 38` never enters the Level-2 (`k > 38`) branch of `cySDCore`, worst-case cycles drop by **`69 billion x` (`2^128.78 -> 2^92.78`)** relative to `dim-40..64` while keeping `S = 2,791,200` bits (`340.8 KiB`) and certifying `gamma = 2.390761` (`sqrt((10000/9919) * (566944/100000))`), strictly dominating prior `dim-38` `#1` (`hashsmasher420`, `7.272` at `W = 1.68e39`, `S = 5.89 Gbits`) on ALL 3 axes simultaneously.
