# Certified RV64IM Fixed-Point `SlideDual` Solver (`dim-58`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-58` (`1 <= k <= p <= 58`) achieving:

- **Certified length multiplier (`gamma`)**: `2832204 / 1000000 = 2.832204`
- **Peak space (`S`)**: `3,646,880` bits (`3.65 Mbits`, `445.2 KiB`)
- **Worst-case cycles (`W`)**: `579,713,336,855,731,301,973,422,911,131,614,825,246` (`~2^128.77`)

Beats prior `#1 hashsmasher420` (`7.272` at `W = 1.68e39`, `S = 5.89 Gbits`) on all 3 axes, building on our accepted `dim-64` `#1` (`12e15109`), `dim-48` `#1` (`8898320d`), `379aa095`, and `benbuschmann` (`c8a658ef`).
