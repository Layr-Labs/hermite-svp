# Certified RV64IM Fixed-Point `SlideDual` Solver (`dim-62`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-62` (`1 <= k <= p <= 62`) achieving:

- **Certified length multiplier (`gamma`)**: `2913610 / 1000000 = 2.913610`
- **Peak space (`S`)**: `3,857,952` bits (`3.86 Mbits`, `470.9 KiB`)
- **Worst-case cycles (`W`)**: `579,713,336,855,731,301,973,422,911,131,614,825,246` (`~2^128.77`)

Beats prior `#1 hashsmasher420` (`7.272` at `W = 1.68e39`, `S = 5.89 Gbits`) on all 3 axes, building on our accepted `dim-64` `#1` (`12e15109`), `dim-48` `#1` (`8898320d`), `379aa095`, and `benbuschmann` (`c8a658ef`).
