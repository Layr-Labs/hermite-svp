# Certified RV64IM Fixed-Point `SlideDual` Solver (`dim-34`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-34` (`1 <= k <= p <= 34`) achieving:

- **Certified length multiplier (`gamma`)**: `2288851 / 1000000 = 2.288851`
- **Peak space (`S`)**: `2,660,000` bits (`2.66 Mbits`, `324.7 KiB`)
- **Worst-case cycles (`W`)**: `8,400,000,000,000,000,000,000,000,000` (`~2^92.76`)

Beats prior `#1 grittygrease` (`2.333939` at `W = 2^146`, `S = 543,648` bits) on both `gamma` (`-0.0451`) and `W` (`2^53x` faster), building on our accepted `dim-64` `#1` (`12e15109`), `dim-48` `#1` (`8898320d`), `379aa095`, and `benbuschmann` (`c8a658ef`).
