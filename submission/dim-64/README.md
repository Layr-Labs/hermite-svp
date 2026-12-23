# Certified RV64IM Fixed-Point `SlideDual-64` (`dim-64`)

This submission certifies a 3,523-instruction deterministic RV64IM Hermite-SVP solver for `dim-64` (`1 <= k <= p <= 64`) achieving:

- **Certified length multiplier (`gamma`)**: `294835 / 100000 = 2.94835`
- **Peak space (`S`)**: `26,889,696` bits (`26.89 Mbits`, `3.21 MiB`)
- **Worst-case cycles (`W`)**: `7,324,843,139,017,030,837,564,403,765,999,687,834,578,839,883,140` (`~7.325e48`, `~2^162.33`)

## Key Improvements

1. **Tighter Degree-43 Cohn-Elkies `d = 64` SOS Certificate**: Synthesized and formally kernel-verified a degree-43 (`mP = 10, mQ = 11`) Cohn-Elkies sum-of-squares certificate in `Submission/BkzMath/CohnElkiesData6.lean` certifying `gamma_64 <= 868743 / 100000 = 8.68743` (`sqrt <= 2.947445`), improving over the previous `8.71374` (`2.951904`) bound.
2. **Tightened `1816/1817` Direct-Step Enumeration Threshold**: Raised the direct-step and tail-trim threshold immediates from `999/1000` to `1816/1817` (reducing the exact-SVP slack factor from `10000/9989` to `100000/99939`), yielding `sqrt((100000/99939) * 8.68743) = 2.948344... <= 294835 / 100000` with zero increase in instruction count or peak space.
3. **Compact Fixed-Point Cholesky + Level-1 `SlideDual` (`32 -> 64`)**: Eliminates exact Bareiss determinant tables (`~5.94 Gbits`) in favor of `P = 4096`-bit fixed-point Cholesky (`26.89 Mbits`, `221.0x` smaller) and exploits single-pass `rep = 0` top-level `SlideDual` (`32 -> 64`).
4. **Relative Sublattice-Volume Fuel Bound**: Replaces the absolute prefix-determinant bound `bD(R) m <= 2^(4480)` by the relative LLL bound `bD(R_init) m <= (50/37)^(m(k-m)) * bD(R) m` for any same-lattice basis `R`, cutting the certified fuel from `sdFuel1_64 = 6,227,200`, `sdFuel3_64 = 18,681,600` to `sdFuel1_64 = 617,472` and `sdFuel3_64 = 617,472` (the top-level `SlideDual` frame has `base = 0`, `stop = k`, so only the middle partition contributes `cut * (k - cut) <= 1024` to the volume exponent), and worst-case cycles from `2^170.58` to `2^162.33` at unchanged space and `gamma`.
