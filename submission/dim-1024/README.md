# `dim-1024`: Deterministic Primal BKZ-43 (`T = 74904`, Blichfeldt 1914 + Chernoff–Gaussian Bound) on RV64IM

Formally verified deterministic **Primal-Only Terminating BKZ-43** (`β = 43`, `T = 74904` tours) coupled with a widened **544-bit exact integer LLL** (`δ = 99/100`, `α = 50/37`) subroutine on RV64IM for track `dim-1024` (`1 ≤ k ≤ p ≤ 1024`).

## Certified Claim (`claim.json`)

- **`n`**: `1024`
- **`W`** (worst-case cycles): `12021935321623062392206986714229962522041581215226750303951022967211061770331` (`≈ 1.202 × 10^76 < 2^256`)
- **`S`** (peak space in bits): `2386118434568` (`≈ 298.26 GiB < 2^60`)
- **`gamma`**: `8361030641 / 1` (`≈ 8.361 × 10^9`, **3.32 × 10^23×** lower than Strong LLL's `2.780 × 10^33` and **8.17×** lower than BKZ-37, while also cutting `W` by **32.5%** vs. BKZ-37)
- **Program (`programs.json`)**: `5,398` RV64IM words (`21,592` bytes, zero static data)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact`: `[propext, Quot.sound]`)
