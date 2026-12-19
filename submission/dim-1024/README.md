# `dim-1024`: Deterministic Primal BKZ-37 (`T = 87384`, Blichfeldt 1914) on RV64IM

Formally verified deterministic **Primal-Only Terminating BKZ-37** (`β = 37`, `T = 87384` tours) coupled with a widened **544-bit exact integer LLL** (`δ = 99/100`, `α = 50/37`) subroutine on RV64IM for track `dim-1024` (`1 ≤ k ≤ p ≤ 1024`).

## Certified Claim (`claim.json`)

- **`n`**: `1024`
- **`W`** (worst-case cycles): `17811628557513678795533028488223869645250287870729826177701297363580579277595` (`≈ 1.781 × 10^76 < 2^256`)
- **`S`** (peak space in bits): `2383903376320` (`≈ 297.99 GiB < 2^60`)
- **`gamma`**: `68309276178 / 1` (`≈ 6.831 × 10^10`, **4.07 × 10^22×** lower than Strong LLL's `2.780 × 10^33` and **32.8%** lower than BKZ-36)
- **Program (`programs.json`)**: `5,398` RV64IM words (`21,592` bytes, zero static data)
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact`: `[propext, Quot.sound]`)
