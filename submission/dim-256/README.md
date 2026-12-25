# Certified RV64IM Fixed-Point 3-Level `SlideDual-132` Hermite-SVP Solver (`dim-256`)

- Dimension `n = 256` (certified for all `1 <= k <= p <= 256`).
- Worst-case cycles `W = 9864161027928734182010478275655151017692303573299344597080786631226458624494` (`2^252.45`).
- Peak space `S = 189,354,848` bits (`189.35` Mbits, `22.57` MiB).
- Certified length multiplier `gamma = 16630 / 1000` (`16.630000`).
- Clean-room Degree-127 `d = 132` Cohn–Elkies SOS + 2-level Sharp Reverse Minkowski (`c = 17/2`) + 3-level self-dual `SlideDual-132` (`21 -> 42 -> 84 -> 132`).
