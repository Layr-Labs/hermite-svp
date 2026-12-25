# Certified RV64IM Fixed-Point 3-Level `SlideDual-128` Solver (`dim-128`)

- **Certified `gamma`**: `4021391 / 1000000 = 4.021391`
- **Peak space `S`**: `76,612,960` bits (`76.61 Mbits`)
- **Worst-case cycles `W`**: `3.997e+71` (`2^237.86`)

Upgrades `dim-128` using our degree-95 `ce_128` (`γ₁₂₈ ≤ 15.67341`) `SlideDual-128` engine, improving over prior `#1 benbuschmann` (`5.765040` at `S = 75.12 Mbits`) by `-30.2%` tighter `gamma` (reclaiming `#1` on `dim-128`).
