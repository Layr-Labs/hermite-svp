# Certified RV64IM Fixed-Point 3-Level `SlideDual-128` Solver (`dim-192`)

- **Certified `gamma`**: `9137 / 1000 = 9.137000`
- **Peak space `S`**: `123,446,624` bits (`123.45 Mbits`)
- **Worst-case cycles `W`**: `8.633e+75` (`2^252.25`)

Upgrades `dim-192` using our degree-95 `ce_128` (`γ₁₂₈ ≤ 15.67341`) `SlideDual-128` engine, improving over prior `#1 sean-regents` (`12.32` at `S = 142.8 Mbits`) by `-25.8%` tighter `gamma` and `-14.0%` smaller space.
