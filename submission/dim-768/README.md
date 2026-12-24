# Certified RV64IM Fixed-Point 3-Level `SlideDual-128` Solver (`dim-768`)

- **Certified `gamma`**: `4312 / 1 = 4312.000000`
- **Peak space `S`**: `1,413,195,104` bits (`1413.20 Mbits`)
- **Worst-case cycles `W`**: `5.467e+76` (`2^254.92`)

Upgrades `dim-768` using our degree-95 `ce_128` (`γ₁₂₈ ≤ 15.67341`) `SlideDual-128` engine, improving over prior `#1 benbuschmann` (`14,761` at `S = 1.089 Gbits`) by `3.42x` tighter `gamma` (reclaiming `#1` on `dim-768`).
