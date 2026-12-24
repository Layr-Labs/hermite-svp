# Certified RV64IM Fixed-Point 3-Level `SlideDual-128` Solver (`dim-384`)

- **Certified `gamma`**: `6875 / 100 = 68.750000`
- **Peak space `S`**: `367,756,640` bits (`367.76 Mbits`)
- **Worst-case cycles `W`**: `2.398e+76` (`2^253.73`)

Upgrades `dim-384` using our degree-95 `ce_128` (`γ₁₂₈ ≤ 15.67341`) `SlideDual-128` engine, improving over prior `#1 sean-regents` (`132.54` at `S = 461.3 Mbits`) by `1.93x` tighter `gamma` and `-20.5%` smaller space.
