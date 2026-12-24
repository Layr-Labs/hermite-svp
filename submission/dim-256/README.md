# Certified RV64IM Fixed-Point 3-Level `SlideDual-128` Solver (`dim-256`)

- **Certified `gamma`**: `17701 / 1000 = 17.701000`
- **Peak space `S`**: `187,049,312` bits (`187.05 Mbits`)
- **Worst-case cycles `W`**: `1.375e+76` (`2^252.93`)

Upgrades `dim-256` using our degree-95 `ce_128` (`γ₁₂₈ ≤ 15.67341`) `SlideDual-128` engine, improving over prior `#1 espitau` (`18.63` at `S = 83.84 Mbits`) by `-5.0%` tighter `gamma` (reclaiming `#1` on `dim-256`).
