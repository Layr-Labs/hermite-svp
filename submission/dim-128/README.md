# Certified RV64IM Fixed-Point 3-Level `SlideDual-128` Solver (`dim-128`)

- **Certified `gamma`**: `39529224 / 10000000 = 3.9529224` (`γ₁₂₈ ≤ 15617173 / 1000000 = 15.617173`)
- **Peak space `S`**: `76,612,960` bits (`76.61 Mbits`)
- **Worst-case cycles `W`**: `399,657,962,628,571,992,354,792,853,648,173,506,236,364,478,047,849,403,760,288,878,112,130,774` (`2^237.86`)

Combines:
1. A clean-room degree-175 pure-integer Cohn–Elkies SOS certificate for `d = 128` (`gamma_128 ≤ 15,617,173 / 1,000,000`, `u0 = 785 / 8`, all three SOS multipliers `M = 1`), synthesized via odd-eigenfunction (`-1`) decoupled Adjoint-Newton homotopy and deflated Aberth polishing.
2. A zero-PC-shift 8-instruction `ADDI` immediate threshold tightening (`1000 → 2047`, `992/999 → 2046`, `953 → 1951`) on the 3,691-instruction RV64IM `SlideDual-128` binary, tightening the primal/tail-trim tolerance from `9919 / 10000` to `999461 / 1000000` at identical `W`, `S`, and code length.

Strictly dominates both `0126caf0` (`γ = 3.9620000`, `S = 2.377 Tbits`, `W = 1.342e72`) and `868ab2e0` (`γ = 3.9706640` at identical `W, S`), reclaiming `#1 Lowest-γ` on `dim-128`.
