# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-65`)

- **Certified `gamma`**: `2979119 / 1000000 = 2.979119`
- **Peak space `S`**: `42,513,088` bits (`42.51 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `17.5x` tighter `gamma` and `1,911x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
