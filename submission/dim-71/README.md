# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-71`)

- **Certified `gamma`**: `3094697 / 1000000 = 3.094697`
- **Peak space `S`**: `44,894,080` bits (`44.89 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `16.9x` tighter `gamma` and `1,810x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
