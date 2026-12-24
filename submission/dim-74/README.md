# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-74`)

- **Certified `gamma`**: `3150895 / 1000000 = 3.150895`
- **Peak space `S`**: `46,159,744` bits (`46.16 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `16.6x` tighter `gamma` and `1,760x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
