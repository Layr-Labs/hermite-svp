# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-75`)

- **Certified `gamma`**: `3169933 / 1000000 = 3.169933`
- **Peak space `S`**: `46,592,768` bits (`46.59 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `16.5x` tighter `gamma` and `1,744x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
