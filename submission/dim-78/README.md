# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-78`)

- **Certified `gamma`**: `3226376 / 1000000 = 3.226376`
- **Peak space `S`**: `47,925,248` bits (`47.93 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `16.2x` tighter `gamma` and `1,695x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
