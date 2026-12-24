# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-70`)

- **Certified `gamma`**: `3075192 / 1000000 = 3.075192`
- **Peak space `S`**: `44,483,328` bits (`44.48 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `17.0x` tighter `gamma` and `1,826x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
