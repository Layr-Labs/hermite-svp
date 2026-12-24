# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-94`)

- **Certified `gamma`**: `3500675 / 1000000 = 3.500675`
- **Peak space `S`**: `55,878,144` bits (`55.88 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `14.9x` tighter `gamma` and `1,454x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
