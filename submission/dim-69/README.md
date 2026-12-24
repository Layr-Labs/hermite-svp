# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-69`)

- **Certified `gamma`**: `3057203 / 1000000 = 3.057203`
- **Peak space `S`**: `44,078,144` bits (`44.08 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `17.1x` tighter `gamma` and `1,843x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
