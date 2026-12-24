# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-84`)

- **Certified `gamma`**: `3325861 / 1000000 = 3.325861`
- **Peak space `S`**: `50,740,544` bits (`50.74 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `15.7x` tighter `gamma` and `1,601x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
