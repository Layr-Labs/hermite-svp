# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-73`)

- **Certified `gamma`**: `3133341 / 1000000 = 3.133341`
- **Peak space `S`**: `45,732,288` bits (`45.73 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `16.7x` tighter `gamma` and `1,776x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
