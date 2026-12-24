# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-76`)

- **Certified `gamma`**: `3188859 / 1000000 = 3.188859`
- **Peak space `S`**: `47,031,360` bits (`47.03 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `16.4x` tighter `gamma` and `1,727x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
