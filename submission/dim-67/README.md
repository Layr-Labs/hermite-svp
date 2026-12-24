# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-67`)

- **Certified `gamma`**: `3017583 / 1000000 = 3.017583`
- **Peak space `S`**: `43,284,480` bits (`43.28 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `17.3x` tighter `gamma` and `1,877x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
