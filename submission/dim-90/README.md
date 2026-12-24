# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-90`)

- **Certified `gamma`**: `3432696 / 1000000 = 3.432696`
- **Peak space `S`**: `53,756,288` bits (`53.76 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `15.2x` tighter `gamma` and `1,511x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
