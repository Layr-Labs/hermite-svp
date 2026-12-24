# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-66`)

- **Certified `gamma`**: `2999249 / 1000000 = 2.999249`
- **Peak space `S`**: `42,896,000` bits (`42.90 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `17.4x` tighter `gamma` and `1,894x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
