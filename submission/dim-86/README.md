# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-86`)

- **Certified `gamma`**: `3361849 / 1000000 = 3.361849`
- **Peak space `S`**: `51,723,520` bits (`51.72 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `15.5x` tighter `gamma` and `1,571x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
