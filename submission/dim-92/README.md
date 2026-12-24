# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-92`)

- **Certified `gamma`**: `3466129 / 1000000 = 3.466129`
- **Peak space `S`**: `54,806,080` bits (`54.81 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `15.1x` tighter `gamma` and `1,482x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
