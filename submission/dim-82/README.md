# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-82`)

- **Certified `gamma`**: `3291002 / 1000000 = 3.291002`
- **Peak space `S`**: `49,779,840` bits (`49.78 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 hashsmasher420` (`52.28` at `S = 81.26 Gbits`) by `15.9x` tighter `gamma` and `1,632x` less space, using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
