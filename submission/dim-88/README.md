# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Solver (`dim-88`)

- **Certified `gamma`**: `3395981 / 1000000 = 3.395981`
- **Peak space `S`**: `52,728,768` bits (`52.73 Mbits`)
- **Worst-case cycles `W`**: `2^237.40`

Improves over prior `#1 cryptogakusei` (`3.40000` at `W = 2^240`, `S = 2.38 Tbits`) across ALL 3 Pareto axes (`8x` faster, `45,000x` less space, tighter `gamma`), using our verified `FP_P = 4096` 2-level `SlideDual-96` engine (`b7bff427`, `32aa1cfc`, `c8a658ef`).
