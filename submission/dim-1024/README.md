# Certified RV64IM Fixed-Point 3-Level `SlideDual-128` Hermite-SVP Solver (`dim-1024`, `γ = 69,035 / 1`)

- **Certified `gamma`**: **`69,035 / 1`** (`-11.57%` / `-9,029` units tighter than `2b5e9ac9`'s `78,064 / 1`)
- **Worst-case cycles `W`**: `75135696975578843259064871580318644581270176856168536043467190352578943574894` (`2^255.38`)
- **Peak space `S`**: `2,542,216,544` bits (`2.542 Gbits`, `303.05 MiB`)
- **Binary**: Identical 3,691-instruction (`14,764`-byte) RV64IM artifact (`0ab7ed1ecdf5831d65162b37f59c0c42da1d4f53b3a60b042ce4c3d142bf8f5f`)

Upgrades `2b5e9ac9` (`Holindauer`) via a new clean-room degree-95 pure-integer Cohn–Elkies SOS certificate `Submission/BkzMath/CohnElkiesData128Tight.lean` (`γ₁₂₈ ≤ 1567341 / 100000 = 15.67341` vs. `16.16159`), strictly dominating `2b5e9ac9` with zero bytecode change.
