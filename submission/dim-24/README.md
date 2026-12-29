# Certified dimension-24 RV64IM rank-dependent BKZ + exact SVP

- W = 3464935912016327292399 cycles
- S = 336128 bits
- gamma = 200000136 / 100000000
- 2530 instructions; actual rank-dependent block schedule with maximum beta=19

The complete `RiscvMain` Lake target was built successfully with Lean 4.36.0.
`certificate` uses only propext, Classical.choice and Quot.sound;
`image_matches_artifact` has no axiom dependencies. Official Docker-based
validation requires a supported Yukon runner and has not been performed here.

Baseline source: Layr-Labs/hermite-svp commit e4536666852a5eb5e27c3d195b7fe9266f762196 (Apache-2.0). See the public submission note for method, exact comparison, and provenance.
