# Certified RV64IM Fixed-Point Dual-BKZ-46 Hermite-SVP Solver (`dim-704`)

- Worst-case cycles: `W = 740806739343373362343557286512583127398592502666436119631715740478614841345` (`7.4081e+74 ≈ 2^248.712`; exact certified `cyDBKZMainFast 704 + 1`)
- Peak space: `S = 1463799264` bits (`1.4638 Gbits`, `174.50 MiB`)
- Hermite factor: `gamma = 2555793 / 1` (`2.55579e+06`)

## Attribution

Ports the accepted `dim-1024` Fixed-Point Dual-BKZ-46 RV64IM binary and proof stack (`699acc14-9d77-42cb-bceb-c83e7cc1cd0a`) to `dim-704` with track-tightened `n = 704`, `inputLimbs <= 4`, `outputLimbs <= 4`, `dbkzTours 704 = 13706`, `S = 1463799264` bits, `W = 740806739343373362343557286512583127398592502666436119631715740478614841345`, and `gamma = 2555793 / 1`.

Builds on the compact fixed-point Cholesky Dual-BKZ architecture of accepted submissions `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Dual-BKZ-16) and `9736de65-1ef0-41fb-b815-19ef9652230c` (Dual-BKZ-32).

`Submission/AnthropicLattice/CohnElkiesCert46.lean` adapts the pure-integer SOS Cohn-Elkies certificate verifier and `d = 46` witness data from `4f3a9721` (bridged to `AnthropicLattice.CohnElkies.CohnElkiesWitness 46`, certifying `h_46 <= 2.5712216`).

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
