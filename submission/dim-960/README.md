# Certified RV64IM Fixed-Point Dual-BKZ-46 Hermite-SVP Solver (`dim-960`)

- Worst-case cycles: `W = 1913113920669935508573178691621613597681478588596053362515706519805630932437` (`1.9131e+75 ≈ 2^250.081`; exact certified `cyDBKZMainFast 960 + 1`)
- Peak space: `S = 2767904224` bits (`2.7679 Gbits`, `329.96 MiB`)
- Hermite factor: `gamma = 550742454 / 1` (`5.50742e+08`)

## Attribution

Ports the accepted `dim-1024` Fixed-Point Dual-BKZ-46 RV64IM binary and proof stack (`699acc14-9d77-42cb-bceb-c83e7cc1cd0a`) to `dim-960` with track-tightened `n = 960`, `inputLimbs <= 5`, `outputLimbs <= 5`, `dbkzTours 960 = 25487`, `S = 2767904224` bits, `W = 1913113920669935508573178691621613597681478588596053362515706519805630932437`, and `gamma = 550742454 / 1`.

Builds on the compact fixed-point Cholesky Dual-BKZ architecture of accepted submissions `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Dual-BKZ-16) and `9736de65-1ef0-41fb-b815-19ef9652230c` (Dual-BKZ-32).

`Submission/AnthropicLattice/CohnElkiesCert46.lean` adapts the pure-integer SOS Cohn-Elkies certificate verifier and `d = 46` witness data from `4f3a9721` (bridged to `AnthropicLattice.CohnElkies.CohnElkiesWitness 46`, certifying `h_46 <= 2.5712216`).

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
