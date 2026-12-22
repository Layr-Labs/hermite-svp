# Certified RV64IM Fixed-Point Dual-BKZ-46 Hermite-SVP Solver (`dim-512`)

- Worst-case cycles: `W = 277605529649298848899174719199474224614221134956998306914005827969975611617` (`2.7761e74 ≈ 2^247.296`; exact certified `cyDBKZMainFast 512 + 1`)
- Peak space: `S = 763672032` bits (`0.7637 Gbits`, `91.04 MiB`)
- Hermite factor: `gamma = 45446 / 1` (`4.5446e4`)

## Attribution

Ports the accepted `dim-1024` Fixed-Point Dual-BKZ-46 RV64IM binary and proof stack (`699acc14-9d77-42cb-bceb-c83e7cc1cd0a`) to `dim-512` with track-tightened `n = 512`, `inputLimbs <= 3`, `outputLimbs <= 3`, `dbkzTours 512 = 7250`, `S = 763672032` bits, `W = 277605529649298848899174719199474224614221134956998306914005827969975611617`, and `gamma = 45446 / 1`.

Builds on the compact fixed-point Cholesky Dual-BKZ architecture of accepted submissions `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Dual-BKZ-16) and `9736de65-1ef0-41fb-b815-19ef9652230c` (Dual-BKZ-32).

`Submission/AnthropicLattice/CohnElkiesCert46.lean` adapts the pure-integer SOS Cohn-Elkies certificate verifier and `d = 46` witness data from `4f3a9721` (bridged to `AnthropicLattice.CohnElkies.CohnElkiesWitness 46`, certifying `h_46 <= 2.5712216`).

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
