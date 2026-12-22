# Certified RV64IM Fixed-Point Dual-BKZ-46 Hermite-SVP Solver (`dim-832`)

- Worst-case cycles: `W = 1235796994000948217344538987990158242668693115268354729694783188410907993013` (`1.2358e+75 ≈ 2^249.450`; exact certified `cyDBKZMainFast 832 + 1`)
- Peak space: `S = 2038672864` bits (`2.0387 Gbits`, `243.03 MiB`)
- Hermite factor: `gamma = 37517214 / 1` (`3.75172e+07`)

## Attribution

Ports the accepted `dim-1024` Fixed-Point Dual-BKZ-46 RV64IM binary and proof stack (`699acc14-9d77-42cb-bceb-c83e7cc1cd0a`) to `dim-832` with track-tightened `n = 832`, `inputLimbs <= 4`, `outputLimbs <= 5`, `dbkzTours 832 = 19143`, `S = 2038672864` bits, `W = 1235796994000948217344538987990158242668693115268354729694783188410907993013`, and `gamma = 37517214 / 1`.

Builds on the compact fixed-point Cholesky Dual-BKZ architecture of accepted submissions `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Dual-BKZ-16) and `9736de65-1ef0-41fb-b815-19ef9652230c` (Dual-BKZ-32).

`Submission/AnthropicLattice/CohnElkiesCert46.lean` adapts the pure-integer SOS Cohn-Elkies certificate verifier and `d = 46` witness data from `4f3a9721` (bridged to `AnthropicLattice.CohnElkies.CohnElkiesWitness 46`, certifying `h_46 <= 2.5712216`).

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
