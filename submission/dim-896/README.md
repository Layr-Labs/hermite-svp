# Certified RV64IM Fixed-Point Dual-BKZ-46 Hermite-SVP Solver (`dim-896`)

- Worst-case cycles: `W = 1549904080043769747143212082597736449388632049718876282844767030495127868161` (`1.5499e75 ≈ 2^249.776`; exact certified `cyDBKZMainFast 896 + 1`)
- Peak space: `S = 2361869792` bits (`2.3619 Gbits`, `281.56 MiB`)
- Hermite factor: `gamma = 143743302 / 1` (`1.43743e8`)

## Attribution

Ports the accepted `dim-1024` Fixed-Point Dual-BKZ-46 RV64IM binary and proof stack (`699acc14-9d77-42cb-bceb-c83e7cc1cd0a`) to `dim-896` with track-tightened `n = 896`, `inputLimbs <= 4`, `outputLimbs <= 5`, `dbkzTours 896 = 22202`, `S = 2361869792` bits, `W = 1549904080043769747143212082597736449388632049718876282844767030495127868161`, and `gamma = 143743302 / 1`.

Builds on the compact fixed-point Cholesky Dual-BKZ architecture of accepted submissions `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Dual-BKZ-16) and `9736de65-1ef0-41fb-b815-19ef9652230c` (Dual-BKZ-32).

`Submission/AnthropicLattice/CohnElkiesCert46.lean` adapts the pure-integer SOS Cohn-Elkies certificate verifier and `d = 46` witness data from `4f3a9721` (bridged to `AnthropicLattice.CohnElkies.CohnElkiesWitness 46`, certifying `h_46 <= 2.5712216`).

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
