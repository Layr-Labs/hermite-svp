# Certified RV64IM Fixed-Point Dual-BKZ-46 Hermite-SVP Solver (`dim-640`)

- Worst-case cycles: `W = 552768804056457788265255384324840094640097208029418016736719553152936628761` (`5.5277e74 ≈ 2^248.290`; exact certified `cyDBKZMainFast 640 + 1`)
- Peak space: `S = 1185957344` bits (`1.1860 Gbits`, `141.38 MiB`)
- Hermite factor: `gamma = 667079 / 1` (`6.67079e5`)

## Attribution

Ports the accepted `dim-1024` Fixed-Point Dual-BKZ-46 RV64IM binary and proof stack (`699acc14-9d77-42cb-bceb-c83e7cc1cd0a`) to `dim-640` with track-tightened `n = 640`, `inputLimbs <= 3`, `outputLimbs <= 4`, `dbkzTours 640 = 11328`, `S = 1185957344` bits, `W = 552768804056457788265255384324840094640097208029418016736719553152936628761`, and `gamma = 667079 / 1`.

Builds on the compact fixed-point Cholesky Dual-BKZ architecture of accepted submissions `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Dual-BKZ-16) and `9736de65-1ef0-41fb-b815-19ef9652230c` (Dual-BKZ-32).

`Submission/AnthropicLattice/CohnElkiesCert46.lean` adapts the pure-integer SOS Cohn-Elkies certificate verifier and `d = 46` witness data from `4f3a9721` (bridged to `AnthropicLattice.CohnElkies.CohnElkiesWitness 46`, certifying `h_46 <= 2.5712216`).

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
