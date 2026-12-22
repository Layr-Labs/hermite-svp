# Certified RV64IM Fixed-Point Dual-BKZ-46 Hermite-SVP Solver (`dim-768`)

- Worst-case cycles: `W = 967349644489006828529200400379946609311229398576993667197606062295561459321` (`9.6735e74 ≈ 2^249.097`; exact certified `cyDBKZMainFast 768 + 1`)
- Peak space: `S = 1739281888` bits (`1.7393 Gbits`, `207.34 MiB`)
- Hermite factor: `gamma = 9792107 / 1` (`9.79211e6`)

## Attribution

Ports the accepted `dim-1024` Fixed-Point Dual-BKZ-46 RV64IM binary and proof stack (`699acc14-9d77-42cb-bceb-c83e7cc1cd0a`) to `dim-768` with track-tightened `n = 768`, `inputLimbs <= 4`, `outputLimbs <= 4`, `dbkzTours 768 = 16312`, `S = 1739281888` bits, `W = 967349644489006828529200400379946609311229398576993667197606062295561459321`, and `gamma = 9792107 / 1`.

Builds on the compact fixed-point Cholesky Dual-BKZ architecture of accepted submissions `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Dual-BKZ-16) and `9736de65-1ef0-41fb-b815-19ef9652230c` (Dual-BKZ-32).

`Submission/AnthropicLattice/CohnElkiesCert46.lean` adapts the pure-integer SOS Cohn-Elkies certificate verifier and `d = 46` witness data from `4f3a9721` (bridged to `AnthropicLattice.CohnElkies.CohnElkiesWitness 46`, certifying `h_46 <= 2.5712216`).

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
