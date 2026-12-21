# Certified RV64IM Fixed-Point Dual-BKZ-32 Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 74837380446592284252069477610281982890916948087` (`7.484e46 ≈ 2^155.712`; exact certified `cyDBKZMainFast 1024 + 1`)
- Peak space: `S = 3143517472` bits (`3.1435 Gbits`, `374.74 MiB`)
- Hermite factor: `gamma = 308231771644 / 1` (`3.0823e11`)

## Attribution

Upgrades the compact fixed-point Cholesky Dual-BKZ architecture of accepted submission `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Dual-BKZ-16) from block size `K = 16` (`L_EXP = 20`) to `K = 32` (`L_EXP = 28`, `η = 1e-6`), preserving the `2,837`-instruction layout and `P = 4096`-bit word widths.

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
