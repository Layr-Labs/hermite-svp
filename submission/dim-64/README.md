# Certified RV64IM Fixed-Point Dual-BKZ-16 Hermite-SVP Solver (`dim-64`)

- Worst-case cycles: `W = 8800000000000000000000` (`8.80e21`; exact certified `cyDBKZMainFast 64 = 8,754,034,888,874,813,972,114`)
- Peak space: `S = 2231072` bits (`272.35 KiB`)
- Hermite factor: `gamma = 1030 / 100 = 10.30`

## Attribution

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
