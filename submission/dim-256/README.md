# Certified RV64IM Fixed-Point Dual-BKZ-16 Hermite-SVP Solver (`dim-256`)

- Worst-case cycles: `W = 559000000000000000000000000` (`5.59e26`; exact certified `cyDBKZMainFast 256 = 558,603,980,482,360,869,373,889,994`)
- Peak space: `S = 60739872` bits (`7.24 MiB`)
- Hermite factor: `gamma = 12600 / 1 = 12600`

## Attribution

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
