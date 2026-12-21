# Certified RV64IM Fixed-Point Dual-BKZ-16 Hermite-SVP Solver (`dim-512`)

- Worst-case cycles: `W = 308000000000000000000000000000` (`3.08e29`; exact certified `cyDBKZMainFast 512 = 307,052,897,176,345,546,242,277,597,584`)
- Peak space: `S = 425460000` bits (`50.72 MiB`)
- Hermite factor: `gamma = 170000000 / 1 = 170000000`

## Attribution

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
