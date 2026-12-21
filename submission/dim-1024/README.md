# Certified RV64IM Fixed-Point Dual-BKZ-16 Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 209000000000000000000000000000000` (`2.09e32`; exact certified `cyDBKZMainFast 1024 = 208,945,578,797,959,376,084,825,870,062,409`)
- Peak space: `S = 3140808480` bits (`374.41 MiB`)
- Hermite factor: `gamma = 34000000000000000 / 1 = 3.40e16`

## Attribution

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
