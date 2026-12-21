# Certified RV64IM Fixed-Point Dual-BKZ-16 Hermite-SVP Solver (`dim-128`)

- Worst-case cycles: `W = 1441000000000000000000000` (`1.441e24`; exact certified `cyDBKZMainFast 128 = 1,440,104,993,861,280,648,141,870`)
- Peak space: `S = 9230624` bits (`1.10 MiB`)
- Hermite factor: `gamma = 11000 / 100 = 110`

## Attribution

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
