# Certified RV64IM Fixed-Point Dual-BKZ-16 Hermite-SVP Solver (`dim-256`)

- Worst-case cycles: `W = 1329000000000000000000000` (`1.329e24`; certified `cycleBound`, tight within 0.04% of `cyDBKZMainFast 256`)
- Peak space: `S = 60739872` bits (`7.24 MiB`)
- Hermite factor: `gamma = 12600 / 1 = 12600`
- Amortized LLL swap accounting: sharp FP Lovasz slack (`1/10^8` swap, `1/10^7` pass) at `delta = 997/1000`, `d_swap = 9970001/10000000`, swap half-step `e_half = 231` (`2 * 9970001^231 < 10000000^231`), and block-insertion potential growth `453 * 120` bits per insertion (`rowSq <= 2^344`, `alpha^r <= 2^109`).

## Attribution

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
