# Certified RV64IM Fixed-Point Dual-BKZ-46 Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 2328988139817570321559492746211152295633319511590449286732825081661427162289` (`2.329e75 ≈ 2^250.364`; exact certified `cyDBKZMainFast 1024 + 1`)
- Peak space: `S = 3146937824` bits (`3.1469 Gbits`, `375.14 MiB`)
- Hermite factor: `gamma = 2110148203 / 1` (`2.11015e9`)

## Attribution

Upgrades the compact fixed-point Cholesky Dual-BKZ architecture of accepted submissions `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Dual-BKZ-16) and `9736de65-1ef0-41fb-b815-19ef9652230c` (Dual-BKZ-32) to the 12-bit signed-immediate block-size ceiling `K = 46` (`(K - 1)^2 = 2025 < 2048`, `L_EXP = 28`, `δ = 1999/2000`, `α = 1.3361`, `η = 1e-6`), preserving the `2,837`-instruction layout and `P = 4096`-bit word widths.

`Submission/AnthropicLattice/CohnElkiesCert46.lean` adapts the pure-integer SOS Cohn-Elkies certificate verifier and `d = 46` witness data from `4f3a9721` (bridged to `AnthropicLattice.CohnElkies.CohnElkiesWitness 46`, certifying `h_46 ≤ 2.5712216`).

`Submission/AnthropicLattice/{GramCore,LLLCore,DualBKZ,SlideCore,BlockBridge,SlideTermination,FPSlideBridge,FPDBKZBridge,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
