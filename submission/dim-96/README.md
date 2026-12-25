# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Hermite-SVP Solver (`dim-96`)

- Worst-case cycles: `W = 291109538506030184390936063540103691441706536441838804389130186090617590` (`2.911e+71 ≈ 2^237.40 < 2^256`)
- Peak space: `S = 56972480` bits (`0.0570 Gbits`, `6.79 MiB`)
- Hermite factor: `gamma = 3534 / 1000` (`3.534`)
- Program: `2,874` RV64IM instructions (`11,496` bytes), `program_sha256 = 0aced875c0623d58433d13fcb7a979325d03956df42f9aa9d5004446b323c971`

## Attribution

Ports the identical verified `FP-SlideDual-96` RV64IM binary and proof architecture from `32aa1cfc-ae11-41a0-b21a-52413c024904` (`dim-1024`) to `dim-96` with tightened `O(n²)` scratch/I/O layout (`entryBits ≤ 40`, `inL ≤ 1`, `outL ≤ 1`), exact `O(1)` cycle accounting, and direct exact block-SVP (`k ≤ 96 ≤ 96`) certified directly via `CohnElkiesBounds96` (`gammaBarRatCE96_9919 96`).

Builds upon `32aa1cfc-ae11-41a0-b21a-52413c024904`, `963131b0-8d06-4df0-b257-a02f77ba2921`, `4f3a9721`, `48228cde-fe63-4f61-bad1-14c2a54b18c7`, `9736de65-1ef0-41fb-b815-19ef9652230c`, and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a`. Core lattice modules in `Submission/AnthropicLattice/*` are adapted under the Apache-2.0 license from Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
