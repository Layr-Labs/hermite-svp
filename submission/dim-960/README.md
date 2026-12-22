# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Hermite-SVP Solver (`dim-960`)

- Worst-case cycles: `W = 73359603703534143074780237787571443530819857920351956325902647543214755276726` (`7.336e+76 ≈ 2^255.34 < 2^256`)
- Peak space: `S = 2848956608` bits (`2.8490 Gbits`, `339.62 MiB`)
- Hermite factor: `gamma = 348080 / 1` (`3.48080e+05`)
- Program: `2,874` RV64IM instructions (`11,496` bytes), `program_sha256 = 0aced875c0623d58433d13fcb7a979325d03956df42f9aa9d5004446b323c971`

## Attribution

Ports the identical verified `FP-SlideDual-96` RV64IM binary and proof architecture from `32aa1cfc-ae11-41a0-b21a-52413c024904` (`dim-1024`) to `dim-960` with tightened `O(n²)` scratch/I/O layout (`entryBits ≤ 256`, `inL ≤ 5`, `outL ≤ 5`), exact `O(1)` cycle accounting, and `dim-960`-tight Gauss–Seidel convergence (`bkzNGS 960 96 = 27`, `c2_hi = 1 / 37000`).

Builds upon `32aa1cfc-ae11-41a0-b21a-52413c024904`, `963131b0-8d06-4df0-b257-a02f77ba2921`, `4f3a9721`, `48228cde-fe63-4f61-bad1-14c2a54b18c7`, `9736de65-1ef0-41fb-b815-19ef9652230c`, and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a`. Core lattice modules in `Submission/AnthropicLattice/*` are adapted under the Apache-2.0 license from Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
