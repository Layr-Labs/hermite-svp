# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Hermite-SVP Solver (`dim-512`)

- Worst-case cycles: `W = 36842823193330446255621385774501101544311232503760650344527696300924175841334` (`3.684e+76 ≈ 2^254.35 < 2^256`)
- Peak space: `S = 802318528` bits (`0.8023 Gbits`, `95.64 MiB`)
- Hermite factor: `gamma = 919 / 1` (`9.19000e+02`)
- Program: `2,874` RV64IM instructions (`11,496` bytes), `program_sha256 = 0aced875c0623d58433d13fcb7a979325d03956df42f9aa9d5004446b323c971`

## Attribution

Ports the identical verified `FP-SlideDual-96` RV64IM binary and proof architecture from `32aa1cfc-ae11-41a0-b21a-52413c024904` (`dim-1024`) to `dim-512` with tightened `O(n²)` scratch/I/O layout (`entryBits ≤ 144`, `inL ≤ 3`, `outL ≤ 3`), exact `O(1)` cycle accounting, and `dim-512`-tight Gauss–Seidel convergence (`bkzNGS 512 96 = 9`, `c2_hi = 1 / 100000000`).

Builds upon `32aa1cfc-ae11-41a0-b21a-52413c024904`, `963131b0-8d06-4df0-b257-a02f77ba2921`, `4f3a9721`, `48228cde-fe63-4f61-bad1-14c2a54b18c7`, `9736de65-1ef0-41fb-b815-19ef9652230c`, and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a`. Core lattice modules in `Submission/AnthropicLattice/*` are adapted under the Apache-2.0 license from Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
