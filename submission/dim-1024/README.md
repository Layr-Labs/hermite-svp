# Certified RV64IM Fixed-Point 2-Level `SlideDual-96` Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 78576286633565060190851644383004713342524583307691243797245014602859031108662` (`7.858e76 ≈ 2^255.44 < 2^256`)
- Peak space: `S = 3236145344` bits (`3.2361 Gbits`, `385.78 MiB`)
- Hermite factor: `gamma = 814374 / 1` (`8.14374e5`)
- Program: `2,874` RV64IM instructions (`11,496` bytes), `program_sha256 = 0aced875c0623d58433d13fcb7a979325d03956df42f9aa9d5004446b323c971`

## Architecture

Fuses the compact word-aligned fixed-point Cholesky LLL/enumeration engine (`P = 4096` bits, `FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 65`, `FP_L_W = 94`, `delta = 1983/2000`, `alpha = 50/37`) with a two-level self-dual `SlideDual` / `DualSlide` recursive block-reduction coroutine (`30 → 60 → 96`, `99/100` cleanliness, Tail-Trim, `SD_TOURS1 = 4200` Stage-A tours of `β₁ = 30` followed by `SD_TOURS2 = 280` Stage-B tours of `β₂ = 96`), certified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]`.

## Attribution

Builds directly upon:
- `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Fixed-Point Cholesky Dual-BKZ-16), `9736de65-1ef0-41fb-b815-19ef9652230c` (Fixed-Point Dual-BKZ-32), and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a` (Fixed-Point Dual-BKZ-46) for the `P = 4096`-bit word-aligned Cholesky LLL and `<< 128` Fincke-Pohst RV64IM architecture.
- `4f3a9721` and `963131b0-8d06-4df0-b257-a02f77ba2921` (Wave-3 `SlideDual` / `BKZ-90`) for the Cohn–Elkies dimension-1..96 SOS witnesses (`h_96 = 3.51916`), Chernoff-theta enumeration tree bounding, Gauss-Seidel two-stage primal BKZ convergence analysis, and two-level `SlideDual` cut-tree LP barrier methodology.
- `Submission/AnthropicLattice/*` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
