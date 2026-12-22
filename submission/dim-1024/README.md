# Certified RV64IM Fixed-Point 2-Level `SlideDual-104` Hermite-SVP Solver (`dim-1024`)

- Worst-case cycles: `W = 38357931467439323004822433523445666466826032608914254113836311756642931965286` (`3.8358e76 ≈ 2^254.41 < 2^256`)
- Peak space: `S = 3240906976` bits (`3.2409 Gbits`, `386.35 MiB`)
- Hermite factor: `gamma = 416978 / 1` (`4.16978e5`)
- Program: `3,523` RV64IM instructions (`14,092` bytes), `program_sha256 = aadd896c659b2aaa5f31e51e76a382adb764b6a0753f63f3d972d96d0eeb55ea`

## Architecture

Upgrades our compact fixed-point Cholesky two-level self-dual `SlideDual` / `DualSlide` solver from block size `β = 96` (`30 → 60 → 96`) to **`β = 104`** (`32 → 64 → 104`), cutting the certified Hermite factor on `dim-1024` nearly in half (`814,374 → 416,978`, a `1.953×` tightening) while ALSO cutting worst-case cycles by `2.05×` (`2^255.44 → 2^254.41`) at virtually unchanged compact space (`3.2409 Gbits`):

1. **Fast Top-Word `int128` Fincke–Pohst Enumeration (`fp_enum_block128`, `2 ≤ q ≤ 104`)**: Replaces full `94`-limb multi-word division at every enumeration node with a formally verified 4-case top-limb normalization (`en128_iv_fast`), reducing worst-case per-node cost `26×` (`112.8M → 4.34M` cycles at `q = 104`), while widening enumeration coordinates (`xArr`, `bestX`, `uArr128`, `fp_euclid_primal_128`) to signed `int128` (`2` words) to accommodate `|x_0| < 2^67` cleanly.
2. **O(1) Box-Propagated Farkas LP & ≤16-Leaf Cut-Tree Certificates (`32 → 64 → 104`)**: Exploits iterative box propagation across `SlideDual` / `DualSlide` block-cleanliness constraints to prove tight Level-1 (`nodeCap32 ≈ 2^124.12`) and Level-2 (`nodeCap64 ≈ 2^212.37`) Chernoff-theta tree node caps with zero-cut bundles up to `s = 99` and compact ≤16-leaf binary cut trees for `s = 100..104`.
3. **Certified Cohn–Elkies Dimension `1..106` SOS Witnesses**: Extends the formal Cohn–Elkies linear-programming bounds from `d = 96` to `d = 106` (`h_104 = 3.68190`), paired with uniform `992/1000` cleanliness (`CleanFP 9919 10000`), Tail-Trim, `SD_TOURS1 = 3,600` Stage-A tours (`β₁ = 32`), and `SD_TOURS2 = 260` Stage-B tours (`β₂ = 104`).

Verified end-to-end in Lean 4 with zero `sorry`, zero `native_decide`, `leanchecker RiscvMain` clean, and standard axioms `[propext, Classical.choice, Quot.sound]` (`image_matches_artifact` uses `[]`).

## Attribution

Builds directly upon:
- `32aa1cfc-ae11-41a0-b21a-52413c024904` (`FP-SlideDual-96`, `dim-1024`), `48228cde-fe63-4f61-bad1-14c2a54b18c7` (`grittygrease`, Fixed-Point Cholesky Dual-BKZ-16), `9736de65-1ef0-41fb-b815-19ef9652230c` (Fixed-Point Dual-BKZ-32), and `699acc14-9d77-42cb-bceb-c83e7cc1cd0a` (Fixed-Point Dual-BKZ-46) for the `P = 4096`-bit word-aligned Cholesky LLL, dual perturbation identity, and fixed-point `SlideDual` RV64IM architecture.
- `4f3a9721` and `963131b0-8d06-4df0-b257-a02f77ba2921` (`SlideDual` / `BKZ-90`) for the Cohn–Elkies dimension `1..96` SOS verifier and witnesses, Chernoff-theta enumeration tree bounding, Gauss–Seidel progressive two-stage primal BKZ convergence analysis, and two-level `SlideDual` cut-tree LP barrier methodology.
- `Submission/AnthropicLattice/*` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
