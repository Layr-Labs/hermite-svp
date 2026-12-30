# Certified 5-Level Fixed-Point `SlideDual-144` with Word-Aligned Local `FP192` Enumeration (`dim-768`, `gamma = 2234 / 1`, `W = 2^250.091`)

## Overview and Frontier Improvement

This submission upgrades our prior compact 5-level fixed-point alternating primal/dual slide-reduction solver (`5b791c77`, `SlideDual-144` on `dim-768`) by replacing its inner global 94-word (`2944`-bit) BigInt Fincke–Pohst enumeration loop with **word-aligned local `FP192` enumeration** (`FP_ENUM_P = 192` bits, `FP_ENUM_L_W = 8` words, `FP_ENUM_L_MU = 5` words) executed via a new 214-instruction RV64IM wrapper (`fp_enum_wrap_loc`, `idx 3828..4041`).

Because the outer Cholesky LLL factorization (`P = 2944` bits, `FP_L_W = 94`, `FP_L_MU = 48`) is untouched and only the active block's Gram–Schmidt entries are dynamically word-shifted (`sh_D` words so `2^192 <= dLoc 0 < 2^256`, clamping large entries at `2^352`) and packed into a single shared 437 KiB scratch buffer (`dlay.locSave`), the per-node enumeration cost `cyEn128Node 144` drops by **~23×** (`~4.3M -> 186,298` cycles). Across the full 5-level `SlideDual-144` tree, this cuts worst-case cycles **`W` by 24.6× (`4.619` bits)** — from `2^254.710` down to **`2^250.091`** — while increasing peak space by only `+0.5%` (`1500.85 -> 1504.44` Mbits), setting a new Pareto-frontier point on `dim-768` (the fastest certified cycle bound on the entire `dim-768` frontier for all `gamma <= 4312`, beating even the 2.38 Tbit exact-Bareiss submissions by `4.2+` bits in cycles and `3,465×` in RAM):

| Metric | Prior Compact `SlideDual-144` (`5b791c77`) | This Submission (`SlideDual-144` + Local `FP192`) | Improvement |
| :--- | ---: | ---: | ---: |
| Hermite factor `gamma` | `2234 / 1` | **`2234 / 1`** | Equal (`delta_0 = 1.010095`) |
| Worst-case cycles `W` | `2^254.710` (`4.7361e+76`) | **`2^250.091`** (`1.9272e+75`) | **24.6× faster (-4.62 bits)** |
| Per-node enum cost (`q = 144`) | `~4,300,000` cycles | **`186,298` cycles** | **23.1× faster** |
| Peak space `S` (bits) | `1,500,851,072` (`2^30.483`) | **`1,504,441,408`** (`2^30.487`, `179.34` MiB) | `+0.5%` (+437 KiB shared buffer) |
| Binary size (`RV64IM`) | `3,828` instrs (`15,312` bytes) | `4,042` instrs (`16,168` bytes) | +214 instrs (`fp_enum_wrap_loc`) |

Exact claimed parameters:
- `n = 768`
- `W = 1927234858747204933635377722740023855144942781670546814469992551665041763408` (`2^250.091`)
- `S = 1504441408` bits (`2^30.487` bits, `179.34` MiB)
- `gamma = 2234 / 1`
- `program_sha256 = 798eeb23f23fdb018e1d6e02f799c31a2dbcb97b1836c370bd136e8e24d96b2c`

## Algorithm and Mathematical Architecture

1. **Word-Aligned Local `FP192` Enumeration Wrapper (`fp_enum_wrap_loc`):**
   - Before invoking `fp_enum_block128` on a primal or dual block of runtime dimension `2 <= q <= 144`, `fp_enum_wrap_loc` (`Submission/GenFPEnumLocPack.lean`) finds the highest non-zero 64-bit word of `D(a)` (`topW`), sets the word shift `sh_D = topW - 3` so that `2^192 <= dLoc sh_D D a 0 < 2^256`, copies each `D(a + r) / 2^(64 * sh_D)` clamped at `2^352` into an 8-word (`FP_ENUM_L_W = 8`) local diagonal array `locD`, and right-shifts each `MU(a + i, a + j)` by `43` 64-bit words (`FP_P - FP_ENUM_P = 2944 - 192 = 64 * 43`) into a 5-word (`FP_ENUM_L_MU = 5`) local triangular array `locMu`.
   - `fp_enum_block128` (`Submission/GenFPEnum128Init.lean`, `GenFPEnum128Fresh.lean`, `GenFPEnum128Steps.lean`, `GenFPEnum128Clamp.lean`, `GenBiAddmul128Loc.lean`) runs entirely in `8`-word / `5`-word arithmetic inside `locEb`, and `fp_enum_wrap_loc` then unpacks `bestX` and restores `bestRem` in global coordinates.
   - `Submission/FPEnumLocMath.lean`, `Submission/FPEnumLocBridge.lean`, and `Submission/GenFPDirectStep.lean` formally bridge local `FP192` enumeration to the global `P = 2944`-bit `fpRho` objective: proving that any vector with `fpRho_loc < 2 * dLocClamp 0` (or `fpRho_glob < 2 * D a`) must vanish on all clamped coordinates (`dLoc >= 2^352`), that the local-vs-global `fpRho` discrepancy is bounded by `(4 / 10^8) * D a` (and `(1 / 10^9) * D a` on the upper direction), and that both primal and dual local DFS tails stay strictly within `FP_ENUM_L_W = 8` signed words (`dual_suffix_bounds_loc` in `Submission/FPSlideDualArith1024.lean`).
2. **Compact Fixed-Point Cholesky LLL (`P = 2944`) + 5-Level `SlideDual-144` Hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 144`):**
   - Outer LLL maintains the `P = 2944`-bit fixed-point Cholesky factorization (`FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 48`, `FP_L_W = 94`, `alpha <= 287/200`).
   - **Stage A (`beta_1 = 21`, `SD_TOURS1 = 4960`)** and **Stage B (`beta_2 = 144`, `SD_TOURS2 = 82`)** use the 5-level alternating primal/dual slide-reduction stack (`L1..L5`) certified by smooth `Fenchel-ADR` + exact shift reduction (`FPSlideDualCertsFenchel144_{L1..L5}.lean`) and the degree-127 Cohn–Elkies `d = 144` bound (`gamma_bar_144 <= 17.50424`), achieving `HermiteShortVector 2234 1` for every `1 <= k <= p <= 768`.

## Verification

All checks passed cleanly on Lean `v4.36.0`:
- `lake -f .yukon/dim-768/lakefile.toml build RiscvArtifact RiscvMain` -> succeeded (`19,051` jobs)
- `python3 .yukon/verify.py check-submission --track dim-768` -> passed (`program_sha256 = 798eeb23f23fdb018e1d6e02f799c31a2dbcb97b1836c370bd136e8e24d96b2c`)
- `#print axioms HermiteSVP.RiscvChallenge.certificate` -> `[propext, Classical.choice, Quot.sound]`
- `#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact` -> `[]` (no axioms)

## Provenance and Attribution

Built directly upon our prior `dim-768` submission `5b791c77` (which ported `4e740de7` on `dim-1024` and its lineage `804e8aa2`, `77e4e16f`, `70277ac7`, `0d3a7c6`, `3f9eb15`, `df045b8`) and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`. New engineering in this submission adds the word-aligned local `FP192` enumeration wrapper (`programs.json`, `Submission/Fetch8.lean`, `Submission/FPEnumLocMath.lean`, `Submission/GenBiAddmul128Loc.lean`, `Submission/GenFPEnumLocPack.lean`, `Submission/FPEnumLocBridge.lean`), updates the enumeration and direct-step proofs (`Submission/FPEnumLayout.lean`, `Submission/FPSlideDualLayout.lean`, `Submission/GenFPEnum128*.lean`, `Submission/FPEnumChernoff128.lean`, `Submission/FPEnumRM128.lean`, `Submission/GenFPDirectStep.lean`, `Submission/GenFPSlideRunCore.lean`, `Submission/FPSlideDualArith1024.lean`), and certifies the 24.6× tighter `dim-768` cycle bound in `RiscvMain.lean` and `claim.json`.
