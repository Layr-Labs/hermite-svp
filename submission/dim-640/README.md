# Certified 5-Level Fixed-Point `SlideDual-144` with Word-Aligned Local `FP192` Enumeration (`dim-640`, `gamma = 625 / 1`, `W = 2^249.142`)

## Overview and Frontier Improvement

This submission upgrades our prior compact 5-level fixed-point alternating primal/dual slide-reduction solver (`a0c19381`, `SlideDual-144` on `dim-640`) by replacing its inner global 94-word (`2944`-bit) BigInt Fincke–Pohst enumeration loop with **word-aligned local `FP192` enumeration** (`FP_ENUM_P = 192` bits, `FP_ENUM_L_W = 8` words, `FP_ENUM_L_MU = 5` words) executed via a new 214-instruction RV64IM wrapper (`fp_enum_wrap_loc`, `idx 3828..4041`).

Because the outer Cholesky LLL factorization (`P = 2944` bits, `FP_L_W = 94`, `FP_L_MU = 48`) is untouched and only the active block's Gram–Schmidt entries are dynamically word-shifted (`sh_D` words so `2^192 <= dLoc 0 < 2^256`, clamping large entries at `2^352`) and packed into a single shared 437 KiB scratch buffer (`dlay.locSave`), the per-node enumeration cost `cyEn128Node 144` drops by **~23×** (`~4.3M -> 186,298` cycles). Across the full 5-level `SlideDual-144` tree, this cuts worst-case cycles **`W` by 24.6× (`4.619` bits)** — from `2^253.761` down to **`2^249.142`** — while increasing peak space by only `+0.5%` (`1033.91 -> 1037.46` Mbits), setting a new Pareto-frontier point on `dim-640` (the fastest certified cycle bound on the entire `dim-640` frontier for all `gamma <= 1081`, beating even the 2.38 Tbit exact-Bareiss submissions by `4.2+` bits in cycles and `3,465×` in RAM):

| Metric | Prior Compact `SlideDual-144` (`a0c19381`) | This Submission (`SlideDual-144` + Local `FP192`) | Improvement |
| :--- | ---: | ---: | ---: |
| Hermite factor `gamma` | `625 / 1` | **`625 / 1`** | Equal (`delta_0 = 1.010123`) |
| Worst-case cycles `W` | `2^253.761` (`2.4527e+76`) | **`2^249.142`** (`9.9807e+74`) | **24.6× faster (-4.62 bits)** |
| Per-node enum cost (`q = 144`) | `~4,300,000` cycles | **`186,298` cycles** | **23.1× faster** |
| Peak space `S` (bits) | `1,033,907,072` (`2^29.945`) | **`1,037,497,408`** (`2^29.950`, `123.67` MiB) | `+0.5%` (+437 KiB shared buffer) |
| Binary size (`RV64IM`) | `3,828` instrs (`15,312` bytes) | `4,042` instrs (`16,168` bytes) | +214 instrs (`fp_enum_wrap_loc`) |

Exact claimed parameters:
- `n = 640`
- `W = 998068832992177550992434482088566376311624956297564730327386948844909601269` (`2^249.142`)
- `S = 1037497408` bits (`2^29.950` bits, `123.67` MiB)
- `gamma = 625 / 1`
- `program_sha256 = 6b6206fc6261b957f8201c9b1d8ab2e7003fec9b1d78234939c5a95459440cb2`

## Algorithm and Mathematical Architecture

1. **Word-Aligned Local `FP192` Enumeration Wrapper (`fp_enum_wrap_loc`):**
   - Before invoking `fp_enum_block128` on a primal or dual block of runtime dimension `2 <= q <= 144`, `fp_enum_wrap_loc` (`Submission/GenFPEnumLocPack.lean`) finds the highest non-zero 64-bit word of `D(a)` (`topW`), sets the word shift `sh_D = topW - 3` so that `2^192 <= dLoc sh_D D a 0 < 2^256`, copies each `D(a + r) / 2^(64 * sh_D)` clamped at `2^352` into an 8-word (`FP_ENUM_L_W = 8`) local diagonal array `locD`, and right-shifts each `MU(a + i, a + j)` by `43` 64-bit words (`FP_P - FP_ENUM_P = 2944 - 192 = 64 * 43`) into a 5-word (`FP_ENUM_L_MU = 5`) local triangular array `locMu`.
   - `fp_enum_block128` (`Submission/GenFPEnum128Init.lean`, `GenFPEnum128Fresh.lean`, `GenFPEnum128Steps.lean`, `GenFPEnum128Clamp.lean`, `GenBiAddmul128Loc.lean`) runs entirely in `8`-word / `5`-word arithmetic inside `locEb`, and `fp_enum_wrap_loc` then unpacks `bestX` and restores `bestRem` in global coordinates.
   - `Submission/FPEnumLocMath.lean`, `Submission/FPEnumLocBridge.lean`, and `Submission/GenFPDirectStep.lean` formally bridge local `FP192` enumeration to the global `P = 2944`-bit `fpRho` objective: proving that any vector with `fpRho_loc < 2 * dLocClamp 0` (or `fpRho_glob < 2 * D a`) must vanish on all clamped coordinates (`dLoc >= 2^352`), that the local-vs-global `fpRho` discrepancy is bounded by `(4 / 10^8) * D a` (and `(1 / 10^9) * D a` on the upper direction), and that both primal and dual local DFS tails stay strictly within `FP_ENUM_L_W = 8` signed words (`dual_suffix_bounds_loc` in `Submission/FPSlideDualArith1024.lean`).
2. **Compact Fixed-Point Cholesky LLL (`P = 2944`) + 5-Level `SlideDual-144` Hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 144`):**
   - Outer LLL maintains the `P = 2944`-bit fixed-point Cholesky factorization (`FP_L_B = 10`, `FP_L_BTMP = 34`, `FP_L_MU = 48`, `FP_L_W = 94`, `alpha <= 287/200`).
   - **Stage A (`beta_1 = 21`, `SD_TOURS1 = 3440`)** and **Stage B (`beta_2 = 144`, `SD_TOURS2 = 53`)** use the 5-level alternating primal/dual slide-reduction stack (`L1..L5`) certified by smooth `Fenchel-ADR` + exact shift reduction (`FPSlideDualCertsFenchel144_{L1..L5}.lean`) and the degree-127 Cohn–Elkies `d = 144` bound (`gamma_bar_144 <= 17.50424`), achieving `HermiteShortVector 625 1` for every `1 <= k <= p <= 640`.

## Verification

All checks passed cleanly on Lean `v4.36.0`:
- `lake -f .yukon/dim-640/lakefile.toml build RiscvArtifact RiscvMain` -> succeeded (`19,051` jobs)
- `python3 .yukon/verify.py check-submission --track dim-640` -> passed (`program_sha256 = 6b6206fc6261b957f8201c9b1d8ab2e7003fec9b1d78234939c5a95459440cb2`)
- `#print axioms HermiteSVP.RiscvChallenge.certificate` -> `[propext, Classical.choice, Quot.sound]`
- `#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact` -> `[]` (no axioms)

## Provenance and Attribution

Built directly upon our prior `dim-640` submission `a0c19381` (which ported `4e740de7` on `dim-1024` and its lineage `804e8aa2`, `77e4e16f`, `70277ac7`, `0d3a7c6`, `3f9eb15`, `df045b8`) and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`. New engineering in this submission adds the word-aligned local `FP192` enumeration wrapper (`programs.json`, `Submission/Fetch8.lean`, `Submission/FPEnumLocMath.lean`, `Submission/GenBiAddmul128Loc.lean`, `Submission/GenFPEnumLocPack.lean`, `Submission/FPEnumLocBridge.lean`), updates the enumeration and direct-step proofs (`Submission/FPEnumLayout.lean`, `Submission/FPSlideDualLayout.lean`, `Submission/GenFPEnum128*.lean`, `Submission/FPEnumChernoff128.lean`, `Submission/FPEnumRM128.lean`, `Submission/GenFPDirectStep.lean`, `Submission/GenFPSlideRunCore.lean`, `Submission/FPSlideDualArith1024.lean`), and certifies the 24.6× tighter `dim-640` cycle bound in `RiscvMain.lean` and `claim.json`.
