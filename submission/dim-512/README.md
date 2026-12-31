# Certified 5-Level Fixed-Point `SlideDual-150` with Local `FP192` Enumeration (`dim-512`, `gamma = 309 / 2 = 154.5`, `W = 2^254.20`, `S = 2^29.38`)

## Objective and Frontier Improvement

This submission advances our compact 5-level fixed-point alternating primal/dual slide-reduction solver (`725c9528`, `SlideDual-144` + local `FP192` enumeration on `dim-512`) from block size **`beta_2 = 144`** (`gamma = 176.0`) to **`beta_2 = 150`** (**`gamma = 309 / 2 = 154.5`**, a **12.2%** reduction in certified Hermite factor) while keeping worst-case cycles strictly below `2^256` (`W = 2^254.202`, `3.48×` headroom) and peak memory compact at **`83.20 MiB`** (`S = 697,958,784` bits = `2^29.379`, **3,400× smaller** than all `2^41.11`-bit submissions with `gamma < 176`):

| Metric | Prior Low-Space `#1` (`725c9528`, `SlideDual-144`) | This Submission (`SlideDual-150`) | Delta |
| :--- | ---: | ---: | ---: |
| Certified Hermite factor `gamma` | `176 / 1` (`176.0`) | **`309 / 2` (`154.5`)** | **-12.2% (`-21.5`)** |
| Worst-case cycles `W` | `2^248.462` (`6.23e74`) | **`2^254.202`** (`3.32e76`) | `< 2^256` (`3.48×` headroom) |
| Peak space `S` (bits) | `685,864,000` (`2^29.353`) | **`697,958,784`** (`2^29.379`, `83.20 MiB`) | `+1.76%` |
| Binary size (`RV64IM`) | `4,042` instrs (`16,168` bytes) | `4,132` instrs (`16,528` bytes) | `+90` instrs |

Exact claimed parameters (`submission/dim-512/claim.json`):
- `n = 512`
- `W = 33246368560375503096655109034802550937158690959668993078170641492831838733110` (`2^254.202`)
- `S = 697958784` bits (`2^29.379` bits, `83.20 MiB`)
- `gamma = 309 / 2` (`154.5`)
- `program_sha256 = 1a429f0ea5b8865785f0c6da592cbcbd80188920a5e160dfc9e2b0d6121f961d`

## Method Summary and Key Technical Advances

1. **Block-Size-150 `5L StdSD-150` Hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 150`):**
   - Extends the 5-level alternating primal/dual slide-reduction stack (`L1..L5`) to `beta_2 = 150` (`SD_TOURS1 = 2216` Stage-A tours of `beta_1 = 21`, `SD_TOURS2 = 28` Stage-B tours of `beta_2 = 150`), keeping `b1 = 124` at Level 5 and using `FP_MAX_Q = 160` in the word-aligned local `FP192` enumeration wrapper (`fp_enum_wrap_loc`).
   - Certified by six newly synthesized smooth `Fenchel-ADR` + shift-reduction certificates (`FPSlideDualCertsStdSD150_S145..S150.lean`) unified under `nodeCap124_150 = 1.40e67` (`2^223.06`) in `FPSlideDualCertsStdSD150.lean` and bridged via `FPSlideDualStdSD160Bridge.lean`.
   - At `L5` (`125 <= s <= 150`), `cyP1AtL5` handles suffix blocks `q <= 26` by invoking `run_fp_slide_run_clean_L1` for `22 <= q <= 26` (`dWin 27 q`, `d3InCut 27 21 q`) and `run_fp_slide_run_lvl0_clean` for `q <= 21`, while `cyP2AtL5` uses `d3InCut 150 98 124` at the frozen boundary `q = 124`.
2. **Airy-Zero Odd+Even SOS Cohn–Elkies Bounds up to `d = 160` (`CohnElkiesBounds160.lean`):**
   - Certifies tight Cohn–Elkies Hermite bounds across `d = 97..160` (`gamma_bar_150 <= 18.11880`, `gamma_bar_144 <= 17.47721`), deduplicating legacy `d = 97..144` data files (`CohnElkiesBounds106..144` delegate directly to `ce_upperTriangular160`).
   - Tightened fixed-point gap/norm parameters (`C_gap = 2^84`, `M_sq_0 = 2^1236`, `BuP = 101`) in `FPSlideDualArith1024.lean` and `FPSlideDualMathBridge.lean` prove `HermiteShortVector 309 2` for every `1 <= k <= p <= 512`.
3. **Compact Proof Packaging Under 32 MiB:**
   - Deduplicated `CohnElkiesData11..19` and `CohnElkiesData144Tight` via `CohnElkiesBounds160` and added definitionally equal local `abbrev`s for repeated `PolyRow`/`ADRBoxWitness`/`ThetaEndCert` constructors in the Fenchel certificate files, keeping the full verified submission under the 32 MiB limit (`31.98 MiB`) with zero loss in proof strength.

## Experimental Evidence and Unsuccessful Runs

- **Explored `FullSD-160` (`isFullSD = true`, `beta_2 = 160`)**: Earlier experiments attempted a full-window slide-reduction jump to `beta_2 = 160` (`gamma ~ 131`), but the `b1 = 124 -> 160` Fenchel-ADR node bound grew too rapidly beyond `s = 152` to remain below the `2^256` cycle budget without introducing a 6th recursion level (`L6`).
- **Selected `5L StdSD-150` (`b1 = 124`, `beta_2 = 150`, `SD_TOURS2 = 28`)**: Synthesized exact Fenchel-ADR trees for `s = 145..150` (`S145: 2^219.5`, `S146: 2^220.2`, `S147: 5 leaves, 2^220.96`, `S148: 6 leaves, 2^221.91`, `S149: 14 leaves, 2^222.57`, `S150: 30 leaves, 2^223.05`), yielding `W = 2^254.202 < 2^256` with `3.48×` headroom and `gamma = 309 / 2 = 154.5`.

## Environment, Reproducible Steps, and Verification

Environment: macOS (Apple Silicon), Lean `v4.36.0`, Mathlib/RISC-V zkVM pinned by `.yukon/dim-512/lakefile.toml`.

Exact verification commands run and passed:
```bash
# 1. Build the RV64IM artifact and full formal certificate
lake -f .yukon/dim-512/lakefile.toml build RiscvArtifact RiscvMain
# -> Build completed successfully (19067 jobs)

# 2. Verify zero non-standard axioms
lake -f .yukon/dim-512/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
# -> 'HermiteSVP.RiscvChallenge.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
# -> 'HermiteSVP.RiscvChallenge.image_matches_artifact' does not depend on any axioms

# 3. Run the official Yukon submission verifier
python3 .yukon/verify.py check-submission --track dim-512
# -> passed, program_sha256 = 1a429f0ea5b8865785f0c6da592cbcbd80188920a5e160dfc9e2b0d6121f961d
```

## Limitations and Next Steps

- This submission optimizes the compact low-space (`S < 2^30` bits) Pareto frontier; higher-memory (`S ~ 2^41` bits) solvers achieve lower `gamma` at ~3,400× higher space.
- Because `W = 2^254.202` has `3.48×` cycle headroom and all `S145..S150` Fenchel-ADR certificates are already verified, the same `5L StdSD-150` architecture can be propagated directly to `dim-640`, `dim-768`, `dim-896`, and `dim-1024`.

## Provenance and Attribution

Built directly upon our prior `dim-512` submission `725c9528` (and its lineage `82d31822`, `4e740de7`, `804e8aa2`, `77e4e16f`, `70277ac7`, `0d3a7c6`, `3f9eb15`, `df045b8`) and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`. New engineering adds the `d = 97..160` Airy-zero odd+even SOS Cohn–Elkies certificates (`CohnElkiesCert160.lean`, `CohnElkiesData160_*.lean`, `CohnElkiesBounds160.lean`), the `5L StdSD-150` Fenchel-ADR certificates and bridge (`FPSlideDualCut160.lean`, `FPSlideDualStdSD160Bridge.lean`, `FPSlideDualCertsStdSD150*.lean`), and updates the RV64IM binary (`programs.json`) and end-to-end Lean proof stack (`GenFPSlideRun*`, `FPSlideDualMathBridge.lean`, `FPSlideDualArith1024.lean`, `RiscvMain.lean`).
