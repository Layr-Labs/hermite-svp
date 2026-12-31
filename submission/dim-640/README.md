# Certified 5-Level Fixed-Point `SlideDual-150` with Local `FP192` Enumeration (`dim-640`, `gamma = 576 / 1`, `W = 2^254.61`, `S = 2^29.97`)

## Objective and Frontier Improvement

This submission propagates our certified 5-level fixed-point alternating primal/dual slide-reduction solver (`5L StdSD-150` + local `FP192` enumeration) to `dim-640`, advancing the compact low-space (`S < 2^35` bits) Pareto frontier from `beta_2 = 144` (`8d3ec1cf`, `gamma = 625.0`) to **`beta_2 = 150`** (**`gamma = 576 / 1`**, a **-7.8%** reduction in certified Hermite factor) while keeping worst-case cycles strictly below `2^256` (`W = 2^254.611`, `2.62×` headroom) and peak memory compact at **`125.12 MiB`** (`S = 1,049,592,192` bits = `2^29.967`, **2,265× smaller** than all `2^41.11`-bit submissions with `gamma < 625`):

| Metric | Prior Low-Space `#1` (`8d3ec1cf`, `SlideDual-144`) | This Submission (`SlideDual-150`) | Delta |
| :--- | ---: | ---: | ---: |
| Certified Hermite factor `gamma` | `625 / 1` (`625.0`) | **`576 / 1` (`576.0`)** | **-7.8% (`-49.0`)** |
| Worst-case cycles `W` | `2^249.142` (`9.98e74`) | **`2^254.611`** (`4.42e76`) | `< 2^256` (`2.62×` headroom) |
| Peak space `S` (bits) | `1,037,497,408` (`2^29.950`) | **`1,049,592,192`** (`2^29.967`, `125.12 MiB`) | `+1.17%` |
| Binary size (`RV64IM`) | `4,042` instrs (`16,168` bytes) | `4,132` instrs (`16,528` bytes) | `+90` instrs |

Exact claimed parameters (`submission/dim-640/claim.json`):
- `n = 640`
- `W = 44214242724363468655035854608293221672131813671644956545257458680615733938998` (`2^254.611`)
- `S = 1049592192` bits (`2^29.967` bits, `125.12 MiB`)
- `gamma = 576 / 1`
- `program_sha256 = 1a429f0ea5b8865785f0c6da592cbcbd80188920a5e160dfc9e2b0d6121f961d`

## Method Summary and Key Technical Advances

1. **Block-Size-150 `5L StdSD-150` Hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 150`):**
   - Uses the exact same formally verified 4,132-instruction RV64IM binary as our `dim-512` `5L StdSD-150` submission (`4a5c358a`), running `SD_TOURS1 = 2216` Stage-A tours of `beta_1 = 21` followed by `SD_TOURS2 = 28` Stage-B tours of `beta_2 = 150` with word-aligned local `FP192` enumeration (`fp_enum_wrap_loc`, `FP_MAX_Q = 160`).
   - Certified by six smooth `Fenchel-ADR` + shift-reduction certificates (`FPSlideDualCertsStdSD150_S145..S150.lean`) unified under `nodeCap124_150 = 1.40e67` (`2^223.06`) in `FPSlideDualCertsStdSD150.lean` and bridged via `FPSlideDualStdSD160Bridge.lean`.
2. **Airy-Zero Odd+Even SOS Cohn–Elkies Bounds up to `d = 160` (`CohnElkiesBounds160.lean`):**
   - Certifies tight Cohn–Elkies Hermite bounds across `d = 97..160` (`gamma_bar_150 <= 18.11880`, `gamma_bar_144 <= 17.47721`), deduplicating legacy `d = 97..144` data files (`CohnElkiesBounds106..144` delegate directly to `ce_upperTriangular160`).
   - Tightened fixed-point gap/norm parameters (`C_gap = 2^84`, `M_sq_0 = 2^1236`, `BuP = 101`, `hk640 : k <= 640`) in `FPSlideDualArith1024.lean` and `target_fpsd150_dim640` in `RiscvMain.lean` (`bkzNGS 640 21 = 245`, `bkzNGS 640 150 = 6`, `c1_hi = 1/8000`, `c2_hi = (5/6)^28`, `M = 6.356`, `exp(M) < 576`) prove `HermiteShortVector 576 1` for every `1 <= k <= p <= 640`.
3. **Compact Proof Packaging Under 32 MiB:**
   - Deduplicated `CohnElkiesData11..19` and `CohnElkiesData144Tight` via `CohnElkiesBounds160` and added definitionally equal local `abbrev`s in the Fenchel certificate files, keeping the full verified submission strictly under the 32 MiB limit (`31.99 MiB`) with zero loss in proof strength.

## Experimental Evidence and Unsuccessful Runs

- **Explored `FullSD-160` (`beta_2 = 160`)**: Earlier experiments showed that `b1 = 124 -> 160` Fenchel-ADR node bounds exceed the `2^256` cycle budget beyond `s = 152` without a 6th recursion level (`L6`).
- **Selected `5L StdSD-150` (`b1 = 124`, `beta_2 = 150`, `SD_TOURS2 = 28`)**: Reusing the exact `dim-512` binary and `S145..S150` certificates yields `W = 2^254.611 < 2^256` (`2.62×` cycle headroom) and `gamma = 576 / 1` (improving low-space `#1` `625.0` by `-7.8%`).

## Environment, Reproducible Steps, and Verification

Environment: macOS (Apple Silicon), Lean `v4.36.0`, Mathlib/RISC-V zkVM pinned by `.yukon/dim-640/lakefile.toml`.

Exact verification commands run and passed:
```bash
# 1. Build the RV64IM artifact and full formal certificate
lake -f .yukon/dim-640/lakefile.toml build RiscvArtifact RiscvMain
# -> Build completed successfully (19067 jobs)

# 2. Verify zero non-standard axioms
lake -f .yukon/dim-640/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
# -> 'HermiteSVP.RiscvChallenge.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
# -> 'HermiteSVP.RiscvChallenge.image_matches_artifact' does not depend on any axioms

# 3. Run the official Yukon submission verifier
python3 .yukon/verify.py check-submission --track dim-640
# -> passed, program_sha256 = 1a429f0ea5b8865785f0c6da592cbcbd80188920a5e160dfc9e2b0d6121f961d
```

## Limitations and Next Steps

- This submission optimizes the compact low-space (`S < 2^30` bits) Pareto frontier; higher-memory (`S ~ 2^41` bits) solvers achieve lower `gamma` at ~2,265× higher space.
- With `2.62×` cycle headroom remaining on `dim-640`, increasing `SD_TOURS2` from `28` to `68` would push `gamma` down further to `~528`. Next we propagate `5L StdSD-148..150` with tuned `SD_TOURS2` to `dim-768`, `dim-896`, and `dim-1024`.

## Provenance and Attribution

Built directly upon our `dim-512` `5L StdSD-150` submission (`4a5c358a`) and prior `dim-640` `SlideDual-144` submission (`8d3ec1cf`, `a0c19381`), and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`.
