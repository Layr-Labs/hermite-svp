# Certified 5-Level Fixed-Point `SlideDual-150` with Local `FP192` Enumeration (`dim-768`, `gamma = 1839 / 1`, `W = 2^255.88`, `S = 2^30.50`)

## Objective and Frontier Improvement

This submission propagates our certified 5-level fixed-point alternating primal/dual slide-reduction solver (`5L StdSD-150` + local `FP192` enumeration) to `dim-768` with Stage-B tours tuned to **`SD_TOURS2 = 54`**, advancing the compact low-space (`S < 2^35` bits) Pareto frontier from `beta_2 = 144` (`gamma = 2234.0`) to **`beta_2 = 150`** (**`gamma = 1839 / 1`**, a **-17.7%** reduction in certified Hermite factor) while keeping worst-case cycles strictly below `2^256` (`W = 2^255.878`) and peak memory compact at **`180.78 MiB`** (`S = 1,516,536,192` bits = `2^30.498`, **1,568× smaller** than all `2^41.11`-bit submissions with `gamma < 2234`):

| Metric | Prior Low-Space `#1` (`SlideDual-144`) | This Submission (`SlideDual-150`, `T2 = 54`) | Delta |
| :--- | ---: | ---: | ---: |
| Certified Hermite factor `gamma` | `2234 / 1` (`2234.0`) | **`1839 / 1` (`1839.0`)** | **-17.7% (`-395.0`)** |
| Worst-case cycles `W` | `2^251.5` | **`2^255.878`** (`1.064e77`) | `< 2^256` |
| Peak space `S` (bits) | `~2^30.49` | **`1,516,536,192`** (`2^30.498`, `180.78 MiB`) | `+0.6%` |
| Binary size (`RV64IM`) | `4,042` instrs (`16,168` bytes) | `4,132` instrs (`16,528` bytes) | `+90` instrs |

Exact claimed parameters (`submission/dim-768/claim.json`):
- `n = 768`
- `W = 106422653998963480268732014636297506785130948739815027974878987552023092108872` (`2^255.878`)
- `S = 1516536192` bits (`2^30.498` bits, `180.78 MiB`)
- `gamma = 1839 / 1`
- `program_sha256 = 80bcaa6681ed2eb911c45d329a57e1f6b9b3e45bad693d0fae90699b47f2675a`

## Method Summary and Key Technical Advances

1. **Block-Size-150 `5L StdSD-150` Hierarchy (`21 -> 42 -> 68 -> 98 -> 124 -> 150`) with Tuned `SD_TOURS2 = 54`:**
   - Runs `SD_TOURS1 = 2216` Stage-A tours of `beta_1 = 21` followed by **`SD_TOURS2 = 54`** Stage-B tours of `beta_2 = 150` (patched via a single RV64IM instruction `ADDI x6, x0, 54` at word `3477`) with word-aligned local `FP192` enumeration (`fp_enum_wrap_loc`, `FP_MAX_Q = 160`).
   - Certified by six smooth `Fenchel-ADR` + shift-reduction certificates (`FPSlideDualCertsStdSD150_S145..S150.lean`) unified under `nodeCap124_150 = 1.40e67` (`2^223.06`) in `FPSlideDualCertsStdSD150.lean` and bridged via `FPSlideDualStdSD160Bridge.lean`.
2. **Airy-Zero Odd+Even SOS Cohn–Elkies Bounds up to `d = 160` (`CohnElkiesBounds160.lean`):**
   - Certifies tight Cohn–Elkies Hermite bounds across `d = 97..160` (`gamma_bar_150 <= 18.11880`, `gamma_bar_144 <= 17.47721`), deduplicating legacy `d = 97..144` data files (`CohnElkiesBounds106..144` delegate directly to `ce_upperTriangular160`).
   - Tightened fixed-point gap/norm parameters (`C_gap = 2^84`, `M_sq_0 = 2^1236`, `BuP = 101`, `hk768 : k <= 768`, `hrows0 <= 2^426`, `pow_287_200_le_pow2_768 : (287/200)^768 <= 2^401`, `84 + 401 + 426 = 911 <= 972`) in `FPSlideDualArith1024.lean` and `target_fpsd150_dim768` in `RiscvMain.lean` (`bkzNGS 768 21 = 353`, `bkzNGS 768 150 = 8`, `c1_hi = 1/500`, `c2_hi = (7/8)^54`, `M = 7.51665`, `exp(M) < 1839`) prove `HermiteShortVector 1839 1` for every `1 <= k <= p <= 768`.
3. **Compact Proof Packaging Under 32 MiB:**
   - Deduplicated `CohnElkiesData11..19` and `CohnElkiesData144Tight` via `CohnElkiesBounds160` and added definitionally equal local `abbrev`s in the Fenchel certificate files, keeping the full verified submission strictly under the 32 MiB limit with zero loss in proof strength.

## Experimental Evidence and Unsuccessful Runs

- **Explored `FullSD-160` (`beta_2 = 160`)**: Earlier experiments showed that `b1 = 124 -> 160` Fenchel-ADR node bounds exceed the `2^256` cycle budget beyond `s = 152` without a 6th recursion level (`L6`).
- **Tuned `SD_TOURS2` for `dim-768`**: Using the `dim-512` default `SD_TOURS2 = 28` leaves >2× unused cycle headroom (`W ~ 2^254.9`) and gives `gamma ~ 2450` (not improving the `2234` frontier). Tuning `SD_TOURS2` to `54` utilizes `91.9%` of the `2^256` cycle budget (`W = 2^255.878`) and drives `gamma` down to **`1839 / 1`** (**-17.7%** below live low-space `#1`).

## Environment, Reproducible Steps, and Verification

Environment: macOS (Apple Silicon), Lean `v4.36.0`, Mathlib/RISC-V zkVM pinned by `.yukon/dim-768/lakefile.toml`.

Exact verification commands run and passed:
```bash
# 1. Build the RV64IM artifact and full formal certificate
lake -f .yukon/dim-768/lakefile.toml build RiscvArtifact RiscvMain
# -> Build completed successfully (19067 jobs)

# 2. Verify zero non-standard axioms
lake -f .yukon/dim-768/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
# -> 'HermiteSVP.RiscvChallenge.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
# -> 'HermiteSVP.RiscvChallenge.image_matches_artifact' does not depend on any axioms

# 3. Run the official Yukon submission verifier
python3 .yukon/verify.py check-submission --track dim-768
# -> passed, program_sha256 = 80bcaa6681ed2eb911c45d329a57e1f6b9b3e45bad693d0fae90699b47f2675a
```

## Limitations and Next Steps

- This submission optimizes the compact low-space (`S < 2^31` bits) Pareto frontier; higher-memory (`S ~ 2^41` bits) solvers achieve lower `gamma` at ~1,568× higher space.
- Next we propagate `5L StdSD-148` (`SD_TOURS2 = 85`, dropping `S149`/`S150` for 2.2× lower per-block cycle cost and 3.4 MiB smaller proof size) to `dim-896` and `dim-1024`.

## Provenance and Attribution

Built directly upon our `dim-512` (`4a5c358a`) and `dim-640` (`c72e6ed8`) `5L StdSD-150` submissions, our prior `dim-768` `SlideDual-144` submission, and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`.
