# Certified 5-Level Fixed-Point `SlideDual-148` with Local `FP192` Enumeration (`dim-896`, `gamma = 6797 / 1`, `W = 2^255.71`, `S = 2^30.92`)

## Objective and Frontier Improvement

This submission propagates our certified 5-level fixed-point alternating primal/dual slide-reduction solver (`5L StdSD-148` + local `FP192` enumeration) to `dim-896` with block size **`beta_2 = 148`** and Stage-B tours **`SD_TOURS2 = 88`**, advancing the compact low-space (`S < 2^35` bits) Pareto frontier from `beta_2 = 144` (`gamma = 8008.0`) to **`gamma = 6797 / 1`** (a **-15.1%** reduction in certified Hermite factor) while keeping worst-case cycles strictly below `2^256` (`W = 2^255.707`) and peak memory compact at **`242.83 MiB`** (`S = 2,037,014,912` bits = `2^30.924`, **1,167× smaller** than all `2^41.11`-bit submissions with `gamma < 8008`):

| Metric | Prior Low-Space `#1` (`SlideDual-144`) | This Submission (`SlideDual-148`, `T2 = 88`) | Delta |
| :--- | ---: | ---: | ---: |
| Certified Hermite factor `gamma` | `8008 / 1` (`8008.0`) | **`6797 / 1` (`6797.0`)** | **-15.1% (`-1211.0`)** |
| Worst-case cycles `W` | `~2^252.0` | **`2^255.707`** (`9.453e76`) | `< 2^256` |
| Peak space `S` (bits) | `~2^30.91` | **`2,037,014,912`** (`2^30.924`, `242.83 MiB`) | `+0.9%` |
| Binary size (`RV64IM`) | `4,042` instrs (`16,168` bytes) | `4,132` instrs (`16,528` bytes) | `+90` instrs |

Exact claimed parameters (`submission/dim-896/claim.json`):
- `n = 896`
- `W = 94525425633933637722855166957717511448540124112495174514648649508269800486666` (`2^255.707`)
- `S = 2037014912` bits (`2^30.924` bits, `242.83 MiB`)
- `gamma = 6797 / 1`
- `program_sha256 = d7b20830f7a8215843fba629fadc484b11cad7e5f325919c62b6633b744971ff`

## Method Summary and Key Technical Advances

1. **Optimal `beta_2 = 148` Trade-off on `5L StdSD-148` (`21 -> 42 -> 68 -> 98 -> 124 -> 148`):**
   - At `n = 896` (and `n = 1024`), `beta_2 = 150` (`nodeCap124_150 = 1.40e67`) caps Stage-B tours at `T2 <= 46` under `W < 2^256`, leaving a large Gauss–Seidel residual (`(10/11)^46 = 1.25%`) and `gamma > 8100`.
   - Stepping `beta_2` to **`148`** reduces the L5 Fenchel-ADR node cap by **2.21×** (`nodeCap124_148 = 6.346e66`), enabling **`SD_TOURS2 = 88`** Stage-B tours (`(10/11)^88 = 0.0228%`) under `W = 2^255.707 < 2^256` and driving `gamma` down to **`6797 / 1`** (**-15.1%**).
   - Dropping `S149.lean` and `S150.lean` also cuts the verified proof package by **3.4 MiB** (well below the 32 MiB limit).
2. **Airy-Zero Odd+Even SOS Cohn–Elkies Bounds (`CohnElkiesBounds160.lean`) & `dim-896` Fixed-Point Norm Split:**
   - Certifies `betaCert_ce144_148` (`329211 / 2^24 <= muBeta primalCEBound144 148 <= 329212 / 2^24`, `dBeta <= 1150000000 / 2^24`) in `FPSlideDualMathBridge.lean`.
   - Proves `gsSqQ_le_pow2_972_gap896` for all `k <= 896` (`hrows0 <= 2^490`, `C_gap = 2^84`, `BuP = 101`) in `FPSlideDualArith1024.lean` via a two-branch Hadamard/chaining split at `4 * (k - r) <= 3 * k` (`84 + 351 + 490 = 925 <= 972` and `6 * 84 + 3 * 467 + 8 * 490 = 5825 <= 5832 = 6 * 972`), preserving `rowMax <= 2^491` and `primalPhi <= 2^613`.
   - `target_fpsd148_dim896` in `RiscvMain.lean` (`bkzNGS 896 21 = 479`, `bkzNGS 896 148 = 11`, `c1_hi = 1/100`, `c2_hi = (10/11)^88`, `M = 8.8241318`, `exp(M) < 6797`) proves `HermiteShortVector 6797 1` for every `1 <= k <= p <= 896`.

## Experimental Evidence and Unsuccessful Runs

- **Evaluated `beta_2 in {148, 149, 150}` for `dim-896` under `W < 2^256`**:
  - `beta_2 = 150`: max `T2 = 46` → `gamma ~ 8162` (does not improve `8008.0`).
  - `beta_2 = 149`: max `T2 = 64` → `gamma ~ 6827` (-14.8%).
  - **`beta_2 = 148`**: `T2 = 88` → **`gamma = 6797 / 1`** (**-15.1%**), AND shares the exact same RV64IM binary and `.olean` cache with `dim-1024` (`W_1024 = 2^255.929 < 2^256`, `gamma = 24554 / 1`, `-14.5%`).

## Environment, Reproducible Steps, and Verification

Environment: macOS (Apple Silicon), Lean `v4.36.0`, Mathlib/RISC-V zkVM pinned by `.yukon/dim-896/lakefile.toml`.

Exact verification commands run and passed:
```bash
# 1. Build the RV64IM artifact and full formal certificate
lake -f .yukon/dim-896/lakefile.toml build RiscvArtifact RiscvMain
# -> Build completed successfully (19063 jobs)

# 2. Verify zero non-standard axioms
lake -f .yukon/dim-896/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
# -> 'HermiteSVP.RiscvChallenge.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
# -> 'HermiteSVP.RiscvChallenge.image_matches_artifact' does not depend on any axioms

# 3. Run the official Yukon submission verifier
python3 .yukon/verify.py check-submission --track dim-896
# -> passed, program_sha256 = d7b20830f7a8215843fba629fadc484b11cad7e5f325919c62b6633b744971ff
```

## Limitations and Next Steps

- This submission optimizes the compact low-space (`S < 2^31` bits) Pareto frontier; higher-memory (`S ~ 2^41` bits) solvers achieve lower `gamma` at ~1,167× higher space.
- Next we propagate this exact `5L StdSD-148` (`T2 = 88`) binary to `dim-1024` (`gamma = 24554 / 1`, `-14.5%` vs live low-space `#1` `28704.0`).

## Provenance and Attribution

Built directly upon our `dim-512` (`4a5c358a`), `dim-640` (`c72e6ed8`), and `dim-768` (`845def6a`) `5L StdSD-150` submissions, our prior `dim-896` `SlideDual-144` submission, and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`.
