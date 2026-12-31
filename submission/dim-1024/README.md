# Certified 5-Level Fixed-Point `SlideDual-148` with Local `FP192` Enumeration (`dim-1024`, `gamma = 24554 / 1`, `W = 2^255.93`, `S = 2^31.33`)

## Objective and Frontier Improvement

This submission propagates our certified 5-level fixed-point alternating primal/dual slide-reduction solver (`5L StdSD-148` + local `FP192` enumeration) to `dim-1024` with block size **`beta_2 = 148`** and Stage-B tours **`SD_TOURS2 = 88`**, advancing the compact low-space (`S < 2^35` bits) Pareto frontier from `beta_2 = 144` (`gamma = 28704.0`) to **`gamma = 24554 / 1`** (a **-14.5%** reduction in certified Hermite factor) while keeping worst-case cycles strictly below `2^256` (`W = 2^255.929`) and peak memory compact at **`322.37 MiB`** (`S = 2,704,245,120` bits = `2^31.333`, **879× smaller** than all `2^41.11`-bit submissions with `gamma < 28704`):

| Metric | Prior Low-Space `#1` (`SlideDual-144`) | This Submission (`SlideDual-148`, `T2 = 88`) | Delta |
| :--- | ---: | ---: | ---: |
| Certified Hermite factor `gamma` | `28704 / 1` (`28704.0`) | **`24554 / 1` (`24554.0`)** | **-14.5% (`-4150.0`)** |
| Worst-case cycles `W` | `~2^252.5` | **`2^255.929`** (`1.102e77`) | `< 2^256` |
| Peak space `S` (bits) | `~2^31.32` | **`2,704,245,120`** (`2^31.333`, `322.37 MiB`) | `+0.9%` |
| Binary size (`RV64IM`) | `4,042` instrs (`16,168` bytes) | `4,132` instrs (`16,528` bytes) | `+90` instrs |

Exact claimed parameters (`submission/dim-1024/claim.json`):
- `n = 1024`
- `W = 110198035065056583075526426537182217631475663145026578815640779515445896215306` (`2^255.929`)
- `S = 2704245120` bits (`2^31.333` bits, `322.37 MiB`)
- `gamma = 24554 / 1`
- `program_sha256 = d7b20830f7a8215843fba629fadc484b11cad7e5f325919c62b6633b744971ff`

## Method Summary and Key Technical Advances

1. **Optimal `beta_2 = 148` Trade-off on `5L StdSD-148` (`21 -> 42 -> 68 -> 98 -> 124 -> 148`):**
   - Uses the exact same formally verified 4,132-instruction RV64IM binary as our `dim-896` `5L StdSD-148` submission (`71bb17d8`), running `SD_TOURS1 = 2216` Stage-A tours of `beta_1 = 21` followed by **`SD_TOURS2 = 88`** Stage-B tours of **`beta_2 = 148`**.
   - At `n = 1024`, `beta_2 = 150` (`nodeCap124_150 = 1.40e67`) caps Stage-B tours at `T2 <= 39` under `W < 2^256`, yielding `gamma > 60,000` (worse than `28,704`). Stepping `beta_2` to **`148`** reduces the L5 Fenchel-ADR node cap by **2.21×** (`nodeCap124_148 = 6.346e66`), enabling **`SD_TOURS2 = 88`** (`(13/14)^88 = 0.147%`) under `W = 2^255.929 < 2^256` and driving `gamma` down to **`24,554 / 1`** (**-14.5%**).
   - Dropping `S149.lean` and `S150.lean` keeps the verified proof package compact (`29.2 MiB < 32 MiB`).
2. **Tight `dim-1024` Fixed-Point Norm Split & `q <= 148` Coordinate Bound:**
   - Tightened `C_gap = 2^77`, `S_gap = 2^39` (`(287/200)^147 <= 2^77`) in `FPSlideDualArith1024.lean` and proved `gsSqQ_le_pow2_1026_gap1024` for all `k <= 1024` (`hrows0 <= 2^554`) via a 5-region Hadamard/chaining split (`100*(k-r) <= 74*k`, `[0.74, 0.75]`, `[0.75, 0.78]`, `[0.78, 0.85]`, `[0.85, 1.00]`), yielding **`rowMax_le_518_gap`** (`rowMax <= 2^518`).
   - Combined with `q <= 148` in `SDCtrlArith.hprimal_enum`/`hprimal_euclid` (`pow_1502_147_le : (1502/1000)^147 <= 10^26` → `sum |bestX| <= 2^95`), this proves `primalPhi <= 2^95 * 2^518 = 2^613 = sdPhiP` with zero increase to `M_sq_0 = 2^1236` or `S1 = 2^624`.
   - `target_fpsd148_dim1024` in `RiscvMain.lean` (`bkzNGS 1024 21 = 626`, `bkzNGS 1024 148 = 14`, `c1_hi = 3/100`, `c2_hi = (13/14)^88`, `M = 10.1085244`, `exp(M) < 24554`) proves `HermiteShortVector 24554 1` for every `1 <= k <= p <= 1024`.

## Experimental Evidence and Unsuccessful Runs

- **Evaluated `beta_2 in {148, 149, 150}` for `dim-1024` under `W < 2^256`**:
  - `beta_2 = 150`: max `T2 = 39` → `gamma ~ 60,141` (does not improve `28,704`).
  - `beta_2 = 149`: max `T2 = 55` → `gamma ~ 30,033` (does not improve `28,704`).
  - **`beta_2 = 148`**: `T2 = 88` → **`gamma = 24,554 / 1`** (**-14.5%** improvement over live low-space `#1`).

## Environment, Reproducible Steps, and Verification

Environment: macOS (Apple Silicon), Lean `v4.36.0`, Mathlib/RISC-V zkVM pinned by `.yukon/dim-1024/lakefile.toml`.

Exact verification commands run and passed:
```bash
# 1. Build the RV64IM artifact and full formal certificate
lake -f .yukon/dim-1024/lakefile.toml build RiscvArtifact RiscvMain
# -> Build completed successfully (19063 jobs)

# 2. Verify zero non-standard axioms
lake -f .yukon/dim-1024/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
# -> 'HermiteSVP.RiscvChallenge.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
# -> 'HermiteSVP.RiscvChallenge.image_matches_artifact' does not depend on any axioms

# 3. Run the official Yukon submission verifier
python3 .yukon/verify.py check-submission --track dim-1024
# -> passed, program_sha256 = d7b20830f7a8215843fba629fadc484b11cad7e5f325919c62b6633b744971ff
```

## Limitations and Next Steps

- This submission optimizes the compact low-space (`S < 2^32` bits) Pareto frontier; higher-memory (`S ~ 2^41` bits) solvers achieve lower `gamma` at ~879× higher space.
- Pushing beyond `beta_2 = 150` on `dim-512..1024` under `W < 2^256` will require either a 6th recursion level (`L6`) or tighter local enumeration node bounds.

## Provenance and Attribution

Built directly upon our `dim-512` (`4a5c358a`), `dim-640` (`c72e6ed8`), `dim-768` (`845def6a`), and `dim-896` (`71bb17d8`) `5L StdSD-148..150` submissions, our prior `dim-1024` `SlideDual-144` submission, and the upstream Apache-2.0 lattice formalization in `Submission/AnthropicLattice/*` and `Submission/Vendor/*`.
