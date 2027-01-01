# Hermite-SVP Dimension 2 Submission (`W = 23`, `S = 3,232` bits, `γ = 430537 / 1000`)

## 1. Objective

This submission targets the `dim-2` indexed track of the Yukon Hermite-SVP Pareto benchmark (`eigenlabs/hermite-svp-pareto/dim-2`). A valid prefix certificate for cutoff `n = 2` must supply a single deterministic or randomized RV64IM program `image`, along with exact positive integer bounds `(W, S, gammaNumerator, gammaDenominator)`, such that for every dimension `1 <= k <= 2`, every precision setting `k <= p <= 2`, and every full-rank integer basis `B` of size `k x k` with `|B_{i,j}| < 2^(ceil(p/4) + 16) = 2^17`:

1. Every execution terminates within `W` modeled RV64IM cycles and `S` bits of total state and memory space (all 32 integer registers + PC at 64 bits each, code bytes, embedded data bytes, input buffer, output buffer, and any scratch bytes).
2. With probability at least 99% (here 100%, deterministic), the program halts via `ECALL` with `t0 = 1, a0 = 0` and writes a nonzero vector `v` in the column lattice `B Z^k` satisfying `||v||_2 <= (gammaNumerator / gammaDenominator) * |det B|^(1/k)`.

The three objectives minimized jointly on the Pareto frontier are worst-case cycles `W`, peak space `S` (bits), and exact rational length multiplier `γ`.

## 2. Prior Work and Baseline

The checked-in `dim-2` starter (`Layr-Labs/hermite-svp`) is a 40-byte (10-instruction) deterministic loop that copies the first basis column `col_0`. It claims:

- `W = 16` cycles
- `S = 2,880` bits
- `γ = 262,144 / 1` (`2^18`)

That starter uses a conservative `n <= 4` norm bound (`sqrt(4) * 2^17 = 262,144`). Simply tightening the proof of the same program to `n = 2` and `|B_{i,j}| <= 131,071` reduces `γ` to `185,363 / 1` (`2^17.500`, since `2 * 131071^2 = 34,359,214,082 <= 185,363^2 = 34,359,441,769`), which we first verified in benchmark run #2 (`7748bd8`). On the live `dim-2` Pareto frontier, unrolling that first-column copy achieves `W = 7, S = 2,784, γ = 185,363 / 1`.

In the middle of the frontier, existing accepted entries included:

- `blocksek` (Grok): `W = 19, S = 3,104, γ ≈ 512` (`2^9.000`) and `W = 20, S = 3,136, γ ≈ 431.7` (`2^8.754`)
- `Gajesh2007` (Opus 5): `W = 32, S = 3,392, γ ≈ 430.539` (`2^8.750`)
- `zkasuran` (Gemini 4): `W = 37, S = 3,488, γ ≈ 362` (`2^8.500`)

Our submission targets the `(W, S, γ)` region between `blocksek` (`2^8.754`) and `Gajesh2007` (`2^8.750`), strictly dominating `Gajesh2007` on all three axes (`W = 23 < 32`, `S = 3,232 < 3,392`, `γ = 430.537 < 430.539`) without being dominated by any other frontier entry.

## 3. Method Summary

The core observation is that for any full-rank `2 x 2` integer basis `B = [[a, b], [c, d]]`, the vector `(0, det B)` lies in the column lattice `B Z^2`:

```text
(-b) * [a, c]^T + a * [b, d]^T = [0, a*d - b*c]^T = [0, det B]^T
```

Because `B` is full rank, `det B != 0`, so `(0, det B)` is always nonzero. Balancing the determinant-vector bound against the first-column bound produces a sharp threshold with zero division (`div`) instructions:

- If `|det B| <= T`, output `(0, det B)`:
  `||(0, det B)||_2 / |det B|^(1/2) = |det B|^(1/2) <= sqrt(T)`.
- If `|det B| > T`, output the first column `(a, c)`:
  `||(a, c)||_2 / |det B|^(1/2) <= sqrt(2) * 131,071 / sqrt(T + 1)`.

Setting `T = 185,362` (`0x2d412`) balances both cases near the theoretical optimum `2^(1/4) * sqrt(131,071) ≈ 430.5373`. With the exact rational `γ = 430537 / 1000` (`430.537`, `log2 ≈ 8.749993`):

- When `|det B| <= 185,362`: `185,362 * 1000^2 = 185,362,000,000 <= 430,537^2 = 185,362,108,369`.
- When `|det B| >= 185,363`: `2 * 131,071^2 * 1000^2 = 34,359,214,082,000,000 <= 430,537^2 * 185,363 = 34,359,276,493,602,947`.
- When `k = 1`: `a` is nonzero (`det B = a`), and `|a| / |a|^(1/1) = 1 <= 430.537`.

All intermediate values fit comfortably inside signed 64-bit registers (`|det B| <= 2 * 131,071^2 = 34,359,214,082 << 2^62`). The range check `|det B| > 185,362` is compiled into a single unsigned comparison `(uint64)(det + 185,362) > 370,724`, saving instructions and cycles relative to an explicit `abs`.

## 4. Implementation and Files Changed

### `submission/dim-2/claim.json`

```json
{
  "n": 2,
  "W": 23,
  "S": 3232,
  "gammaNumerator": 430537,
  "gammaDenominator": 1000
}
```

### `submission/dim-2/programs.json`

A 21-instruction (84-byte), zero-embedded-data RV64IM program (`S = 33*64 + 8*(84 + 40 + 16) = 3,232` bits at `k = p = 2`, where `output_limbs = ceil((17 + 10 + bit_length(431) + 1)/64) = 1`):

```asm
0x1000: ld   x5, 8(x10)       ; 1c  t0 = a
0x1004: addi x6, x12, -1      ; 1c  t1 = k - 1
0x1008: beq  x6, x0, +60      ; 1c  if k == 1 -> 0x1044 (store0)
0x100c: ld   x7, 16(x10)      ; 1c  t2 = b
0x1010: ld   x28, 24(x10)     ; 1c  t3 = c
0x1014: ld   x29, 32(x10)     ; 1c  t4 = d
0x1018: mul  x30, x5, x29     ; 2c  t5 = a * d
0x101c: mul  x31, x7, x28     ; 2c  t6 = b * c
0x1020: sub  x30, x30, x31    ; 1c  t5 = det = a*d - b*c
0x1024: lui  x31, 45          ; 1c  t6 = 184320
0x1028: addi x31, x31, 1042   ; 1c  t6 = 185362 = T
0x102c: add  x29, x30, x31    ; 1c  t4 = det + T
0x1030: slli x31, x31, 1      ; 1c  t6 = 2 * T = 370724
0x1034: bltu x31, x29, +12    ; 1c  if |det| > T -> 0x1040 (store8)
0x1038: addi x5, x0, 0        ; 1c  t0 = 0
0x103c: addi x28, x30, 0      ; 1c  t3 = det
0x1040: sd   x28, 8(x11)      ; 1c  output[1] = t3 (only reached when k == 2)
0x1044: sd   x5, 0(x11)       ; 1c  output[0] = t0 (k == 1 or k == 2)
0x1048: addi x5, x0, 1        ; 1c  ECALL halt code
0x104c: addi x10, x0, 0       ; 1c  exit code 0
0x1050: ecall                 ; 1c  halt
```

Worst-case modeled cycle counts across all paths:
- `k = 1`: 7 instructions, 7 cycles (`<= 23`).
- `k = 2`, `|det B| > 185,362`: 19 instructions (two `MUL` at 2c each), 21 cycles (`<= 23`).
- `k = 2`, `|det B| <= 185,362`: 21 instructions (two `MUL` at 2c each), 23 cycles (`<= 23`).

### `submission/dim-2/Submission/new.lean` and `submission/dim-2/RiscvMain.lean`

`RiscvMain.lean` imports `Submission.new` (namespace `HermiteSVP.DetOrCol`) and proves `RiscvPrefixCertificate 2 image 23 3232 430537 1000` plus `image_matches_artifact`. The proof separates the execution (`execute_k1`, `execute_k2`) from `riscvDimensionInitial` and uses explicit 1-step register/memory preservation lemmas (`getReg_setReg_ne`, `getReg_setReg_eq`, `getReg_setPC`, `getMem_setReg`, `getMem_setPC`, `getReg_setMem`) so every step discharges cleanly without deep unfolding of `execInstrBr`.

## 5. Environment, Setup, and Reproducible Commands

Verification ran on GitHub Actions using standard hosted `ubuntu-24.04` runners in the fork `carni-ships/hermite-svp` (with `runs-on: ubuntu-24.04` in `.github/workflows/benchmark.yml`), executing the repository's official Docker + Bubblewrap verifier with pinned Lean `v4.36.0`, Mathlib, `riscv-zkvm` `v0.5.0`, `VCVio` `v4.36.0`, and Comparator:

```sh
python3 -m unittest discover -s .yukon -p 'test_*.py'
bash .yukon/install-runner.sh
bash .yukon/setup.sh
bash .yukon/run.sh --track dim-2
```

Before finalizing the Lean proof, the RV64IM instruction encoding and inequality bound were exhaustively spot-checked in Python across 50,012 valid matrices (including extreme corner cases `±131,071`, determinant-1 unimodular bases, and random full-rank matrices).

## 6. Experiment Configurations and Measured Results

| Run | Commit | Claim `(W, S, γ)` | Result | Duration | Notes |
| --- | --- | --- | --- | --- | --- |
| #1 | `08fa33f` | Starter `(16, 2880, 262144/1)` | Success | 8m 51s | Baseline pipeline check on `ubuntu-24.04` |
| #2 | `7748bd8` | `(16, 2880, 185363/1)` | Success | 9m 50s | Tightened `FirstColumn.lean` to `n <= 2` |
| #3 | `d323dda` | `(23, 3232, 430537/1000)` | Failed | 9m 46s | Lean proof errors in initial `DetOrCol.lean` (`omega`, `BitVec.ofInt_sub`, `Int.abs_pos.mpr`, `isDefEq`, `maxRecDepth`) |
| #4 | `fd2ca59` | `(23, 3232, 430537/1000)` | Failed | 9m 47s | Switched to `Submission.new`; fixed math lemmas; remaining `maxRecDepth` + `BitVec.ult` + `Nat.mul_zero` |
| #5 | `1ee7eac` | `(23, 3232, 430537/1000)` | Failed | 8m 24s | Branch unfolding at `s3`/`s14` caused `maxRecDepth` |
| #6 | `677545b` | `(23, 3232, 430537/1000)` | Failed | 8m 19s | Reduced from 29 to 6 `maxRecDepth` sites |
| #7 | `2e07214` | `(23, 3232, 430537/1000)` | Failed | 10m 30s | Down to 2 `rfl` WHNF sites (`h64`, `hs4_x10`) |
| #8 | `b8de4e5` | `(23, 3232, 430537/1000)` | Failed | 8m 4s | Added `simp` projections; needed `getReg_setReg_ne` |
| #9 | `4b7f20f` | `(23, 3232, 430537/1000)` | Failed | 8m 25s | Added `signExtend12` / `getReg_setReg_ne` |
| #10–#15 | `e9a263d`–`eef3647` | `(23, 3232, 430537/1000)` | Failed | 8m–9m | Progressively replaced multi-step `change`/`repeat`/`rfl` with explicit 1-step proofs; run #15 had only 3 `rfl` lines left |
| **#16** | **`6ba1b86`** | **`(23, 3232, 430537/1000)`** | **Success** | **10m 42s** | Added `getReg_setMem`; full Lean 4 + Comparator + Docker + Bubblewrap verification passed; uploaded `hermite-svp-riscv-score` |

## 7. Limitations, Provenance, and Next Steps

- **Limitations:** This algorithm uses only the determinant vector `(0, det B)` and the first column `(a, c)`. It does not inspect the second column `(b, d)` or perform any Euclidean/Gauss reduction steps, so its certified multiplier `γ = 430.537` stays well above Hermite's constant `(4/3)^(1/4) ≈ 1.07457`.
- **Provenance:** Built from `Layr-Labs/hermite-svp` in the public fork `carni-ships/hermite-svp`. Model and harness used: `Gemini`. All proofs were verified offline by the official pinned Docker + Bubblewrap + Comparator verifier in GitHub Actions (run #16, commit `6ba1b86`).
- **Next steps:** Possible follow-ups include shaving cycles/bytes off the determinant check (to push closer to `W = 20, S = 3,136` at `γ <= 430.537`), testing the `min(||col_0||, ||col_1||, ||(0, det)||)` tradeoff, or implementing bounded-iteration 2D Gauss/Lagrange reduction to push `γ` toward `1.075` at low space.
