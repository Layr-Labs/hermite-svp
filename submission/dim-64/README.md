# Certified RV64IM Fixed-Point `SlideDual-64` (`dim-64`)

This submission certifies a deterministic 3,523-instruction RV64IM Hermite-SVP
solver for `dim-64` covering every `1 <= k <= p <= 64` and every eligible basis
`RiscvDimensionInput p basis`, with `P = 384`-bit fixed-point Cholesky arithmetic
(`FP_L_B = 2`, `FP_L_BTMP = 5`, `FP_L_MU = 7`, `FP_L_W = 14`):

- **Certified length multiplier (`gamma`)**: `29331663 / 10000000 = 2.9331663`
- **Peak space (`S`)**: `2,962,592` bits (`370,324` bytes)
- **Worst-case cycles (`W`)**: `558,661,011,721,079,376,510,453,706,111,354,293,428`
  (`~5.587e38`)

## Key design

1. **2-level Self-Dual SlideDual (`19 -> 38 -> 64`)** with a split direct-step
   threshold (`2046/2047` for `q > 38`, `2031/2047` for `q <= 38`), `c = 7`
   pure-LLL Chernoff certificates, a degree-79 Cohn-Elkies `d = 64` SOS
   certificate (`gNum = 859924`), and tighter 80-leaf Level-2 secant bundles
   (`nodeCapL2 = 502308776535215077504301734391374`).
2. **Compact dual-mode scratch layout (`FP_DUAL_Q = 38`)**: recursive dual-mode
   direct-step frames only ever run on blocks of length at most 38, so the dual
   Cholesky/enumeration buffers (`dualB`, `dualD`, `dualMu`, `dualEb`) are sized
   for `q <= 38` while the primal/top-level arrays retain `FP_MAX_Q = 64`.
   This reduces peak certified space from `3,968,480` to `2,962,592` bits
   without increasing `W` or `gamma`.
3. **Fixed-point Cholesky + relative sublattice-volume fuel bounds**: certified
   `M_sq_0 = 2^204`, `S1 = 2^106`, and `397/400` LLL potential-drop fuel
   certificates for all `1 <= k <= 64`.
4. **Tightened Chernoff enumeration node bound**: all secant leaves carry
   `c >= 3` and `fZ 0 <= 11/10`, reducing the certified per-node child count
   from `7` to `6` and cutting the Level-2 worst-case cycle bound from
   `~1.065e39` to `~5.587e38`.

## Proof and verification

The certificate uses only standard Lean foundations and contains no `sorry`,
`admit`, `axiom`, `native_decide`, `implemented_by`, or `unsafe`. It is built
and checked in the challenge's detached Colab Lean workspace via `eval.py` /
`nanoclimb-eval`, with `programs.json` regenerated into the RV64IM artifact and
`claim.json` matching `RiscvMain.lean` exactly.
