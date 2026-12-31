import Submission.Compressor.Common.SliceAt
import Submission.Compressor.Common.MemLib
import Submission.Compressor.Common.StepLib
import Submission.Compressor.Common.Mac64x128
import Submission.Compressor.Common.BigIntLeaf
import Submission.Compressor.Common.BigIntCmp
import Submission.Compressor.Common.BigIntMul
import Submission.Compressor.Common.Isqrt64
import Submission.Compressor.Common.BigIntIsqrt

/-!
# Compressor.Common Umbrella Module

Re-exports the relocatable RV64IM foundation:
- `Compressor.Common.SliceAt`: `pcAt`, `SliceAt`, verified RV64IM encoder `encodeInstr?` /
  `encodeProgram`, `decode_encodeInstr?`, `sliceAt_of_encodeProgram`, `relBranchOff` / `relJalOff`.
- `Compressor.Common.StepLib`: `rdW`, `getU`, `getS`, `MemOnlyIn`, `MemExcept`, `BufOk`,
  `GuardedRuns`, `GuardedRunsLe` (`thenDo`, `loop_up`, `loop_down`, `loop_while`), exact RV64M/shift
  arithmetic lemmas, and specialized 1-step lemmas for all 38 core RV64IM instructions.
- `Compressor.Common.Mac64x128`: relocatable 64×128→192 signed MAC (`mac64x128Code`) and
  centered round-shift (`roundShift192Code`).
- `Compressor.Common.BigIntLeaf`: relocatable multi-limb `biZero`, `biCopy`, `biAdd`, `biSub`,
  `biNeg`, `biCmpU`, `biCmpS`.
- `Compressor.Common.BigIntMul`: relocatable unsigned & signed `L × L → 2L` multiply
  (`biMulUCode`, `biMulSCode`, zero scratch/header).
- `Compressor.Common.BigIntIsqrt`: relocatable 64-bit (`isqrt64Code`) and multi-limb `2L → L`
  restoring integer square root (`biIsqrtCode`).
-/
