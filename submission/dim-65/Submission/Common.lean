import Submission.Common.SliceAt
import Submission.Common.MemLib
import Submission.Common.StepLib
import Submission.Common.Mac64x128
import Submission.Common.BigIntLeaf
import Submission.Common.BigIntCmp
import Submission.Common.BigIntMul
import Submission.Common.Isqrt64
import Submission.Common.BigIntIsqrt

/-!
# Submission.Common Umbrella Module

Re-exports the relocatable RV64IM foundation:
- `Submission.Common.SliceAt`: `pcAt`, `SliceAt`, verified RV64IM encoder `encodeInstr?` /
  `encodeProgram`, `decode_encodeInstr?`, `sliceAt_of_encodeProgram`, `relBranchOff` / `relJalOff`.
- `Submission.Common.StepLib`: `rdW`, `getU`, `getS`, `MemOnlyIn`, `MemExcept`, `BufOk`,
  `GuardedRuns`, `GuardedRunsLe` (`thenDo`, `loop_up`, `loop_down`, `loop_while`), exact RV64M/shift
  arithmetic lemmas, and specialized 1-step lemmas for all 38 core RV64IM instructions.
- `Submission.Common.Mac64x128`: relocatable 64×128→192 signed MAC (`mac64x128Code`) and
  centered round-shift (`roundShift192Code`).
- `Submission.Common.BigIntLeaf`: relocatable multi-limb `biZero`, `biCopy`, `biAdd`, `biSub`,
  `biNeg`, `biCmpU`, `biCmpS`.
- `Submission.Common.BigIntMul`: relocatable unsigned & signed `L × L → 2L` multiply
  (`biMulUCode`, `biMulSCode`, zero scratch/header).
- `Submission.Common.BigIntIsqrt`: relocatable 64-bit (`isqrt64Code`) and multi-limb `2L → L`
  restoring integer square root (`biIsqrtCode`).
-/
