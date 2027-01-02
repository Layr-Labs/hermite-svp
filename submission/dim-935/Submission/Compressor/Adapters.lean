import Submission.Compressor.Adapters.YukonFormat
import Submission.Compressor.Adapters.StridedWindow
import Submission.Compressor.Adapters.PrimalMega
import Submission.Compressor.Adapters.DualMega
import Submission.Compressor.Adapters.BareissConvert
import Submission.Compressor.Adapters.PrimalEuclid
import Submission.Compressor.Adapters.DualEuclid
import Submission.Compressor.Adapters.BlockLift

/-!
# Drop-In Host Adapters (`Compressor.Adapters`)

Umbrella module re-exporting all 35 formally verified, 100%-relocatable RV64IM adapter
modules bridging the audited core suite (`Compressor.{Common,Babai,Primal,Dual,Integration}`)
to Yukon host programs (`fe0049483` / `Challenge.lean` / `CellLayout64`):

1. **`YukonFormat`** (`JalrWrap`, `YukonFormat`): uniform `JALR x0, ra, 0` ABI wrappers
   (`IsFullCalleeSaved`: `sp + ra, s0..s11`, zero stack) and `Challenge.lean`
   `dimensionInputWord` / `riscvDimensionOutput` exact formatter (`formatYukonInputCode`, 35w).
2. **`StridedWindow`** (`StridedCompRoundCore`, `StridedCompRoundSteps`, `StridedMatrixPrep`,
   `StridedWindow`): zero-copy strided `[a, a+k)` triangular rounding and dual prep kernels
   (`compRoundTriStridedCode` 369w, `dualReverseWStridedCode` 31w, `dualPrepULoStridedCode` 66w).
3. **`PrimalMega` & `DualMega`** (`PrimalMegaCompressCore`, `PrimalMegaCompress`, `PrimalMega`,
   `DualAMegaCore`, `DualAMega`, `DualBMegaCore`, `DualBMegaCompress`, `DualBMega`, `DualMega`):
   2-call `JALR x0, ra, 0` Mega-wrappers for Primal (1,908w), uniform Babai (357w), Dual Mode A
   (1,396w), and Dual Mode B (2,084w) with all `2³` feature-flag combinations and E2E HSVP transfer.
4. **`BareissConvert`** (`BareissMath`, `Digit32Unpack`, `BareissDivRound`, `BareissCellCore`,
   `BareissCellConvert`, `BareissConvertCore`, `BareissConvert`): `CellLayout64` `Digit32 → uint64`
   unpacker (`digit32UnpackCode` 37w), half-ULP rounded division (`bareissDivRoundSCode` 242w),
   and strided Bareiss `(D_r, ν) → (D, MU)` converters (`bareissToCholeskyCode` 361w,
   `cellLayout64ToCholeskyCode` 411w).
5. **`PrimalEuclid` & `DualEuclid`** (`EuclidMathCore`, `EuclidMath`, `EuclidFrame`,
   `EuclidRowOps`, `EuclidAddmul`, `PrimalEuclidCore`, `PrimalEuclid`, `DualEuclidCore`,
   `DualEuclid`): decoupled row-basis unimodular inserters with zero-blowup Sorting-GCD for dual
   (`primalEuclidCode` 551w, `dualEuclidCode` 579w; 0 hardware `DIV`/`REM`).
6. **`BlockLift`** (`BlockLiftMath`, `BlockLiftFromZred`, `BlockLiftWrow`, `BlockLift`):
   optional `Dual-HKZ[0, m)` block-unimodular lift (`dualBlockLiftFromZredCode` 611w,
   `dualBlockWrowFromVinvCode` 138w with 112 B scratch, `dualBlockApplyWrowCode` 260w;
   1,009w bundle) with full `(1 ± η)` dual/primal GS profile & covolume transfer.
-/
