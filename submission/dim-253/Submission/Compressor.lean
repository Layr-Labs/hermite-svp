import Submission.Compressor.Common
import Submission.Compressor.Babai.Contract
import Submission.Compressor.Primal.Contract
import Submission.Compressor.Dual.Contract
import Submission.Compressor.Integration.DropInDemo
import Submission.Compressor.Integration.DropInDual
import Submission.Compressor.Adapters

/-!
# Yukon Modular Lattice & Babai Compressor Suite (`Compressor`)

Umbrella entrypoint re-exporting all three formally verified, 100%-relocatable RV64IM
compressor libraries and the drop-in integration layer:

- **`Compressor.Common`**: relocatable `SliceAt` + `encodeProgram`, `BufOk` / `MemOnlyIn` /
  `MemExcept` memory safety, and verified multi-limb BigInt arithmetic (`BigIntLeaf`,
  `BigIntMul`, `BigIntIsqrt`, `BigIntDiv`).
- **`Compressor.Babai.Contract`**: **Project 3 — Babai Vector Compression (`2M-Adapt`)**
  (`babaiInitCode` 115 + `babaiEncodeCode` 120 + `babaiDecodeCode` 122 = `357` instrs).
- **`Compressor.Primal.Contract`**: **Project 1 — Primal Basis Compression**
  (`primalPipelineCode` = `1,555` instrs across all 7 stages: `prefixSelect`, `diagIsqrt`,
  `diagFloorMax`, `diagScale`, `compRoundTri`, `triBacksub`, `primalLiftVec`).
- **`Compressor.Dual.Contract`**: **Project 2 — Dual Basis Compression**
  (`modeACodeBundle` 1,198 + `modeBCodeBundle` 1,414 + `modeCSelectCode` 142 = `2,754` instrs,
  0 hardware `DIV`/`REM` ops, compact `int16_t` `U ∈ SL_k(ℤ)`).
- **`Compressor.Integration.DropInDemo`** & **`Compressor.Integration.DropInDual`**:
  zero-edit drop-in splicing combinators (`sliceAt_embed`, `FullSuiteSlices.of_embed`),
  single unified 4,685-instruction `fullSuiteImage`, executable `demoCallerStub` `execute`
  proof, composed Primal + Babai `(1) + (2)` theorem, and shared `compRoundTriCode` deduplication.
- **`Compressor.Adapters`**:
  35 formally verified, 100%-relocatable `JALR x0, ra, 0` host adapters (`YukonFormat`,
  `StridedWindow`, `PrimalMega`/`DualMega`, `BareissConvert`/`Digit32Unpack`,
  `PrimalEuclid`/`DualEuclid` with Sorting-GCD, and `BlockLift`).
-/
