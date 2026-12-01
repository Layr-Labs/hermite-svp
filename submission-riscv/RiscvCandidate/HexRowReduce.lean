/- Vendored for the Hermite-SVP submission from kim-em/hex-dev, commit
5961ba6f40dc566ddb8a50e8cc6266f144a4882b. Original source: HexRowReduce.lean.
Original Apache-2.0 copyright and license notice are preserved below.
Imports are relocated under RiscvCandidate; declarations retain upstream names. -/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import RiscvCandidate.HexRowReduce.RowEchelon
public import RiscvCandidate.HexRowReduce.Pivot
public import RiscvCandidate.HexRowReduce.Loop
public import RiscvCandidate.HexRowReduce.Span
public import RiscvCandidate.HexRowReduce.Nullspace
public import RiscvCandidate.HexRowReduce.Api
public import RiscvCandidate.HexRowReduce.Inverse
public import RiscvCandidate.HexRowReduce.Solve
public import RiscvCandidate.HexRowReduce.Kernel
public import RiscvCandidate.HexRowReduce.Witness

public section

-- Upstream uses Lean's default implicit-parameter inference.
set_option autoImplicit true

/-!
The `HexRowReduce` library: executable row reduction for the dense
matrices of `HexMatrix`. It re-exports the elementary-operation algebra and
echelon contracts (`RowEchelon`), the pivot search and column elimination
(`Pivot`), the `rowReduce` loop and its correctness (`Loop`), and the row-span
and nullspace APIs (`Span`, `Nullspace`, `Api`), and field inversion and complete
affine solving with inconsistency certificates (`Inverse`, `Solve`).
-/
