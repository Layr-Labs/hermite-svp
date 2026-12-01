/- Vendored for the Hermite-SVP submission from kim-em/hex-dev, commit
5961ba6f40dc566ddb8a50e8cc6266f144a4882b. Original source: HexMatrix.lean.
Original Apache-2.0 copyright and license notice are preserved below.
Imports are relocated under RiscvCandidate; declarations retain upstream names. -/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import RiscvCandidate.HexMatrix.Basic
public import RiscvCandidate.HexMatrix.Notation
public import RiscvCandidate.HexMatrix.Vector.Insert
public import RiscvCandidate.HexMatrix.DotProduct
public import RiscvCandidate.HexMatrix.Block
public import RiscvCandidate.HexMatrix.MatrixAlgebra
public import RiscvCandidate.HexMatrix.Winograd
public import RiscvCandidate.HexMatrix.Elementary
public import RiscvCandidate.HexMatrix.ElementaryAlgebra
public import RiscvCandidate.HexMatrix.Diagonal
public import RiscvCandidate.HexMatrix.Submatrix
public import RiscvCandidate.HexMatrix.Pad
public import RiscvCandidate.HexMatrix.Region
public import RiscvCandidate.HexMatrix.Strassen
public import RiscvCandidate.HexMatrix.Gram
public import RiscvCandidate.HexMatrix.Lattice
public import RiscvCandidate.HexMatrix.Certificate
public import RiscvCandidate.HexMatrix.Packed
public import RiscvCandidate.HexMatrix.Lists
public import RiscvCandidate.HexMatrix.Scaled

public section

-- Upstream uses Lean's default implicit-parameter inference.
set_option autoImplicit true

/-!
The `HexMatrix` library exposes the dense matrix core: the `Vector`-based
matrix representation, basic vector helpers, the dot product, dense matrix
algebra, elementary row/column operations, and submatrix/Gram helpers. The
row-echelon transforms, determinant APIs, and the executable Bareiss algorithm
live in the `HexRowReduce`, `HexDeterminant`, and `HexBareiss` libraries.
-/
