/- Vendored for the Hermite-SVP submission from kim-em/hex-dev, commit
5961ba6f40dc566ddb8a50e8cc6266f144a4882b. Original source: HexDeterminant.lean.
Original Apache-2.0 copyright and license notice are preserved below.
Imports are relocated under RiscvCandidate; declarations retain upstream names. -/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import RiscvCandidate.HexDeterminant.Leibniz
public import RiscvCandidate.HexDeterminant.Enumeration
public import RiscvCandidate.HexDeterminant.Minor
public import RiscvCandidate.HexDeterminant.LastRow
public import RiscvCandidate.HexDeterminant.Permutation
public import RiscvCandidate.HexDeterminant.RowOps
public import RiscvCandidate.HexDeterminant.ColumnLinear
public import RiscvCandidate.HexDeterminant.Laplace
public import RiscvCandidate.HexDeterminant.CauchyBinet
public import RiscvCandidate.HexDeterminant.Triangular
public import RiscvCandidate.HexDeterminant.Gram
public import RiscvCandidate.HexDeterminant.Adjugate
public import RiscvCandidate.HexDeterminant.Plucker

public section

-- Upstream uses Lean's default implicit-parameter inference.
set_option autoImplicit true

/-!
Determinant routines for `hex-determinant`: the generic Leibniz-formula
determinant for dense square matrices, the determinant behaviour of elementary
row/column operations, cofactor/adjugate theory, column-tuple (Cauchy-Binet)
expansion, and the two-row Plücker / Desnanot-Jacobi identities. The development
is split by subject across `HexDeterminant/*`; this module re-exports them.
-/
