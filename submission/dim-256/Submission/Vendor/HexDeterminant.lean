/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Submission.Vendor.HexDeterminant.Leibniz
public import Submission.Vendor.HexDeterminant.Enumeration
public import Submission.Vendor.HexDeterminant.Minor
public import Submission.Vendor.HexDeterminant.LastRow
public import Submission.Vendor.HexDeterminant.Permutation
public import Submission.Vendor.HexDeterminant.RowOps
public import Submission.Vendor.HexDeterminant.ColumnLinear
public import Submission.Vendor.HexDeterminant.Laplace
public import Submission.Vendor.HexDeterminant.CauchyBinet
public import Submission.Vendor.HexDeterminant.Triangular
public import Submission.Vendor.HexDeterminant.Gram
public import Submission.Vendor.HexDeterminant.Adjugate
public import Submission.Vendor.HexDeterminant.Plucker

set_option autoImplicit true

public section

/-!
Determinant routines for `hex-determinant`: the generic Leibniz-formula
determinant for dense square matrices, the determinant behaviour of elementary
row/column operations, cofactor/adjugate theory, column-tuple (Cauchy-Binet)
expansion, and the two-row Plücker / Desnanot-Jacobi identities. The development
is split by subject across `HexDeterminant/*`; this module re-exports them.
-/
