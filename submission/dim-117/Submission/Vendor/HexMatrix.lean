/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Submission.Vendor.HexMatrix.Basic
public import Submission.Vendor.HexMatrix.Notation
public import Submission.Vendor.HexMatrix.Vector.Insert
public import Submission.Vendor.HexMatrix.DotProduct
public import Submission.Vendor.HexMatrix.Block
public import Submission.Vendor.HexMatrix.MatrixAlgebra
public import Submission.Vendor.HexMatrix.Winograd
public import Submission.Vendor.HexMatrix.Elementary
public import Submission.Vendor.HexMatrix.ElementaryAlgebra
public import Submission.Vendor.HexMatrix.Diagonal
public import Submission.Vendor.HexMatrix.Submatrix
public import Submission.Vendor.HexMatrix.Pad
public import Submission.Vendor.HexMatrix.Region
public import Submission.Vendor.HexMatrix.Strassen
public import Submission.Vendor.HexMatrix.Gram
public import Submission.Vendor.HexMatrix.Lattice
public import Submission.Vendor.HexMatrix.Certificate
public import Submission.Vendor.HexMatrix.Packed
public import Submission.Vendor.HexMatrix.Lists
public import Submission.Vendor.HexMatrix.Scaled

set_option autoImplicit true

public section

/-!
The `HexMatrix` library exposes the dense matrix core: the `Vector`-based
matrix representation, basic vector helpers, the dot product, dense matrix
algebra, elementary row/column operations, and submatrix/Gram helpers. The
row-echelon transforms, determinant APIs, and the executable Bareiss algorithm
live in the `HexRowReduce`, `HexDeterminant`, and `HexBareiss` libraries.
-/
