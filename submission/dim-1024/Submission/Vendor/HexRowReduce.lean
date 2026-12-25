/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Submission.Vendor.HexRowReduce.RowEchelon
public import Submission.Vendor.HexRowReduce.Pivot
public import Submission.Vendor.HexRowReduce.Loop
public import Submission.Vendor.HexRowReduce.Span
public import Submission.Vendor.HexRowReduce.Nullspace
public import Submission.Vendor.HexRowReduce.Api
public import Submission.Vendor.HexRowReduce.Inverse
public import Submission.Vendor.HexRowReduce.Solve
public import Submission.Vendor.HexRowReduce.Kernel
public import Submission.Vendor.HexRowReduce.Witness

set_option autoImplicit true

public section

/-!
The `HexRowReduce` library: executable row reduction for the dense
matrices of `HexMatrix`. It re-exports the elementary-operation algebra and
echelon contracts (`RowEchelon`), the pivot search and column elimination
(`Pivot`), the `rowReduce` loop and its correctness (`Loop`), and the row-span
and nullspace APIs (`Span`, `Nullspace`, `Api`), and field inversion and complete
affine solving with inconsistency certificates (`Inverse`, `Solve`).
-/
