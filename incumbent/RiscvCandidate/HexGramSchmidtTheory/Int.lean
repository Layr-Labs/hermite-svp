/- Vendored for the Hermite-SVP submission from kim-em/hex-dev, commit
5961ba6f40dc566ddb8a50e8cc6266f144a4882b. Original source: HexGramSchmidtTheory/Int.lean.
Original Apache-2.0 copyright and license notice are preserved below.
Imports are relocated under RiscvCandidate; declarations retain upstream names. -/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import RiscvCandidate.HexGramSchmidtTheory.Int.GramDet
public import RiscvCandidate.HexGramSchmidtTheory.Int.Augmented
public import RiscvCandidate.HexGramSchmidtTheory.Int.Swap
public import RiscvCandidate.HexGramSchmidtTheory.Int.RowAdd

public section

-- Upstream uses Lean's default implicit-parameter inference.
set_option autoImplicit true

/-!
Mathlib correspondence for the integer Gram-determinant / scaled-coefficient
surface, split by subject across `HexGramSchmidtTheory/Int/*`: the
`gramDet_eq_prod_normSq` helpers (`GramDet`), the augmented-Gram determinantal
identification (`Augmented`), the adjacent-swap pivot product (`Swap`), and the
row-add / scaledCoeffs-update / independence / singular-prefix lemmas
(`RowAdd`). This module re-exports them.
-/
