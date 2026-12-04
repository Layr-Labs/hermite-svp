/- Vendored for the Hermite-SVP submission from kim-em/hex-dev, commit
5961ba6f40dc566ddb8a50e8cc6266f144a4882b. Original source: HexRowReduce/RowEchelon.lean.
Original Apache-2.0 copyright and license notice are preserved below.
Imports are relocated under RiscvCandidate; declarations retain upstream names. -/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import RiscvCandidate.HexRowReduce.RowEchelon.Elementary
public import RiscvCandidate.HexRowReduce.RowEchelon.Contracts

public section

-- Upstream uses Lean's default implicit-parameter inference.
set_option autoImplicit true

/-!
Elementary row/column-operation algebra (`Elementary`) and the echelon-form data
and contracts (`Contracts`). This module re-exports them.
-/
