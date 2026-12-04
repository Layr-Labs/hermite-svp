/- Vendored for the Hermite-SVP submission from kim-em/hex-dev, commit
5961ba6f40dc566ddb8a50e8cc6266f144a4882b. Original source: HexGramSchmidt.lean.
Original Apache-2.0 copyright and license notice are preserved below.
Imports are relocated under RiscvCandidate; declarations retain upstream names. -/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import RiscvCandidate.HexGramSchmidt.Basic
public import RiscvCandidate.HexGramSchmidt.Int
public import RiscvCandidate.HexGramSchmidt.Update

public section

-- Upstream uses Lean's default implicit-parameter inference.
set_option autoImplicit true
