/- Vendored for the Hermite-SVP submission from kim-em/hex-dev, commit
5961ba6f40dc566ddb8a50e8cc6266f144a4882b. Original source: HexGramSchmidt/Basic.lean.
Original Apache-2.0 copyright and license notice are preserved below.
Imports are relocated under RiscvCandidate; declarations retain upstream names. -/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import RiscvCandidate.HexGramSchmidt.Basic.Kernel
public import RiscvCandidate.HexGramSchmidt.Basic.Linearity
public import RiscvCandidate.HexGramSchmidt.Basic.Rat
public import RiscvCandidate.HexGramSchmidt.Basic.IntCast

public section

-- Upstream uses Lean's default implicit-parameter inference.
set_option autoImplicit true

/-!
Integer Gram-Schmidt core for `hex-gram-schmidt`: the executable/noncomputable
basis and coefficient construction, its linearity and span/orthogonality
support, the rational-valued API, and the integer-cast layer. Split by subject
across `HexGramSchmidt/Basic/*`; this module re-exports them.
-/
