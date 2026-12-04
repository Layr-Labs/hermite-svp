/- Vendored for the Hermite-SVP submission from kim-em/hex-dev, commit
5961ba6f40dc566ddb8a50e8cc6266f144a4882b. Original source: HexGramSchmidt/Int.lean.
Original Apache-2.0 copyright and license notice are preserved below.
Imports are relocated under RiscvCandidate; declarations retain upstream names. -/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import RiscvCandidate.HexGramSchmidt.Int.Core
public import RiscvCandidate.HexGramSchmidt.Int.Scaled
public import RiscvCandidate.HexGramSchmidt.Int.Canonical
public import RiscvCandidate.HexGramSchmidt.Int.Invariant
public import RiscvCandidate.HexGramSchmidt.Int.Correspondence
public import RiscvCandidate.HexGramSchmidt.Int.Combination

public section

-- Upstream uses Lean's default implicit-parameter inference.
set_option autoImplicit true

/-!
Executable Gram-determinant and scaled-coefficient surface for
`hex-gram-schmidt`, split by subject across `HexGramSchmidt/Int/*`: array/loop
machinery (`Core`), the scaled-coefficient and Gram-determinant surface
(`Scaled`), the canonical-coefficient predicate (`Canonical`), its Bareiss
row-invariant proofs (`Invariant`), the scaledCoeffRows correspondence
(`Correspondence`), and the integer row-combination support (`Combination`).
This module re-exports them.
-/
