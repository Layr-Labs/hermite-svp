/- Vendored for the Hermite-SVP submission from kim-em/hex-dev, commit
5961ba6f40dc566ddb8a50e8cc6266f144a4882b. Original source: HexBasic.lean.
Original Apache-2.0 copyright and license notice are preserved below.
Imports are relocated under RiscvCandidate; declarations retain upstream names. -/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import RiscvCandidate.HexBasic.ArrayDecEq
public import RiscvCandidate.HexBasic.ExactDiv
public import RiscvCandidate.HexBasic.ExtTreeMap
public import RiscvCandidate.HexBasic.Kernel
public import RiscvCandidate.HexBasic.Fold
public import RiscvCandidate.HexBasic.List
public import RiscvCandidate.HexBasic.OfFn
public import RiscvCandidate.HexBasic.Sort
public import RiscvCandidate.HexBasic.Rand
public import RiscvCandidate.HexBasic.Vector.Modify

public section

-- Upstream uses Lean's default implicit-parameter inference.
set_option autoImplicit true

/-!
`HexBasic` is the lowest Mathlib-free `hex` library: a home for small,
general-purpose helpers that clearly belong in the standard library and are
reproduced here so the library remains Mathlib-free. It provides reusable
`ExtTreeMap` merge/traversal operations, the shared
`List.foldl` algebra (`HexBasic.Fold`), reusable list lemmas (`HexBasic.List`),
the `Batteries` list lemmas reproduced in `HexBasic.ListShim`, the
`Vector.modify` update helper, and
kernel-reducible `Array`/`Vector` equality (`HexBasic.ArrayDecEq`) and
`ofFn` (`HexBasic.OfFn`).

It also holds the shared exact-division contract (`HexBasic.ExactDiv`): the
total `exactDiv` wrapper with deterministic division by zero, the
`ExactDivLaws` package, and the coefficient-independent cancellation lemmas
that the fraction-free algorithms in `hex-resultant`, `hex-mv-gcd` and
`hex-poly-smith` share. (`hex-bareiss` solves the same problem one layer down,
against `HexArith.Int.exactDiv` on a fixed carrier, and does not depend on this
library.)
-/
