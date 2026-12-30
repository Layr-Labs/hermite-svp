import Submission.BkzMath.CohnElkiesFast
import Lean

/-! Compact source representation for the integer SOS witnesses.
The macros expand to ordinary integer literals before elaboration. The existing
certificate checker still verifies every coefficient and all SOS inequalities. -/

namespace HermiteSVP.Bkz.CohnElkiesPacked

open Lean
open HermiteSVP.Bkz.CohnElkiesFast

private def digit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'Z' then some (36 + c.toNat - 'A'.toNat)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

private def parseMagnitude (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
    cs.foldlM (fun acc c => do return 64 * acc + (← digit c)) 0

private def parseAtom (cs : List Char) : Option Nat :=
  let (m, rest) := cs.span (· != '@')
  match rest with
  | [] => parseMagnitude m
  | '@' :: sh => do
    let mv ← parseMagnitude m
    let sv ← parseMagnitude sh
    return mv <<< sv
  | _ => none

private def parseInt (s : String) : Option Int :=
  match s.toList with
  | '-' :: cs => (parseAtom cs).map fun n => -(Int.ofNat n)
  | cs => (parseAtom cs).map Int.ofNat

private def parseList (s : String) : Option (List Int) :=
  if s.isEmpty then some []
  else (s.splitOn ",").mapM parseInt

private def termOfInt (z : Int) : MacroM (TSyntax `term) := do
  let lit : TSyntax `term := ⟨Syntax.mkNumLit (toString z.natAbs)⟩
  if z < 0 then `(-$lit) else pure lit

private def listTerm (zs : List Int) : MacroM (TSyntax `term) := do
  let terms ← zs.toArray.mapM termOfInt
  `([$terms,*])

macro "ceList%" s:str : term => do
  let some zs := parseList s.getString | Macro.throwErrorAt s "invalid packed coefficient list"
  listTerm zs

macro "ceSlim%" d:num u:num v:num p:num q:num a:str wp:term:max wqr:term:max wql:term:max : term => do
  let some zs := parseList a.getString | Macro.throwErrorAt a "invalid packed Laguerre coefficients"
  let (ps, qs) := buildLagNat d.getNat zs
  let aa ← listTerm zs
  let pa ← listTerm ps
  let qa ← listTerm qs
  `(⟨$d, $u, $v, $p, $q, $aa, $pa, $qa, $wp, $wqr, $wql⟩)

end HermiteSVP.Bkz.CohnElkiesPacked
