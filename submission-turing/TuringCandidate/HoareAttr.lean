import Mathlib.Tactic.Attr.Register

/-!
# The `hoare` simp set

`simp [hoare]` (or `simp only [hoare]`) symbolically executes straight-line code in a
`Run` goal and normalizes reads of updated states. The lemmas are tagged in `Hoare.lean`;
the attribute has to be declared in a separate file.
-/

/-- Simp set for symbolic execution of the structured language (see `Hoare.lean`). -/
register_simp_attr hoare
