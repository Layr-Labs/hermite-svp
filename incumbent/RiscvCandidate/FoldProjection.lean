import Mathlib.Tactic

/-! Projection invariants for instruction lists, avoiding expansion of entire states. -/

namespace HermiteSVP.RiscvCandidate

theorem foldl_projection {α β γ : Type} (step : α → β → α) (view : α → γ)
    (instructions : List β) (initial : α)
    (preserves : ∀ instruction ∈ instructions, ∀ state,
      view (step state instruction) = view state) :
    view (instructions.foldl step initial) = view initial := by
  induction instructions generalizing initial with
  | nil => rfl
  | cons instruction rest ih =>
      rw [List.foldl_cons, ih (step initial instruction)
        (fun next member => preserves next (by simp [member])),
        preserves instruction (by simp) initial]

end HermiteSVP.RiscvCandidate
