import TuringCandidate.Prog
import TuringCandidate.Interp
import TuringCandidate.MicroCompile

/-!
# The microprogram is closed and fits the state limit

`MStmt.Closed` is checked through a Boolean function evaluated by the kernel.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

def MStmt.closedB : MStmt → Bool
  | .act _ => true
  | .seq a b => a.closedB && b.closedB
  | .ite _ a b => a.closedB && b.closedB
  | .while _ b => b.closedB
  | .auto k δ =>
    decide (0 < k) && (List.range k).all fun q => (List.range 27).all fun i =>
      match (δ q (tripleOf i)).2 with
      | none => true
      | some q' => decide (q' < k)

theorem tripleOf_surj (tr : Sym3) : ∃ i < 27, tripleOf i = tr := by
  obtain ⟨a, b, c⟩ := tr
  refine ⟨9 * symCode a + 3 * symCode b + symCode c, ?_, ?_⟩ <;>
    cases a <;> cases b <;> cases c <;> decide

theorem MStmt.closedB_sound : ∀ s : MStmt, s.closedB = true → s.Closed
  | .act _, _ => trivial
  | .seq a b, h => by
    simp only [MStmt.closedB, Bool.and_eq_true] at h
    exact ⟨closedB_sound a h.1, closedB_sound b h.2⟩
  | .ite _ a b, h => by
    simp only [MStmt.closedB, Bool.and_eq_true] at h
    exact ⟨closedB_sound a h.1, closedB_sound b h.2⟩
  | .while _ b, h => by
    simp only [MStmt.closedB] at h
    exact closedB_sound b h
  | .auto k δ, h => by
    simp only [MStmt.closedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    refine ⟨h.1, fun q hq tr q' hq' => ?_⟩
    obtain ⟨i, hi, rfl⟩ := tripleOf_surj tr
    have := h.2 q hq i hi
    rw [hq'] at this
    simpa using this

theorem machine_closed : (Mc.machine vmProgram).Closed :=
  MStmt.closedB_sound _ (by decide +kernel)

theorem machine_size : (Mc.machine vmProgram).size = 3817 := by decide +kernel

end HermiteSVP.Candidate
