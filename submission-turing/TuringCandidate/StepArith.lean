import TuringCandidate.StepMem
import TuringCandidate.Adder

/-!
# The arithmetic opcodes `add` and `sub`

Both are the read skeleton `exec_readOp` (see `StepMem5`) with `found := adder neg ;;
normalize` (`exec_addNorm`, from `Adder`) and `missing := nop`. Like the other reading
opcodes they are stated with the log invariant `LogOK` (`StepSpecOK`).
-/

namespace HermiteSVP.Candidate

open HermiteSVP

open Mc

/-- `add` (`neg = false`) and `sub` (`neg = true`) at once. -/
theorem step_arith (neg : Bool) {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {op : Op} {a : ℕ} (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨op, a⟩)
    (ha : a < 81) (hlog : LogOK s) :
    ∃ τ' t, MExec (loadRegion ;; toLastKey ;; findStatic ;; eraseScratch ;;
        afterFind (adder neg ;; normalize) nop ;; seekEnd) τ τ' t ∧
      RepAt prog { s with pc := s.pc + 1,
                          acc := if neg then s.acc - lookup s.log a 0 else s.acc + lookup s.log a 0 }
        τ' P c 0 ∧
      t ≤ 1000 * extent prog s c := by
  obtain ⟨τ', t, e, hR, ht⟩ := exec_readOp (found := adder neg ;; normalize) (missing := nop)
    (acc' := if neg then s.acc - lookup s.log a 0 else s.acc + lookup s.log a 0)
    (B := 20 * ((canon s.acc).length + (canon (lookup s.log a 0)).length) + 40) hr hi ha hlog
    (fun τ₁ vp h1 h2 hV hVe => by
      obtain ⟨τ₂, t, e, hh1, hacc, hfr, hh0, ht0, ht2, hh2, ht⟩ :=
        exec_addNorm neg τ₁ s.acc (lookup s.log a 0) vp h1.head1 h1.accL h1.outL.gap h2 hV hVe
      refine ⟨τ₂.tapes 1, t, e.congr ?_ rfl, h1.set_acc hacc hfr, ht⟩
      apply Tapes.ext
      · funext k; fin_cases k <;> simp [hh0, hh1, hh2]
      · funext k; fin_cases k <;> simp [ht0, ht2])
    (fun hv τ₁ h1 => by
      have hself : τ₁.set 1 (-2) (τ₁.tapes 1) = τ₁ := Tapes.set_eq_self h1.head1 rfl
      refine ⟨τ₁.tapes 1, 1, (exec_nop τ₁).congr hself.symm rfl, ?_, by omega⟩
      rw [hself, hv]
      cases neg <;> simpa using h1)
  refine ⟨τ', t, e, hR, ?_⟩
  have hb := canon_lookup_length_le s.log a 0
  have x1 := extent_eq prog s c
  omega

theorem stepSpec_add (prog : List Instr) (hargs : ArgsOK prog) : StepSpecOK prog .add := by
  intro s s' τ P c a hlog hr hi hs
  have hs' : s' = { s with pc := s.pc + 1, acc := s.acc + lookup s.log a 0 } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  have ha : a < 81 := hargs ⟨.add, a⟩ (List.mem_of_getElem? hi)
  obtain ⟨τ', t, e, hR, ht⟩ := step_arith false hr hi ha hlog
  exact ⟨τ', t, c, e, hR, rfl, by omega⟩

theorem stepSpec_sub (prog : List Instr) (hargs : ArgsOK prog) : StepSpecOK prog .sub := by
  intro s s' τ P c a hlog hr hi hs
  have hs' : s' = { s with pc := s.pc + 1, acc := s.acc - lookup s.log a 0 } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  have ha : a < 81 := hargs ⟨.sub, a⟩ (List.mem_of_getElem? hi)
  obtain ⟨τ', t, e, hR, ht⟩ := step_arith true hr hi ha hlog
  exact ⟨τ', t, c, e, hR, rfl, by omega⟩

-- Both depend only on `propext`, `Classical.choice`, `Quot.sound`:
-- #print axioms stepSpec_add
-- #print axioms stepSpec_sub

end HermiteSVP.Candidate
