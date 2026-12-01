import TuringCandidate.StepMem7

/-!
# The memory opcodes `load`, `get`, `store`, `put`

The per-opcode statements for the four memory opcodes.

`StepSpec prog .load`, `.get` and `.put` are *false* as stated in `OpSpecs`: `RepAt` does
not bound the region numbers of the entries already in the log, and the microcode
compares region *codes* (`regionBits`), which only determine the region modulo 81. (With
`s.log = [⟨5, 81, 0⟩]` and the instruction `load 0`, `lookup` gives 0 but the tape search
finds the entry and loads 5.) They are proved here under the invariant `LogOK s`
(every region number in the log is `< 81`), which holds initially (`logOK_vinit`) and is
preserved by every instruction of a program satisfying `ArgsOK` (`LogOK.step`,
`LogOK.runs`). `store` does not search and is proved as literally stated.

Files: `StepMem1` (tape tools, copy and compare loops), `StepMem2` (routines),
`StepMem3` (searching the log), `StepMem4` (`LogOK`, `lookup`, suffix of the reading
opcodes), `StepMem5` (`load`, `get`, read skeleton for `add`/`sub`), `StepMem6`
(`store`), `StepMem7` (`put`).
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-- `StepSpec` with the log invariant `LogOK` assumed of the source state. -/
def StepSpecOK (prog : List Instr) (op : Op) : Prop :=
  ∀ (s s' : VState) (τ : Tapes) (P : ℤ) (c a : ℕ), LogOK s →
    RepAt prog s τ P c 3 → prog[s.pc]? = some ⟨op, a⟩ → vstep prog s = some s' →
    ∃ (τ' : Tapes) (t c' : ℕ), MExec (Mc.opCode op.index) τ τ' t ∧ RepAt prog s' τ' P c' 0 ∧
      c' + s'.inp.length = c + s.inp.length ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c')

/-- The unconditional statement implies the conditional one. -/
theorem StepSpec.ok {prog : List Instr} {op : Op} (h : StepSpec prog op) : StepSpecOK prog op :=
  fun s s' τ P c a _ hr hi hs => h s s' τ P c a hr hi hs

theorem stepSpec_load (prog : List Instr) (hargs : ArgsOK prog) : StepSpecOK prog .load := by
  intro s s' τ P c a hlog hr hi hs
  have hinp : s'.inp = s.inp := by
    unfold vstep at hs; rw [hi] at hs; rw [← Option.some.inj hs]
  obtain ⟨τ', t, e, hR, ht⟩ := step_load hargs hlog hr hi hs
  exact ⟨τ', t, c, e, hR, by rw [hinp], ht⟩

theorem stepSpec_get (prog : List Instr) (hargs : ArgsOK prog) : StepSpecOK prog .get := by
  intro s s' τ P c a hlog hr hi hs
  have hinp : s'.inp = s.inp := by
    unfold vstep at hs; rw [hi] at hs; rw [← Option.some.inj hs]
  obtain ⟨τ', t, e, hR, ht⟩ := step_get hargs hlog hr hi hs
  exact ⟨τ', t, c, e, hR, by rw [hinp], ht⟩

/-- `store` holds as literally stated in `OpSpecs` (no search, so no invariant needed). -/
theorem stepSpec_store (prog : List Instr) (_hargs : ArgsOK prog) : StepSpec prog .store := by
  intro s s' τ P c a hr hi hs
  have hinp : s'.inp = s.inp := by
    unfold vstep at hs; rw [hi] at hs; rw [← Option.some.inj hs]
  obtain ⟨τ', t, e, hR, ht⟩ := step_store hr hi hs
  exact ⟨τ', t, c, e, hR, by rw [hinp], ht⟩

theorem stepSpec_put (prog : List Instr) (_hargs : ArgsOK prog) : StepSpecOK prog .put := by
  intro s s' τ P c a hlog hr hi hs
  have hinp : s'.inp = s.inp := by
    unfold vstep at hs; rw [hi] at hs; rw [← Option.some.inj hs]
  obtain ⟨τ', t, e, hR, ht⟩ := step_put hlog hr hi hs
  exact ⟨τ', t, c, e, hR, by rw [hinp], ht⟩

-- All of these depend only on `propext`, `Classical.choice`, `Quot.sound`
-- (`LogOK.runs` only on `propext`, `Quot.sound`):
-- #print axioms stepSpec_load
-- #print axioms stepSpec_get
-- #print axioms stepSpec_store
-- #print axioms stepSpec_put
-- #print axioms Mc.exec_readOp
-- #print axioms Mc.exec_readPrefix_spec
-- #print axioms LogOK.runs

end HermiteSVP.Candidate
