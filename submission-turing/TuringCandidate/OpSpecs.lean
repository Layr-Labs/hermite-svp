import TuringCandidate.MachineSpecs

/-!
# Per-opcode statements

`StepSpec prog op`: with tape 0 just past the opcode (`off = 3`), the code of
`op` simulates the instruction and returns to a rest state (`off = 0`).
-/

namespace HermiteSVP.Candidate

open HermiteSVP

def StepSpec (prog : List Instr) (op : Op) : Prop :=
  ∀ (s s' : VState) (τ : Tapes) (P : ℤ) (c a : ℕ),
    RepAt prog s τ P c 3 → prog[s.pc]? = some ⟨op, a⟩ → vstep prog s = some s' →
    ∃ (τ' : Tapes) (t c' : ℕ), MExec (Mc.opCode op.index) τ τ' t ∧ RepAt prog s' τ' P c' 0 ∧
      c' + s'.inp.length = c + s.inp.length ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c')

def HaltStepSpec (prog : List Instr) : Prop :=
  ∀ (s : VState) (τ : Tapes) (P : ℤ) (c a : ℕ),
    RepAt prog s τ P c 3 → prog[s.pc]? = some ⟨.halt, a⟩ →
    ∃ (τ' : Tapes) (t : ℕ), MExec (Mc.opCode 15) τ τ' t ∧ FinalTapes τ' s.out ∧
      τ'.tapes 1 (τ'.heads 1) = Symbol.blank ∧ t ≤ 1000 * extent prog s c

/-- Every argument fits in four ternary digits. -/
def ArgsOK (prog : List Instr) : Prop := ∀ i ∈ prog, i.arg < 81

end HermiteSVP.Candidate
