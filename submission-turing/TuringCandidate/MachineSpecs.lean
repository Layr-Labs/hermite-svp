import TuringCandidate.Rep

/-!
# The three statements about the microprogram

* `InitSpec`: start-up establishes the representation of the initial state.
* `CycleSpec`: one fetch–decode–execute cycle simulates one instruction, in
  time linear in the tape extent.
* `HaltSpec`: on `halt` the cycle leaves tape 1 holding exactly the output,
  with a blank under its head (which stops the main loop).
-/

namespace HermiteSVP.Candidate

open HermiteSVP

def InitSpec (prog : List Instr) : Prop :=
  ∀ inp : List Symbol, inp ≠ [] → (∀ x ∈ inp, x ≠ Symbol.blank) →
    ∃ (τ₁ τ : Tapes) (t₁ t₂ : ℕ) (P : ℤ),
      MExec Mc.initTapes (inputTapes inp) τ₁ t₁ ∧ MExec (Mc.loadText prog) τ₁ τ t₂ ∧
      RepAt prog (vinit (inp.map symBool)) τ P 0 0 ∧
      t₁ + t₂ ≤ 100 * (inp.length + 7 * prog.length) + 1000

def CycleSpec (prog : List Instr) : Prop :=
  ∀ (s s' : VState) (τ : Tapes) (P : ℤ) (c : ℕ),
    RepAt prog s τ P c 0 → vstep prog s = some s' →
    ∃ (τ' : Tapes) (t c' : ℕ), MExec Mc.cycle τ τ' t ∧ RepAt prog s' τ' P c' 0 ∧
      c' + s'.inp.length = c + s.inp.length ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c') + 100

/-- `CycleSpec` restricted to states satisfying an invariant `I` of the register
machine (the unrestricted statement is false: see `Cycle.lean`). -/
def CycleSpecI (prog : List Instr) (I : VState → Prop) : Prop :=
  ∀ (s s' : VState) (τ : Tapes) (P : ℤ) (c : ℕ), I s →
    RepAt prog s τ P c 0 → vstep prog s = some s' →
    ∃ (τ' : Tapes) (t c' : ℕ), MExec Mc.cycle τ τ' t ∧ RepAt prog s' τ' P c' 0 ∧
      c' + s'.inp.length = c + s.inp.length ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c') + 100

def HaltSpec (prog : List Instr) : Prop :=
  ∀ (s : VState) (τ : Tapes) (P : ℤ) (c : ℕ),
    RepAt prog s τ P c 0 → VHalted prog s →
    ∃ (τ' : Tapes) (t : ℕ), MExec Mc.cycle τ τ' t ∧ FinalTapes τ' s.out ∧
      τ'.tapes 1 (τ'.heads 1) = Symbol.blank ∧
      t ≤ 1000 * extent prog s c + 100

end HermiteSVP.Candidate
