import TuringCandidate.Compile
import TuringCandidate.Prog

/-!
# The concrete program is well formed

Hence `compileProgram_runs` applies to `vmProgram = compileProgram algorithm procedures`.
-/

namespace HermiteSVP.Candidate

/-- `algorithm` has nesting height 10 and `mulBody` height 2, so every structured label is
below 30; `mulBody` contains no call. Checked by kernel evaluation (no `native_decide`). -/
theorem wellFormed_algorithm : WellFormed algorithm procedures = true := by decide +kernel

/-- The initial machine state agrees with the initial language state. -/
theorem agrees_vinit (inp : List Bool) : Agrees (vinit inp) (linit inp) :=
  ⟨fun _ _ => rfl, rfl, rfl⟩

/-- `compileProgram_runs` specialised to the concrete program: a terminating execution of
`algorithm` is matched instruction for instruction by `vmProgram`, which ends on `halt`. -/
theorem vmProgram_runs {s s' : LState} {t : ℕ} (h : Exec procedures algorithm s s' t)
    (v : VState) (hv : Agrees v s) (hpc : v.pc = 0) (hret : v.ret = none) :
    ∃ v', VRuns vmProgram t v v' ∧ Agrees v' s' ∧ VHalted vmProgram v' := by
  obtain ⟨v', hr, hag, hpc', -⟩ :=
    compileProgram_runs algorithm procedures wellFormed_algorithm h v hv hpc hret
  exact ⟨v', hr, hag, compileProgram_halted algorithm procedures v' hpc'⟩

-- Checked: `wellFormed_algorithm` depends only on [propext];
-- `vmProgram_runs` on [propext, Classical.choice, Quot.sound].
-- #print axioms wellFormed_algorithm
-- #print axioms vmProgram_runs

end HermiteSVP.Candidate
