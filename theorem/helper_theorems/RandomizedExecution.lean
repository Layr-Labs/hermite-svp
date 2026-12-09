import RiscvMachine

/-! Agreement of deterministic and randomized execution on a successful deterministic trace. -/

namespace HermiteSVP.Riscv

/-- A successful deterministic execution makes no random request. Its output
and cycle count therefore also describe the entire probabilistic computation. -/
theorem executeRandomized_eq_pure_of_success (image : Image) (steps : Nat) (state : State)
    {regions : Option MemoryRegions} (success : (execute image steps state regions).exit = .success) :
    executeRandomized image steps state regions = pure (execute image steps state regions) := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
    simp only [execute, executeRandomized] at success ⊢
    split at success
    · simp only [fetchFault] at success
      split at success <;> contradiction
    · rename_i fetched
      simp only [fetched] at *
      by_cases rand : state.getReg .x5 = 2
      · simp [rand] at success
      · simp only [if_neg rand]
    · split at success
      · split at success
        · contradiction
        · rename_i next _
          simp [ih next success]
      · contradiction

end HermiteSVP.Riscv
