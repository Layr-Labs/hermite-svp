import RiscvCandidate.ExactDivRun
import RiscvCandidate.MainWorkDivision

/-!
Workspace-level interface of the exact (Hensel) division routine at image
index 1377: signed numerator, positive divisor dividing it, and a cycle bound
expressed through divisor and quotient bit widths.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxHeartbeats 1000000

/-- Cycle allowance of one exact division by bit widths. -/
def exactDivBudget (divisorBits quotientBits : Nat) : Nat :=
  exactDivCycles (divisorBits / 32 + 1) (quotientBits / 32 + 1)

theorem outerCycles_mono {a b : Nat} (h : a ≤ b) : outerCycles a ≤ outerCycles b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · have := ih (by omega); simp only [outerCycles]; omega
    · rw [h']

theorem exactDivCycles_mono {D D' Q Q' : Nat} (hD : D ≤ D') (hQ : Q ≤ Q') :
    exactDivCycles D Q ≤ exactDivCycles D' Q' := by
  unfold exactDivCycles
  have := hCycles_monoE (E := D) (E' := D') hD Q
  have := hCycles_monoN D' hQ
  omega

theorem small_written (dest : Nat) (hd : dest < 280) : ∀ w ∈ [dest, 280, 281], w < 288 := by
  intro w hw; simp at hw; omega

theorem run_workExactDiv (state : State) (dest num den : Nat) (numerator divisor : Int)
    (divisorBits quotientBits : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1377))
    (destination : state.getReg .x10 = workSlot dest)
    (numPointer : state.getReg .x11 = workSlot num)
    (denPointer : state.getReg .x12 = workSlot den)
    (numStored : StoresInt state (workSlot num) numerator)
    (denStored : StoresInt state (workSlot den) divisor)
    (hd : dest < 280) (hn : num < 280) (hv : den < 280)
    (numApart : dest ≠ num) (denApart : dest ≠ den)
    (denBound : divisor.natAbs ≤ 2 ^ divisorBits)
    (quotientBound : numerator.natAbs / divisor.natAbs ≤ 2 ^ quotientBits)
    (positive : 0 < divisor) (dvd : divisor ∣ numerator) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ exactDivBudget divisorBits quotientBits ∧
      MainExecution.WorkDivisionResult state finish dest (numerator / divisor) ∧
      (numerator ≠ 0 → Prepared finish den divisor) := by
  obtain ⟨negative, nd, nS, nv⟩ := numStored
  obtain ⟨dneg, dd, dS, dval⟩ := denStored
  have dfalse : dneg = false := by
    cases dneg
    · rfl
    · exfalso; simp [signedLimbValue] at dval; omega
  subst dfalse
  have hdiv : divisor = (limbValue dd : Int) := by rw [← dval]; rfl
  have dnonempty : dd ≠ [] := by
    rintro rfl; simp [limbValue] at hdiv; omega
  have hnum : numerator.natAbs = limbValue nd := by rw [← nv, signedLimbValue_natAbs]
  have hden : divisor.natAbs = limbValue dd := by rw [hdiv]; rfl
  by_cases empty : nd = []
  · obtain ⟨finish, steps, run, stored, fpc, keep, frame⟩ :=
      run_exactDiv_zero state dest num negative nd pc destination numPointer nS hd hn empty
    refine ⟨finish, steps, 5, run, by unfold exactDivBudget exactDivCycles; omega, ⟨?_, fpc, ?_⟩, ?_⟩
    · refine ⟨false, [], stored, ?_⟩
      subst empty
      have : numerator = 0 := by rw [← nv]; cases negative <;> simp [signedLimbValue, limbValue]
      simp [this, signedLimbValue, limbValue]
    · exact frame.workEffect (keep_main keep) (small_written dest hd)
    · intro h; exfalso; apply h; rw [← nv]; subst empty; cases negative <;> simp [signedLimbValue, limbValue]
  · have ndvd : limbValue dd ∣ limbValue nd := by
      rw [← hnum, ← hden]; exact Int.natAbs_dvd_natAbs.2 dvd
    obtain ⟨finish, steps, cycles, run, cost, digits, stored, value, fpc, keep, frame, prepared⟩ :=
      run_exactDiv_main state dest num den negative nd dd pc destination numPointer denPointer nS dS
        hd hn hv numApart denApart empty dnonempty ndvd
    refine ⟨finish, steps, cycles, run, ?_, ⟨?_, fpc, frame.workEffect (keep_main keep) (small_written dest hd)⟩,
      fun _ => ⟨dd, stores_frame dS ((frame.workEffect (keep_main keep) (small_written dest hd)).memory den
        (by omega) (by simp; omega)), hdiv.symm, prepared⟩⟩
    · refine cost.trans (exactDivCycles_mono ?_ ?_)
      · exact length_le_bits dd divisorBits dnonempty (dS.2.2.2.2.2.1 dnonempty) (hden ▸ denBound)
      · exact (preWindow_spec nd dd nS.2.2.2.1 dS.2.2.2.1 empty dnonempty (dS.2.2.2.2.2.1 dnonempty)
          (nS.2.2.2.2.2.1 empty) ndvd).2.2.2 quotientBits (by rw [← hnum, ← hden]; exact quotientBound)
    · refine ⟨negative, digits, stored, ?_⟩
      rw [hdiv, ← nv]
      have hd' : (limbValue dd : Int) ∣ (limbValue nd : Int) := Int.natCast_dvd_natCast.2 ndvd
      cases negative
      · simp only [signedLimbValue, Bool.false_eq_true, if_false]
        rw [value]; push_cast; rfl
      · simp only [signedLimbValue, if_true]
        rw [Int.neg_ediv_of_dvd hd', value]; push_cast; rfl

end HermiteSVP.RiscvCandidate.ExactDiv
