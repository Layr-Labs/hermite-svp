import RiscvCandidate.ExactDivPreRun

/-!
Workspace-level interface of the prepared exact-division entry at image index 2363.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The zero-numerator path. -/
theorem run_exactDivPre_zero (state : State) (dest num : Nat) (negative : Bool) (nd : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2363))
    (r10 : state.getReg .x10 = workSlot dest) (r11 : state.getReg .x11 = workSlot num)
    (numStored : Stores state (workSlot num) negative nd) (hd : dest < 280) (hn : num < 280)
    (empty : nd = []) :
    ∃ finish steps, Runs Program.image state finish steps 5 ∧
      Stores finish (workSlot dest) false [] ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ Keep state finish ∧
      MemFrame state finish [dest, 280] := by
  subst empty
  have length : state.getMem (workSlot num + 8#64) = BitVec.ofNat 64 0 := numStored.2.1
  have f1 := preLoad_fields state pc
  have run1 := run_preLoad state num (by omega) pc r11
  let s1 := entryLoad state
  have x13 : s1.getReg .x13 = s1.getReg .x0 := by rw [f1.2.1, r11, length]; rfl
  have run2 := run_beq_taken s1 2364 .x13 .x0 (BitVec.ofInt 13 (-3472)) f1.1 (by decide) rfl x13
  let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-3472)))
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1496) := by
    show s1.pc + signExtend13 (BitVec.ofInt 13 (-3472)) = _; rw [f1.1]; decide
  have x10 : s2.getReg .x10 = workSlot dest := by
    rw [reg_pc, f1.2.2.2 .x10 (by decide), r10]
  have run3 := run_zeroPath s2 dest (by omega) pc2 x10
  have f3 := zeroPath_fields s2
  refine ⟨zeroPath s2, _, (run1.thenDo run2).thenDo run3, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by simp [Program.limbCapacity], by simp [ValidLimbs], fun _ => rfl, by simp, ?_⟩
    · rw [f3.2.1, x10]
      have : workSlot dest ≠ workSlot dest + 8#64 := by
        have := wordAddress_ne dest 0 8 (by omega) (by decide) (by decide) (by decide)
        rwa [wordAddress_zero] at this
      simp [this]
    · rw [f3.2.1, x10]; simp
    · intro i; exact absurd i.isLt (by simp)
  · rw [f3.1, reg_pc, f1.2.2.2 .x1 (by decide)]
  · intro reg _
    rw [f3.2.2, reg_pc, f1.2.2.2 reg (by rintro rfl; rcases ‹_› with (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h)|h|h <;> cases h)]
  · intro address outside
    rw [f3.2.1, x10]
    have h8 := outside dest (by simp) 8 (by decide)
    have h0 := outside dest (by simp) 0 (by decide)
    rw [wordAddress_zero] at h0
    unfold wordAddress at h8
    rw [if_neg h8, if_neg h0, mem_pc, f1.2.2.1]


/-- Cycle allowance of one prepared exact division by bit widths. -/
def exactDivPreBudget (divisorBits quotientBits : Nat) : Nat :=
  exactDivPreCycles (divisorBits / 32 + 1) (quotientBits / 32 + 2)

theorem exactDivPreCycles_mono {D D' Q Q' : Nat} (hD : D ≤ D') (hQ : Q ≤ Q') :
    exactDivPreCycles D Q ≤ exactDivPreCycles D' Q' := by
  unfold exactDivPreCycles
  have := colCycles_monoE (E := D) (E' := D') hD Q 0
  have := colCycles_monoN D' hQ 0
  omega

theorem small_written2 (dest : Nat) (hd : dest < 280) : ∀ w ∈ [dest, 280], w < 288 := by
  intro w hw; simp at hw; omega

theorem run_workExactDivPre (state : State) (dest num den : Nat) (numerator divisor : Int)
    (divisorBits quotientBits : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2363))
    (destination : state.getReg .x10 = workSlot dest)
    (numPointer : state.getReg .x11 = workSlot num)
    (denPointer : state.getReg .x12 = workSlot den)
    (numStored : StoresInt state (workSlot num) numerator)
    (prepared : Prepared state den divisor)
    (hd : dest < 280) (hn : num < 280) (hv : den < 280)
    (numApart : dest ≠ num) (denApart : dest ≠ den)
    (denBound : divisor.natAbs ≤ 2 ^ divisorBits)
    (quotientBound : numerator.natAbs / divisor.natAbs ≤ 2 ^ quotientBits)
    (positive : 0 < divisor) (dvd : divisor ∣ numerator) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ exactDivPreBudget divisorBits quotientBits ∧
      StoresInt finish (workSlot dest) (numerator / divisor) ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ WorkEffect state finish [dest, 280] := by
  obtain ⟨negative, nd, nS, nv⟩ := numStored
  obtain ⟨dd, dS, dval, pdig⟩ := prepared
  have hdiv : divisor = (limbValue dd : Int) := dval.symm
  have dnonempty : dd ≠ [] := by
    rintro rfl; simp [limbValue] at hdiv; omega
  have hnum : numerator.natAbs = limbValue nd := by rw [← nv, signedLimbValue_natAbs]
  have hden : divisor.natAbs = limbValue dd := by rw [hdiv]; rfl
  by_cases empty : nd = []
  · obtain ⟨finish, steps, run, stored, fpc, keep, frame⟩ :=
      run_exactDivPre_zero state dest num negative nd pc destination numPointer nS hd hn empty
    refine ⟨finish, steps, 5, run, by unfold exactDivPreBudget exactDivPreCycles; omega, ?_, fpc, ?_⟩
    · refine ⟨false, [], stored, ?_⟩
      subst empty
      have : numerator = 0 := by rw [← nv]; cases negative <;> simp [signedLimbValue, limbValue]
      simp [this, signedLimbValue, limbValue]
    · exact frame.workEffect (keep_main keep) (small_written2 dest hd)
  · have ndvd : limbValue dd ∣ limbValue nd := by
      rw [← hnum, ← hden]; exact Int.natAbs_dvd_natAbs.2 dvd
    obtain ⟨finish, steps, cycles, run, cost, digits, stored, value, fpc, keep, frame⟩ :=
      run_exactDivPre_main state dest num den negative nd dd pc destination numPointer denPointer nS dS pdig
        hd hn hv numApart denApart empty dnonempty ndvd
    refine ⟨finish, steps, cycles, run, ?_, ?_, fpc, frame.workEffect (keep_main keep) (small_written2 dest hd)⟩
    · refine cost.trans (exactDivPreCycles_mono ?_ ?_)
      · exact length_le_bits dd divisorBits dnonempty (dS.2.2.2.2.2.1 dnonempty) (hden ▸ denBound)
      · obtain ⟨q, hq⟩ := ndvd
        have Dpos : 0 < limbValue dd := by
          have := limbValue_last_lower' dd dnonempty (dS.2.2.2.2.2.1 dnonempty)
          exact lt_of_lt_of_le (pow_pos B_pos _) this
        have qeq : limbValue nd / limbValue dd = q := by rw [hq, Nat.mul_div_cancel_left _ Dpos]
        refine window_le_bits (limbValue nd) (limbValue dd) q nd.length dd.length quotientBits
          (limbValue_last_lower' nd empty (nS.2.2.2.2.2.1 empty)) (limbValue_lt_pow dd dS.2.2.2.1) hq ?_
        rw [← qeq, ← hnum, ← hden]; exact quotientBound
    · refine ⟨negative, digits, stored, ?_⟩
      rw [hdiv, ← nv]
      have hd' : (limbValue dd : Int) ∣ (limbValue nd : Int) := Int.natCast_dvd_natCast.2 ndvd
      cases negative
      · simp only [signedLimbValue, Bool.false_eq_true, if_false]
        rw [value]; push_cast; rfl
      · simp only [signedLimbValue, if_true]
        rw [Int.neg_ediv_of_dvd hd', value]; push_cast; rfl

end HermiteSVP.RiscvCandidate.ExactDiv
