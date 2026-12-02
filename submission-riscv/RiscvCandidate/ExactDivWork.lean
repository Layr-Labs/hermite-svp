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
  exactDivCycles (divisorBits / 32 + 1) (quotientBits / 32 + 2)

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
  have := colCycles_monoE (E := D) (E' := D') hD Q 0
  have := colCycles_monoN D' hQ 0
  omega

theorem B_pow (e : Nat) : B ^ e = 2 ^ (32 * e) := by
  rw [pow_mul]; rfl

theorem length_le_bits (digits : List Nat) (bits : Nat) (nonempty : digits ≠ [])
    (top : digits.getLast! ≠ 0) (bound : limbValue digits ≤ 2 ^ bits) :
    digits.length ≤ bits / 32 + 1 := by
  have lower := limbValue_last_lower' digits nonempty top
  rw [B_pow] at lower
  have : 32 * (digits.length - 1) ≤ bits :=
    (Nat.pow_le_pow_iff_right (by norm_num)).1 (lower.trans bound)
  omega

theorem window_le_bits (V Dv q N D qBits : Nat) (hV : B ^ (N - 1) ≤ V) (hDv : Dv < B ^ D)
    (hq : V = Dv * q) (hqb : q ≤ 2 ^ qBits) : N - D + 1 ≤ qBits / 32 + 2 := by
  by_cases small : N ≤ D + 1
  · omega
  · obtain ⟨e, he⟩ : ∃ e, N - 1 = e + D := ⟨N - 1 - D, by omega⟩
    rw [he, pow_add] at hV
    have qpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; rw [hq, Nat.mul_zero] at hV
        have := Nat.mul_pos (pow_pos B_pos e) (pow_pos B_pos D); omega
      · exact h
    have lt : B ^ e * B ^ D < B ^ D * q := by
      calc B ^ e * B ^ D ≤ V := hV
        _ = Dv * q := hq
        _ < B ^ D * q := Nat.mul_lt_mul_of_pos_right hDv qpos
    have lt' : B ^ e < q := by
      rw [mul_comm] at lt
      exact Nat.lt_of_mul_lt_mul_left lt
    rw [B_pow] at lt'
    have : 32 * e < qBits :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_lt_of_le lt' hqb)
    omega

theorem keep_main {a b : State} (keep : Keep a b) : MainPreserved a b :=
  fun reg h => keep reg (Or.inl h)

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
