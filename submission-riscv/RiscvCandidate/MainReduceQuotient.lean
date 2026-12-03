import RiscvCandidate.MainReduceQuotientBlocks
import RiscvCandidate.ReductionCycles
import RiscvCandidate.NQRun

/-! Actual machine computation of the nearest quotient used by native LLL. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex.Internal
open ExactDiv (reg_pc mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem nearestQuotient_ediv (a : Int) (d : Nat) :
    LLLState.nearestQuotient a d = (2*a+(d:Int))/(2*(d:Int)) := by
  unfold LLLState.nearestQuotient
  exact Int.fdiv_eq_ediv_of_nonneg _ (Int.mul_nonneg (by decide) (Int.natCast_nonneg d))

structure QuotientResult (start finish : State) (value : Int) : Prop where
  stored : value ≠ 0 → StoresInt finish (workSlot 272) value
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * (if value = 0 then 288 else 214))
  effect : WorkEffect start finish [257,258,272,280,281]

theorem run_nearestQuotient (state : State) (index rank : Nat) (a : Int) (d : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1893))
    (r3 : state.getReg .x3 = state.getMem (workSlot 256 + 8))
    (r4 : state.getReg .x4 = state.getMem (workSlot (192 + index) + 8))
    (r10 : state.getReg .x10 = workSlot 256) (r11 : state.getReg .x11 = workSlot (192 + index))
    (indexBound : index ≤ 8) (rankBound : rank ≤ 7)
    (doubleStored : StoresInt state (workSlot 256) (2*a))
    (dStored : StoresInt state (workSlot (192+index)) (d:Int))
    (_oneStored : StoresInt state (workSlot 282) 1)
    (_doubleBound : (2*a).natAbs ≤ 2^(reductionCoefficientBits rank index+1))
    (_numeratorBound : (2*a+(d:Int)).natAbs ≤ 2 ^ reductionDividendBits rank index)
    (quotientBound : (LLLState.nearestQuotient a d).natAbs ≤ 2 ^ reductionPrefixBits rank index)
    (dBound : d ≤ 2 ^ (35 * index)) (positive : 0 < d)
    (_sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionDivisionBudget rank index + reductionQuotientPrepBudget rank index ∧
      QuotientResult state finish (LLLState.nearestQuotient a d) := by
  obtain ⟨neg, ad, sA, vA⟩ := doubleStored
  obtain ⟨negd, dd, sD, vD⟩ := dStored
  have sD' := sD
  obtain ⟨_, _, _, sdValid, sdEmpty, sdLast, _⟩ := sD'
  have sA' := sA
  obtain ⟨_, _, _, _, saEmpty, saLast, _⟩ := sA'
  -- the divisor is stored positive
  have hnegd : negd = false := by
    cases negd
    · rfl
    · exfalso; unfold signedLimbValue at vD; simp at vD; omega
  subst hnegd
  have dval : limbValue dd = d := by unfold signedLimbValue at vD; simpa using vD
  have hdd : dd ≠ [] := by
    intro e; subst e; simp [limbValue] at dval; omega
  have lower := ExactDiv.limbValue_last_lower' dd hdd (sdLast hdd)
  have lenBound : dd.length - 1 ≤ 35 * index / 32 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : (2 : Nat) ^ (32 * (dd.length - 1)) ≤ 2 ^ (35 * index) := by
      calc (2 : Nat) ^ (32 * (dd.length - 1)) = ExactDivMath.B ^ (dd.length - 1) := by
            rw [pow_mul]; rfl
        _ ≤ limbValue dd := lower
        _ ≤ 2 ^ (35 * index) := by rw [dval]; exact dBound
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h1
    omega
  have len9 : dd.length ≤ 9 := by
    have : 35 * index / 32 ≤ 8 := by omega
    omega
  -- the numerator: magnitude and sign
  have absA : (2 * a).natAbs = limbValue ad := by rw [← vA, signedLimbValue_natAbs]
  have signA : (neg = true ↔ a < 0) := by
    cases neg
    · simp only [Bool.false_eq_true, false_iff, not_lt]
      unfold signedLimbValue at vA; simp at vA; omega
    · simp only [true_iff]
      have ne : ad ≠ [] := fun e => by have := saEmpty e; simp at this
      have pos := ExactDiv.limbValue_last_lower' ad ne (saLast ne)
      have : 0 < ExactDivMath.B ^ (ad.length - 1) := pow_pos ExactDivMath.B_pos _
      unfold signedLimbValue at vA; simp at vA; omega
  have formula := NQMath.nearest_formula a d positive
  rw [← nearestQuotient_ediv] at formula
  set m := ((limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 with hm
  have nearestEq : LLLState.nearestQuotient a d = if neg then -(m : Int) else (m : Int) := by
    cases neg with
    | true =>
      have h : a < 0 := signA.1 rfl
      rw [formula, if_pos h, absA, ← dval, hm]
      rfl
    | false =>
      have h : ¬ a < 0 := fun h' => by have := signA.2 h'; simp at this
      rw [formula, if_neg h, absA, ← dval, hm]
      rfl
  have mBound : m ≤ 2 ^ 28 := by
    have p : reductionPrefixBits rank index ≤ 28 := by
      unfold reductionPrefixBits reductionInitialBits reductionGrowthBits
      omega
    have : (LLLState.nearestQuotient a d).natAbs = m := by
      rw [nearestEq]; cases neg <;> simp
    rw [this] at quotientBound
    exact quotientBound.trans (Nat.pow_le_pow_right (by norm_num) p)
  have hQ : (limbValue ad - (if neg then 1 else 0)) / limbValue dd ≤ 2 ^ 29 := by
    have h2 := mBound
    rw [hm] at h2
    generalize (limbValue ad - (if neg then 1 else 0)) / limbValue dd = Q at h2 ⊢
    omega
  obtain ⟨nqEnd, steps, cycles, run, cost, pcN, x12N, stored, frame, main⟩ :=
    ExactDiv.run_nqBlock state index neg ad dd indexBound pc r3 r4 r10 r11 sA sD hdd len9 hQ
  rw [← hm] at x12N stored
  have zeroIff : LLLState.nearestQuotient a d = 0 ↔ m = 0 := by
    rw [nearestEq]; cases neg <;> simp
  by_cases mz : m = 0
  · have same : nqEnd.getReg .x12 = nqEnd.getReg .x0 := by rw [x12N, mz]; rfl
    have runB := ExactDiv.run_beq_taken nqEnd 213 .x12 .x0 (BitVec.ofInt 13 300) pcN (by decide) rfl same
    refine ⟨_, steps + 1, cycles + 1, run.thenDo runB, ?_, ⟨fun h => absurd (zeroIff.2 mz) h, ?_, ?_⟩⟩
    · unfold reductionDivisionBudget reductionQuotientPrepBudget
      have : 14 * dd.length ≤ 14 * (35 * index / 32 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [if_pos (zeroIff.2 mz)]
      show nqEnd.pc + signExtend13 (BitVec.ofInt 13 300) = _
      rw [pcN]; decide
    · refine ⟨fun reg h => (reg_pc _ _ reg).trans (main reg h), ?_⟩
      intro i hi out offset hoff
      rw [mem_pc]
      apply frame
      intro off hoffs
      have ne : i ≠ 272 := by intro e; subst e; simp at out
      exact ExactDiv.slots_ne i 272 offset off hi (by decide) hoff hoffs ne
  have different : nqEnd.getReg .x12 ≠ nqEnd.getReg .x0 := by
    rw [x12N, reg_zero]
    intro e
    have h := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)] at h
    simp at h
    exact mz h
  have runB := ExactDiv.run_beq_fall nqEnd 213 .x12 .x0 (BitVec.ofInt 13 300) pcN (by decide) rfl different
  refine ⟨_, steps + 1, cycles + 1, run.thenDo runB, ?_, ⟨?_, ?_, ?_⟩⟩
  · unfold reductionDivisionBudget reductionQuotientPrepBudget
    have : 14 * dd.length ≤ 14 * (35 * index / 32 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro _
    have mpos : 0 < m := Nat.pos_of_ne_zero mz
    refine ⟨_, _, MulWide.stores_congr (fun x => mem_pc nqEnd _ x) _ _ _ (stored mpos), ?_⟩
    rw [nearestEq]
    simp only [mpos, decide_true, Bool.and_true, ↓reduceIte]
    cases neg <;> simp [signedLimbValue, limbValue]
  · rw [if_neg (fun h => mz (zeroIff.1 h))]
    rfl
  · refine ⟨fun reg h => (reg_pc _ _ reg).trans (main reg h), ?_⟩
    intro i hi out offset hoff
    rw [mem_pc]
    apply frame
    intro off hoffs
    have ne : i ≠ 272 := by intro e; subst e; simp at out
    exact ExactDiv.slots_ne i 272 offset off hi (by decide) hoff hoffs ne

end HermiteSVP.RiscvCandidate.MainExecution
