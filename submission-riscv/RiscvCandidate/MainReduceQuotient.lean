import RiscvCandidate.MainReduceQuotientBlocks
import RiscvCandidate.ReductionCycles
import RiscvCandidate.NQDBlock
import RiscvCandidate.PivotFoldRun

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

structure QuotientResult (start finish : State) (k j : Nat) (a : Int) (d : Nat) (value : Int) : Prop where
  stored : value ≠ 0 → StoresInt finish (workSlot 272) value
  pivotStored : value ≠ 0 → StoresInt finish (workSlot (64 + 8 * k + j)) (a - value * d)
  pc : finish.pc = BitVec.ofNat 64 (4096 + 4 * (if value = 0 then 288 else 1988))
  effect : WorkEffect start finish [257,258,272,280,281,64 + 8 * k + j]
  noop : value = 0 → StoresInt finish (workSlot (64 + 8 * k + j)) a

theorem stores_frame {start finish : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores start address negative digits) (frame : SlotMemoryEq start finish address) :
    Stores finish address negative digits := by
  have sign : finish.getMem address=start.getMem address := by simpa [wordAddress] using frame 0 (by decide)
  have length : finish.getMem (address+8#64)=start.getMem (address+8#64) := frame 8 (by decide)
  refine ⟨sign.trans stored.1,length.trans stored.2.1,stored.2.2.1,stored.2.2.2.1,
    stored.2.2.2.2.1,stored.2.2.2.2.2.1,?_⟩
  intro i
  exact (frame (16+8*i.val) (by have h:=stored.2.2.1;change digits.length ≤ 256 at h;omega)).trans
    (stored.2.2.2.2.2.2 i)

/-- `Stores` only reads the header and the limbs below the length. -/
theorem stores_keep {start finish : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores start address negative digits)
    (keep : ∀ off, off < 16 + 8 * digits.length →
      finish.getMem (wordAddress address off) = start.getMem (wordAddress address off)) :
    Stores finish address negative digits := by
  have sign : finish.getMem address=start.getMem address := by simpa [wordAddress] using keep 0 (by omega)
  have length : finish.getMem (address+8#64)=start.getMem (address+8#64) := keep 8 (by omega)
  refine ⟨sign.trans stored.1,length.trans stored.2.1,stored.2.2.1,stored.2.2.2.1,
    stored.2.2.2.2.1,stored.2.2.2.2.2.1,?_⟩
  intro i
  exact (keep (16+8*i.val) (by have := i.isLt; omega)).trans (stored.2.2.2.2.2.2 i)

theorem run_nearestQuotient (state : State) (index rank k j : Nat) (a : Int) (d : Nat)
    (hk : k < 8) (hjk : j < k) (hidx : index = j + 1)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 (j + 1))
    (pivotStored : StoresInt state (workSlot (64 + 8 * k + j)) a)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2194))
    (indexBound : index ≤ 8) (rankBound : rank ≤ 7)
    (dStored : StoresInt state (workSlot (192+index)) (d:Int))
    (_oneStored : StoresInt state (workSlot 282) 1)
    (pivotBound : a.natAbs ≤ 2^(reductionCoefficientBits rank index))
    (_numeratorBound : (2*a+(d:Int)).natAbs ≤ 2 ^ reductionDividendBits rank index)
    (quotientBound : (LLLState.nearestQuotient a d).natAbs ≤ 2 ^ reductionPrefixBits rank index)
    (dBound : d ≤ 2 ^ (35 * index)) (positive : 0 < d)
    (_sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ reductionProbeBudget rank index +
        reductionDivisionBudget rank index + reductionQuotientPrepBudget rank index +
        (if LLLState.nearestQuotient a d = 0 then 0 else pivotFoldBudget index) ∧
      QuotientResult state finish k j a d (LLLState.nearestQuotient a d) := by
  have pivotKeep := pivotStored
  obtain ⟨neg, ad, sA, vA⟩ := pivotKeep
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
  have absA1 : a.natAbs = limbValue ad := by rw [← vA, signedLimbValue_natAbs]
  have absA : (2 * a).natAbs = 2 * limbValue ad := by rw [Int.natAbs_mul, absA1]; rfl
  have lenA : ad.length ≤ 254 := by
    have := LimbCapacity.stored_length_le state _ neg ad _ sA (by rw [vA]; exact pivotBound)
    have : reductionCoefficientBits rank index / 32 + 1 ≤ 254 := by
      unfold reductionCoefficientBits reductionPrefixBits reductionInitialBits reductionGrowthBits
      omega
    omega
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
  set m := ((2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 with hm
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
  have hQ : (2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd ≤ 2 ^ 29 := by
    have h2 := mBound
    rw [hm] at h2
    generalize (2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd = Q at h2 ⊢
    omega
  obtain ⟨nqEnd, steps, cycles, run, cost, pcN, x12N, stored, regsN, frame, keepT, main⟩ :=
    ExactDiv.run_nqdBlock state k j neg ad dd hk (by omega) pc rk rj rnext sA (by rw [← hidx]; exact sD)
      hdd len9 lenA hQ
  rw [← hm] at x12N stored
  have zeroIff : LLLState.nearestQuotient a d = 0 ↔ m = 0 := by
    rw [nearestEq]; cases neg <;> simp
  by_cases mz : m = 0
  · have same : nqEnd.getReg .x12 = nqEnd.getReg .x0 := by rw [x12N, mz]; rfl
    have runB := ExactDiv.run_beq_taken nqEnd 213 .x12 .x0 (BitVec.ofInt 13 300) pcN (by decide) rfl same
    refine ⟨_, steps + 1, cycles + 1, run.thenDo runB, ?_, ⟨fun h => absurd (zeroIff.2 mz) h,
      fun h => absurd (zeroIff.2 mz) h, ?_, ?_, ?_⟩⟩
    · rw [if_pos (zeroIff.2 mz)]
      unfold reductionProbeBudget reductionDivisionBudget reductionQuotientPrepBudget
      have : 13 * dd.length ≤ 13 * (35 * index / 32 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [if_pos (zeroIff.2 mz)]
      show nqEnd.pc + signExtend13 (BitVec.ofInt 13 300) = _
      rw [pcN]; decide
    · refine ⟨fun reg h => (reg_pc _ _ reg).trans (main reg h), ?_⟩
      intro i hi out offset hoff
      rw [mem_pc]
      have ne : i ≠ 272 := by intro e; subst e; simp at out
      have neT : i ≠ 64 + 8 * k + j := by intro e; rw [e] at out; simp at out
      apply frame
      · intro off hoffs
        exact ExactDiv.slots_ne i 272 offset off hi (by decide) hoff hoffs ne
      · intro off hoffs
        exact ExactDiv.slots_ne i _ offset off hi (by omega) hoff hoffs neT
    · intro _
      exact ⟨neg, ad, stores_keep sA (fun off ho => by rw [mem_pc]; exact keepT off ho), vA⟩
  have different : nqEnd.getReg .x12 ≠ nqEnd.getReg .x0 := by
    rw [x12N, reg_zero]
    intro e
    have h := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)] at h
    simp at h
    exact mz h
  have runB := ExactDiv.run_beq_fall nqEnd 213 .x12 .x0 (BitVec.ofInt 13 300) pcN (by decide) rfl different
  have mpos : 0 < m := Nat.pos_of_ne_zero mz
  obtain ⟨x7N, x1N, x4N, x11N⟩ := regsN mpos
  set fs := nqEnd.setPC (BitVec.ofNat 64 (4096 + 4 * (213 + 1))) with hfs
  subst hidx
  set T := 64 + 8 * k + j with hT
  have slotEq : ∀ i, i < 288 → i ≠ 272 → i ≠ T → SlotMemoryEq state fs (workSlot i) := by
    intro i hi ne neT offset hoff
    rw [hfs, mem_pc]
    apply frame
    · intro off hoffs
      exact ExactDiv.slots_ne i 272 offset off hi (by decide) hoff hoffs ne
    · intro off hoffs
      exact ExactDiv.slots_ne i T offset off hi (by omega) hoff hoffs neT
  have fsMain : MainPreserved state fs := fun reg h => (reg_pc _ _ reg).trans (main reg h)
  have sPf : Stores fs (workSlot T) neg ad := stores_keep sA (fun off ho => by rw [hfs, mem_pc]; exact keepT off ho)
  have sDf := stores_frame sD (slotEq (192 + (j + 1)) (by omega) (by omega) (by omega))
  have vP := vA
  -- the numbers involved
  set A := limbValue ad with hA
  set D := limbValue dd with hD
  set N := 2 * A with hN
  set nn := (if neg then 1 else 0) with hnn
  set Q := (N - nn) / D with hQdef
  have Dpos : 0 < D := by rw [dval]; exact positive
  have aAbs : a.natAbs = A := by rw [← vP, signedLimbValue_natAbs]
  have NA : N = 2 * A := hN
  have Qpos : 1 ≤ Q := by
    have : m = (Q + 1) / 2 := hm
    omega
  have DQ : D * Q + (N - nn) % D = N - nn := Nat.div_add_mod (N - nn) D
  have rlt : (N - nn) % D < D := Nat.mod_lt _ Dpos
  have DleQ : D ≤ D * Q := Nat.le_mul_of_pos_right D Qpos
  have nn1 : nn ≤ 1 := by rw [hnn]; split <;> omega
  have Apos : 1 ≤ A := by omega
  have anz : a ≠ 0 := by intro e; rw [e] at aAbs; simp at aAbs; omega
  have nnN : nn ≤ N := by omega
  have hlen : dd.length - 1 ≤ ad.length := by
    by_contra h
    push_neg at h
    have Alt : A < ExactDivMath.B ^ ad.length := limbValue_lt_pow ad sPf.2.2.2.1
    have p1 : ExactDivMath.B ^ (ad.length + 1) ≤ ExactDivMath.B ^ (dd.length - 1) :=
      Nat.pow_le_pow_right ExactDivMath.B_pos (by omega)
    have p2 : ExactDivMath.B ^ (ad.length + 1) = ExactDivMath.B ^ ad.length * ExactDivMath.B := pow_succ _ _
    have B2 : 2 ≤ ExactDivMath.B := by rw [ExactDivMath.B_eq]; norm_num
    have : 2 * ExactDivMath.B ^ ad.length ≤ ExactDivMath.B ^ ad.length * ExactDivMath.B := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ B2
    omega
  have hQb : Q + 1 < 2 ^ 64 := by omega
  -- the folded value and its range
  set V : ℤ := if Q % 2 = 1 then (m : ℤ) * (D : ℤ) - (A : ℤ) else (A : ℤ) - (m : ℤ) * (D : ℤ) with hVdef
  have DQz : (D : ℤ) * Q + (((N - nn) % D : ℕ) : ℤ) = ((N - nn : ℕ) : ℤ) := by exact_mod_cast DQ
  have rltz : (((N - nn) % D : ℕ) : ℤ) < D := by exact_mod_cast rlt
  have r0 : (0 : ℤ) ≤ (((N - nn) % D : ℕ) : ℤ) := Int.natCast_nonneg _
  have nnz : ((N - nn : ℕ) : ℤ) = N - nn := by push_cast [nnN]; ring
  have NAz : (N : ℤ) = 2 * A := by exact_mod_cast NA
  have nn1z : (nn : ℤ) ≤ 1 := by exact_mod_cast nn1
  have nn0z : (0 : ℤ) ≤ nn := Int.natCast_nonneg _
  have V2 : 0 ≤ 2 * V ∧ 2 * V ≤ D := by
    rw [nnz] at DQz
    by_cases odd : Q % 2 = 1
    · have hq : (Q : ℤ) + 1 = 2 * m := by have : m = (Q + 1) / 2 := hm; omega
      have e : (D : ℤ) * Q + D = 2 * (m * D) := by linear_combination (D : ℤ) * hq
      rw [hVdef, if_pos odd]
      constructor <;> linarith
    · have hq : (Q : ℤ) = 2 * m := by have : m = (Q + 1) / 2 := hm; omega
      have e : (D : ℤ) * Q = 2 * (m * D) := by linear_combination (D : ℤ) * hq
      rw [hVdef, if_neg odd]
      constructor <;> linarith
  have Dlt : (D : ℤ) < (ExactDivMath.B : ℤ) ^ dd.length := by
    exact_mod_cast (limbValue_lt_pow dd sdValid)
  have hV0 : 0 ≤ V := by linarith [V2.1]
  have hV1 : V < (ExactDivMath.B : ℤ) ^ dd.length := by
    have : (1 : ℤ) ≤ D := by exact_mod_cast Dpos
    linarith [V2.2]
  obtain ⟨finish, fsteps, fcycles, frun, fcost, fpc, ⟨digits, sF, vF⟩, fframe, fmain⟩ :=
    PivotFold.run_fold fs k j neg ad dd m Q hk hjk (by rw [hfs]; rfl)
      ((fsMain .x19 (by simp [MainRegister])).trans rk) ((fsMain .x20 (by simp [MainRegister])).trans rj)
      (by rw [hfs, reg_pc]; exact x12N) (by rw [hfs, reg_pc]; exact x7N) (by rw [hfs, reg_pc]; exact x1N)
      (by rw [hfs, reg_pc]; exact x4N) (by rw [hfs, reg_pc]; exact x11N)
      sPf sDf hdd len9 hlen mBound hQb V hVdef hV0 hV1
  have finEq : ∀ i, i < 288 → i ≠ T → SlotMemoryEq fs finish (workSlot i) := by
    intro i hi ne offset hoff
    apply fframe
    intro off hoffs
    exact ExactDiv.slots_ne i T offset off hi (by omega) hoff hoffs ne
  refine ⟨finish, steps + 1 + fsteps, cycles + 1 + fcycles, (run.thenDo runB).thenDo frun, ?_,
    ⟨?_, ?_, ?_, ?_, fun h => absurd (zeroIff.1 h) mz⟩⟩
  · rw [if_neg (fun h => mz (zeroIff.1 h))]
    unfold reductionProbeBudget reductionDivisionBudget reductionQuotientPrepBudget pivotFoldBudget
    have : 13 * dd.length ≤ 13 * (35 * (j + 1) / 32 + 1) := Nat.mul_le_mul_left _ (by omega)
    have : 16 * dd.length ≤ 16 * (35 * (j + 1) / 32 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro _
    have st : StoresInt nqEnd (workSlot 272) (LLLState.nearestQuotient a d) := by
      refine ⟨_, _, stored mpos, ?_⟩
      rw [nearestEq]
      simp only [mpos, decide_true, Bool.and_true, ↓reduceIte]
      cases neg <;> simp [signedLimbValue, limbValue]
    refine st.frame ?_
    intro offset hoff
    rw [finEq 272 (by decide) (by omega) offset hoff, hfs, mem_pc]
  · intro _
    refine ⟨_, digits, sF, ?_⟩
    have aEq : a = if neg then -(A : ℤ) else A := by rw [← vP]; rfl
    have sv : signedLimbValue ((neg ^^ decide (Q % 2 = 1)) && decide (digits.length ≠ 0)) digits =
        if (neg ^^ decide (Q % 2 = 1)) then -V else V := by
      by_cases e : digits.length = 0
      · have : digits = [] := List.eq_nil_of_length_eq_zero e
        subst this
        simp only [limbValue, Nat.cast_zero] at vF
        rw [← vF]
        simp [signedLimbValue, limbValue]
      · have e' : decide (digits.length ≠ 0) = true := decide_eq_true e
        rw [e', Bool.and_true]
        unfold signedLimbValue
        rw [vF]
    rw [sv, nearestEq, aEq]
    by_cases odd : Q % 2 = 1
    · rw [hVdef, if_pos odd]
      cases neg <;> simp [odd, dval] <;> ring
    · rw [hVdef, if_neg odd]
      cases neg <;> simp [odd, dval] <;> ring
  · rw [if_neg (fun h => mz (zeroIff.1 h))]
    exact fpc
  · refine ⟨fun reg h => (fmain reg h).trans (fsMain reg h), ?_⟩
    intro i hi out
    have n272 : i ≠ 272 := by intro e; subst e; simp at out
    have nT : i ≠ T := by intro e; rw [e, hT] at out; simp at out
    exact (slotEq i hi n272 nT).trans (finEq i hi nT)

end HermiteSVP.RiscvCandidate.MainExecution
