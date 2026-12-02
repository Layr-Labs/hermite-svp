import RiscvCandidate.MainLovaszControl

namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem nativeStored_frame {n : Nat} {start finish : State} {written : List Nat}
    (native : LLLState n n) (nle : n ≤ 8) (stored : NativeStored start native)
    (effect : WorkEffect start finish written) (temporary : ∀ index ∈ written, 256 ≤ index) :
    NativeStored finish native := by
  have frame (index : Nat) (below : index < 256) :
      SlotMemoryEq start finish (workSlot index) := by
    apply effect.memory index (by omega)
    intro member
    have h := temporary index member
    omega
  constructor
  · intro i j
    have entry := stored.basis i j
    rw [basisSlot_work] at entry ⊢
    exact (shadow_of_frame (frame _ (by have hi:=i.isLt; have hj:=j.isLt; omega))).trans entry
  · intro i j lower
    have entry := stored.coefficients i j lower
    rw [coefficientSlot_work] at entry ⊢
    exact entry.frame (frame _ (by have hi:=i.isLt; have hj:=j.isLt; omega))
  · intro i
    have entry := stored.determinants i
    rw [determinantSlot_work] at entry ⊢
    exact entry.frame (frame _ (by have hi:=i.isLt; omega))

def previousRow {n : Nat} (k : Fin n) : Fin n :=
  ⟨k.val-1,Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
def nextDeterminant {n : Nat} (native : LLLState n n) (k : Fin n) : Nat :=
  native.d.get ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩
def previousDeterminant {n : Nat} (native : LLLState n n) (k : Fin n) : Nat :=
  native.d.get ⟨k.val-1,Nat.lt_succ_of_lt (previousRow k).isLt⟩
def pivotDeterminant {n : Nat} (native : LLLState n n) (k : Fin n) : Nat :=
  native.d.get ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩
def pivotCoefficient {n : Nat} (native : LLLState n n) (k : Fin n) : Int :=
  (native.ν.getRow k).get (previousRow k)
def numerator {n : Nat} (native : LLLState n n) (k : Fin n) : Int :=
  (nextDeterminant native k : Int) * previousDeterminant native k +
    pivotCoefficient native k * pivotCoefficient native k
def leftValue {n : Nat} (native : LLLState n n) (k : Fin n) : Int := numerator native k * 96
def rightValue {n : Nat} (native : LLLState n n) (k : Fin n) : Int :=
  ((pivotDeterminant native k : Int) * pivotDeterminant native k) * lovaszNumerator k.val

/-- This is the integer Lovász inequality used by native LLL at δ_k = p_k/96. -/
theorem values_lovasz {n : Nat} (native : LLLState n n) (k : Fin n) :
    leftValue native k =
      96 * ((nextDeterminant native k : Int) * previousDeterminant native k +
        pivotCoefficient native k ^ 2) ∧
    rightValue native k = (lovaszNumerator k.val : Int) * (pivotDeterminant native k : Int)^2 := by
  simp only [leftValue,rightValue,numerator]
  constructor <;> ring

/-- The exact machine computes and tests the native state's Lovász condition.
It reaches instruction 339 on failure and 337 on success; no native-state
entry has yet changed. The numerator is retained for the swap update. -/
theorem run_lovasz {n : Nat} (state : State) (native : LLLState n n) (k : Fin n)
    (positive : 0 < k.val) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 291))
    (index : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (stored : NativeStored state native)
    (deltaNumerator : StoresInt state (workSlot 284) 77)
    (deltaDenominator : StoresInt state (workSlot 285) 96)
    (determinants : ∀ j, native.d.get j ≤ 2^(35*j.val))
    (coefficientBound : (pivotCoefficient native k).natAbs ≤ 2^(35*k.val-1)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ outerLovaszBudget k.val - 4 ∧
      finish.pc = BitVec.ofNat 64
        (4096 + 4 * if leftValue native k < rightValue native k then 339 else 337) ∧
      Control finish k.val ∧ NativeStored finish native ∧
      StoresInt finish (workSlot 278) (numerator native k) ∧
      WorkEffect (initialEnd state) finish [256,257,278,258,256,259] := by
  have initial := initialEnd_fields state k.val positive pc index stack
  have transfer {address : Word} {value : Int} (entry : StoresInt state address value) :
      StoresInt (initialEnd state) address value :=
    entry.frame (fun _ _ => initial.2.2.1 _)
  have nextStored : StoresInt (initialEnd state) (workSlot (192+(k.val+1)))
      (nextDeterminant native k) := by
    apply transfer
    simpa [nextDeterminant,determinantSlot_work] using stored.determinants
      ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩
  have previousStored : StoresInt (initialEnd state) (workSlot (192+(k.val-1)))
      (previousDeterminant native k) := by
    apply transfer
    simpa [previousDeterminant,determinantSlot_work] using stored.determinants
      ⟨k.val-1,Nat.lt_succ_of_lt (previousRow k).isLt⟩
  have coefficientStored : StoresInt (initialEnd state) (workSlot (64+8*k.val+(k.val-1)))
      (pivotCoefficient native k) := by
    apply transfer
    simpa [pivotCoefficient,previousRow,coefficientSlot_work] using
      stored.coefficients k (previousRow k) (Nat.sub_le _ _)
  have pivotStored : StoresInt (initialEnd state) (workSlot (192+k.val))
      (pivotDeterminant native k) := by
    apply transfer
    simpa [pivotDeterminant,determinantSlot_work] using stored.determinants
      ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩
  obtain ⟨computed,t1,c1,arithmeticRun,arithmeticBudget,arithmeticPC,arithmeticControl,
      numeratorStored,squareStored,arithmeticEffect,numeratorBound,squareBound⟩ :=
    run_arithmetic (initialEnd state) k.val (nextDeterminant native k) (previousDeterminant native k)
      (pivotCoefficient native k) (pivotDeterminant native k) positive (by have h:=k.isLt; omega)
      initial.2.1 initial.1 nextStored previousStored coefficientStored pivotStored
      (by simpa [nextDeterminant] using determinants ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩)
      (by simpa [previousDeterminant] using determinants ⟨k.val-1,Nat.lt_succ_of_lt (previousRow k).isLt⟩)
      coefficientBound
      (by simpa [pivotDeterminant] using determinants ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩)
  obtain ⟨sX,dX,storedX,valueX⟩ := numeratorStored
  obtain ⟨sY,dY,storedY,valueY⟩ := squareStored
  obtain ⟨finish,t2,c2,testRun,testBudget,testPC,testMemory,testMain⟩ :=
    Lcmp.run_lcmp computed k.val sX sY dX dY positive (by have h:=k.isLt; omega) arithmeticPC
      arithmeticControl.index storedX storedY
  have lengthX : dX.length ≤ (lovaszProductBits k.val + 1)/32+1 :=
    LimbCapacity.stored_length_le computed _ sX dX _ storedX (by rw [valueX]; exact numeratorBound)
  have lengthY : dY.length ≤ (lovaszProductBits k.val + 1)/32+1 :=
    LimbCapacity.stored_length_le computed _ sY dY _ storedY (by
      rw [valueY]; exact squareBound.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have testEffect : WorkEffect computed finish [] :=
    WorkEffect.of_memory testMain testMemory
  have effect := arithmeticEffect.trans testEffect
  have initialStored : NativeStored (initialEnd state) native := by
    exact ⟨fun i j => (initial.2.2.1 _).trans (stored.basis i j),
      fun i j lower => transfer (stored.coefficients i j lower),
      fun i => transfer (stored.determinants i)⟩
  have numeratorNonneg : 0 ≤ numerator native k := by
    unfold numerator
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (mul_self_nonneg _)
  have absX : (limbValue dX : Int) = numerator native k := by
    have h := signedLimbValue_natAbs sX dX
    rw [valueX] at h
    unfold numerator
    rw [← h]
    exact Int.natAbs_of_nonneg numeratorNonneg
  have absY : (limbValue dY : Int) =
      (pivotDeterminant native k : Int) * pivotDeterminant native k := by
    have h := signedLimbValue_natAbs sY dY
    rw [valueY] at h
    rw [← h]
    exact Int.natAbs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have condition : (96 * (limbValue dX : Int) < (lovaszNumerator k.val : Int) * (limbValue dY : Int)) ↔
      leftValue native k < rightValue native k := by
    rw [absX, absY]
    unfold leftValue rightValue
    constructor <;> intro h <;> linarith
  refine ⟨finish,2+t1+t2,2+c1+c2,((run_initial state pc).thenDo arithmeticRun).thenDo testRun,
    ?_,?_,arithmeticControl.after testMain,?_,?_,?_⟩
  · have : max dX.length dY.length ≤ (lovaszProductBits k.val + 1)/32+1 := max_le lengthX lengthY
    unfold outerLovaszBudget lovaszCompareBudget
    omega
  · rw [testPC]
    by_cases h : leftValue native k < rightValue native k
    · rw [if_pos (condition.2 h), if_pos h]
    · rw [if_neg (fun q => h (condition.1 q)), if_neg h]
  · apply nativeStored_frame native nle initialStored effect
    intro slot member
    simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl <;> decide
  · exact StoresInt.frame (start := computed) (value := numerator native k) ⟨sX,dX,storedX,valueX⟩
      (fun offset _ => testMemory _)
  · apply WorkEffect.mono effect
    intro x member
    simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    omega

end HermiteSVP.RiscvCandidate.MainLovasz
