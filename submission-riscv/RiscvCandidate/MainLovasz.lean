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
    exact entry.frame (frame _ (by have hi:=i.isLt; have hj:=j.isLt; omega))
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
      numeratorStored,leftStored,rightStored,arithmeticEffect,leftBound,rightBound⟩ :=
    run_arithmetic (initialEnd state) k.val (nextDeterminant native k) (previousDeterminant native k)
      (pivotCoefficient native k) (pivotDeterminant native k) positive (by have h:=k.isLt; omega)
      initial.2.1 initial.1 nextStored previousStored coefficientStored pivotStored
      (transfer deltaDenominator)
      (by simpa [nextDeterminant] using determinants ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩)
      (by simpa [previousDeterminant] using determinants ⟨k.val-1,Nat.lt_succ_of_lt (previousRow k).isLt⟩)
      coefficientBound
      (by simpa [pivotDeterminant] using determinants ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩)
  obtain ⟨finish,t2,testRun,testBudget,testPC,testControl,testEffect⟩ :=
    run_test computed k.val (leftValue native k) (rightValue native k)
      arithmeticPC arithmeticControl leftStored rightStored leftBound rightBound
      (by
        unfold leftValue numerator
        apply mul_nonneg ?_ (by decide)
        exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
          (mul_self_nonneg _))
      (by unfold rightValue; positivity)
  have effect := arithmeticEffect.trans testEffect
  have initialStored : NativeStored (initialEnd state) native := by
    exact ⟨fun i j => transfer (stored.basis i j),
      fun i j lower => transfer (stored.coefficients i j lower),
      fun i => transfer (stored.determinants i)⟩
  refine ⟨finish,2+t1+t2,2+c1+t2,((run_initial state pc).thenDo arithmeticRun).thenDo testRun,
    by unfold outerLovaszBudget; omega,testPC,testControl,?_,?_,?_⟩
  · apply nativeStored_frame native nle initialStored effect
    intro slot member
    simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · exact testEffect.frame 278 (by decide) (by simp) numeratorStored
  · simpa using effect

end HermiteSVP.RiscvCandidate.MainLovasz
