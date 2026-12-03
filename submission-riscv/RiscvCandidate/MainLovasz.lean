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
theorem run_lovaszBits {n : Nat} (state : State) (native : LLLState n n) (k : Fin n) (nB pB cB dB sB xB : Nat)
    (positive : 0 < k.val) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 291))
    (index : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (stored : NativeStored state native)
    (deltaNumerator : StoresInt state (workSlot 284) 77)
    (deltaDenominator : StoresInt state (workSlot 285) 96)
    (nextBound : nextDeterminant native k ≤ 2^nB) (previousBound : previousDeterminant native k ≤ 2^pB)
    (coefficientBound : (pivotCoefficient native k).natAbs ≤ 2^cB) (pivotBound : pivotDeterminant native k ≤ 2^dB)
    (productBound : nextDeterminant native k * previousDeterminant native k ≤ 2^sB)
    (squareBound : (pivotCoefficient native k * pivotCoefficient native k).natAbs ≤ 2^sB)
    (numeratorBound : (numerator native k).natAbs ≤ 2^xB)
    (pivotSquareBound : pivotDeterminant native k * pivotDeterminant native k ≤ 2^xB)
    (nCap : nB ≤ 300) (pCap : pB ≤ 300) (cCap : cB ≤ 300) (dCap : dB ≤ 300) (sCap : sB ≤ 7000) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles + 4 ≤ 6 + (lovaszMulBudget nB pB + lovaszMulBudget cB cB +
        (addSubCallBudget sB + 4) + 1 + lovaszMulBudget dB dB) + (36 + 15 * (xB/32+1)) ∧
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
      numeratorStored,squareStored,arithmeticEffect⟩ :=
    run_arithmeticBits (initialEnd state) k.val (nextDeterminant native k) (previousDeterminant native k)
      (pivotCoefficient native k) (pivotDeterminant native k) nB pB cB dB sB positive (by have h:=k.isLt; omega)
      initial.2.1 initial.1 nextStored previousStored coefficientStored pivotStored
      (by simpa using nextBound) (by simpa using previousBound) coefficientBound (by simpa using pivotBound)
      (by rw [Int.natAbs_mul]; simpa using productBound) squareBound nCap pCap cCap dCap sCap
  obtain ⟨sX,dX,storedX,valueX⟩ := numeratorStored
  obtain ⟨sY,dY,storedY,valueY⟩ := squareStored
  obtain ⟨finish,t2,c2,testRun,testBudget,testPC,testMemory,testMain⟩ :=
    Lcmp.run_lcmp computed k.val sX sY dX dY positive (by have h:=k.isLt; omega) arithmeticPC
      arithmeticControl.index storedX storedY
  have lengthX : dX.length ≤ xB/32+1 :=
    LimbCapacity.stored_length_le computed _ sX dX _ storedX (by rw [valueX]; exact numeratorBound)
  have lengthY : dY.length ≤ xB/32+1 :=
    LimbCapacity.stored_length_le computed _ sY dY _ storedY (by
      rw [valueY, Int.natAbs_mul]; simpa using pivotSquareBound)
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
  · have : max dX.length dY.length ≤ xB/32+1 := max_le lengthX lengthY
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
  have kb : k.val < 8 := by have := k.isLt; omega
  have nextB : nextDeterminant native k ≤ 2^(35*(k.val+1)) := by
    simpa [nextDeterminant] using determinants ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩
  have previousB : previousDeterminant native k ≤ 2^(35*(k.val-1)) := by
    simpa [previousDeterminant] using determinants ⟨k.val-1,Nat.lt_succ_of_lt (previousRow k).isLt⟩
  have pivotB : pivotDeterminant native k ≤ 2^(35*k.val) := by
    simpa [pivotDeterminant] using determinants ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩
  have productB : nextDeterminant native k * previousDeterminant native k ≤ 2^lovaszProductBits k.val := by
    have := Nat.mul_le_mul nextB previousB
    rw [← pow_add] at this
    exact this.trans (Nat.pow_le_pow_right (by decide) (by unfold lovaszProductBits; omega))
  have squareB : (pivotCoefficient native k * pivotCoefficient native k).natAbs ≤ 2^lovaszProductBits k.val := by
    have := mul_abs_pow_bound _ _ _ _ coefficientBound coefficientBound
    exact this.trans (Nat.pow_le_pow_right (by decide) (by unfold lovaszProductBits; omega))
  have numeratorB : (numerator native k).natAbs ≤ 2^(lovaszProductBits k.val + 1) := by
    unfold numerator
    apply add_abs_pow_bound
    · rw [Int.natAbs_mul]; simpa using productB
    · exact squareB
  have pivotSquareB : pivotDeterminant native k * pivotDeterminant native k ≤ 2^(lovaszProductBits k.val + 1) := by
    have := Nat.mul_le_mul pivotB pivotB
    rw [← pow_add] at this
    exact this.trans (Nat.pow_le_pow_right (by decide) (by unfold lovaszProductBits; omega))
  obtain ⟨finish,steps,cycles,run,cost,rest⟩ :=
    run_lovaszBits state native k (35*(k.val+1)) (35*(k.val-1)) (35*k.val-1) (35*k.val)
      (lovaszProductBits k.val) (lovaszProductBits k.val + 1) positive nle pc index stack stored
      deltaNumerator deltaDenominator nextB previousB coefficientBound pivotB productB squareB numeratorB pivotSquareB
      (by omega) (by omega) (by omega) (by omega) (by unfold lovaszProductBits; omega)
  refine ⟨finish,steps,cycles,run,?_,rest⟩
  unfold outerLovaszBudget lovaszArithmeticBudget lovaszCompareBudget
  omega

theorem pow_le_min_pow {x a b : Nat} (ha : x ≤ 2^a) (hb : x ≤ 2^b) : x ≤ 2^(min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact ha
  · rw [min_eq_right h]; exact hb

theorem le_pow_size (x : Nat) : x ≤ 2^(Nat.size x) := (Nat.lt_size_self x).le

theorem pow_size_pred_le {x : Nat} (positive : 0 < x) : 2^(Nat.size x - 1) ≤ x := by
  have : 0 < Nat.size x := Nat.size_pos.mpr positive
  exact Nat.lt_size.mp (by omega)

theorem size_sum_le {x y b : Nat} (hx : 0 < x) (hy : 0 < y) (hxy : x * y < 2^(2*b)) :
    Nat.size x + Nat.size y ≤ 2*b+1 := by
  have px := pow_size_pred_le hx
  have py := pow_size_pred_le hy
  have prod := Nat.mul_le_mul px py
  rw [← pow_add] at prod
  have lt := lt_of_le_of_lt prod hxy
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
  have sx : 0 < Nat.size x := Nat.size_pos.mpr hx
  have sy : 0 < Nat.size y := Nat.size_pos.mpr hy
  omega

theorem addSubCallBudget_mono {a b : Nat} (h : a ≤ b) : addSubCallBudget a ≤ addSubCallBudget b := by
  unfold addSubCallBudget
  have := Nat.div_le_div_right (c := 32) h
  omega

theorem numerator_parts (N P : Nat) (C : Int) :
    0 ≤ (N:Int)*P + C*C ∧ N*P ≤ ((N:Int)*P + C*C).natAbs ∧ (C*C).natAbs ≤ ((N:Int)*P + C*C).natAbs := by
  have a : (0:Int) ≤ (N:Int)*P := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have c : (0:Int) ≤ C*C := mul_self_nonneg C
  refine ⟨by linarith,?_,?_⟩
  · have : ((N*P : Nat) : Int) ≤ (((N:Int)*P + C*C).natAbs : Int) := by
      rw [Int.natAbs_of_nonneg (by linarith)]; push_cast; linarith
    exact_mod_cast this
  · have : (((C*C).natAbs : Nat) : Int) ≤ (((N:Int)*P + C*C).natAbs : Int) := by
      rw [Int.natAbs_of_nonneg (by linarith)]; push_cast; rw [abs_of_nonneg (by linarith)]; linarith
    exact_mod_cast this

theorem failing_numerator_lt (X : Int) (D p : Nat) (hp : p ≤ 96) (nonneg : 0 ≤ X)
    (h : X * 96 < ((D:Int) * D) * p) : X.natAbs < D * D := by
  have nn : (0:Int) ≤ (D:Int) * D := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have : ((D:Int) * D) * (p : Int) ≤ ((D:Int) * D) * 96 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hp) nn
  have lt : X < (D:Int) * D := by linarith
  have : (X.natAbs : Int) < ((D * D : Nat) : Int) := by
    rw [Int.natAbs_of_nonneg nonneg]; push_cast; exact lt
  exact_mod_cast this

/-- The Lovász test, with the extra bound of a failing test: then `N < d_k² ≤ 2^(2b)`,
so every operand is charged at the pivot width `b` instead of the rank width. -/
theorem run_lovaszSwap {n : Nat} (state : State) (native : LLLState n n) (k : Fin n) (b : Nat)
    (positive : 0 < k.val) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 291))
    (index : state.getReg .x19 = BitVec.ofNat 64 k.val)
    (stack : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (stored : NativeStored state native)
    (deltaNumerator : StoresInt state (workSlot 284) 77)
    (deltaDenominator : StoresInt state (workSlot 285) 96)
    (determinants : ∀ j, native.d.get j ≤ 2^(35*j.val))
    (coefficientBound : (pivotCoefficient native k).natAbs ≤ 2^(35*k.val-1))
    (pivotCap : pivotDeterminant native k ≤ 2^b)
    (coefficientCap : (pivotCoefficient native k).natAbs ≤ 2^(b-1))
    (nextPositive : 0 < nextDeterminant native k) (previousPositive : 0 < previousDeterminant native k) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ outerLovaszBudget k.val - 4 ∧
      (leftValue native k < rightValue native k → cycles ≤ lovaszSwapBudget k.val b - 4) ∧
      finish.pc = BitVec.ofNat 64
        (4096 + 4 * if leftValue native k < rightValue native k then 339 else 337) ∧
      Control finish k.val ∧ NativeStored finish native ∧
      StoresInt finish (workSlot 278) (numerator native k) ∧
      WorkEffect (initialEnd state) finish [256,257,278,258,256,259] := by
  by_cases fails : leftValue native k < rightValue native k
  · have kb : k.val < 8 := by have := k.isLt; omega
    have nextB : nextDeterminant native k ≤ 2^(35*(k.val+1)) := by
      simpa [nextDeterminant] using determinants ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩
    have previousB : previousDeterminant native k ≤ 2^(35*(k.val-1)) := by
      simpa [previousDeterminant] using determinants ⟨k.val-1,Nat.lt_succ_of_lt (previousRow k).isLt⟩
    have pivotB : pivotDeterminant native k ≤ 2^(35*k.val) := by
      simpa [pivotDeterminant] using determinants ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩
    generalize hN : nextDeterminant native k = N at nextB nextPositive
    generalize hP : previousDeterminant native k = P at previousB previousPositive
    generalize hD : pivotDeterminant native k = D at pivotB pivotCap
    generalize hC : pivotCoefficient native k = C at coefficientBound coefficientCap
    have numEq : numerator native k = (N:Int)*P + C*C := by
      unfold numerator; rw [hN, hP, hC]
    have failEq : numerator native k * 96 < ((D:Int) * D) * lovaszNumerator k.val := by
      have h := fails
      unfold leftValue rightValue at h
      rw [hD] at h
      exact h
    rw [numEq] at failEq
    have parts := numerator_parts N P C
    have p89 := lovaszNumerator_le k.val
    have below := failing_numerator_lt _ D _ (by omega) parts.1 failEq
    have DD : D * D ≤ 2^(2*b) := by
      have := Nat.mul_le_mul pivotCap pivotCap
      rwa [← pow_add, show b + b = 2*b by omega] at this
    have numSmall : ((N:Int)*P + C*C).natAbs < 2^(2*b) := lt_of_lt_of_le below DD
    have prodLe := parts.2.1
    have sqLe := parts.2.2
    have productWide : N * P ≤ 2^lovaszProductBits k.val := by
      have := Nat.mul_le_mul nextB previousB
      rw [← pow_add] at this
      exact this.trans (Nat.pow_le_pow_right (by decide) (by unfold lovaszProductBits; omega))
    have squareWide : (C * C).natAbs ≤ 2^lovaszProductBits k.val := by
      have := mul_abs_pow_bound _ _ _ _ coefficientBound coefficientBound
      exact this.trans (Nat.pow_le_pow_right (by decide) (by unfold lovaszProductBits; omega))
    have numWide : ((N:Int)*P + C*C).natAbs ≤ 2^(lovaszProductBits k.val + 1) := by
      apply add_abs_pow_bound
      · rw [Int.natAbs_mul]; simpa using productWide
      · exact squareWide
    have sizes := size_sum_le nextPositive previousPositive (lt_of_le_of_lt prodLe numSmall)
    have nSize : N ≤ 2^(min (35*(k.val+1)) (Nat.size N)) := pow_le_min_pow nextB (le_pow_size N)
    have pSize : P ≤ 2^(min (35*(k.val-1)) (Nat.size P)) := pow_le_min_pow previousB (le_pow_size P)
    have cSize : C.natAbs ≤ 2^(min (35*k.val-1) (b-1)) := pow_le_min_pow coefficientBound coefficientCap
    have dSize : D ≤ 2^(min (35*k.val) b) := pow_le_min_pow pivotB pivotCap
    have sProd : N * P ≤ 2^(min (lovaszProductBits k.val) (2*b)) :=
      pow_le_min_pow productWide (prodLe.trans numSmall.le)
    have sSq : (C*C).natAbs ≤ 2^(min (lovaszProductBits k.val) (2*b)) :=
      pow_le_min_pow squareWide (sqLe.trans numSmall.le)
    have xNum : (numerator native k).natAbs ≤ 2^(min (lovaszProductBits k.val + 1) (2*b)) := by
      rw [numEq]; exact pow_le_min_pow numWide numSmall.le
    have xPiv : D * D ≤ 2^(min (lovaszProductBits k.val + 1) (2*b)) := by
      apply pow_le_min_pow _ DD
      have := Nat.mul_le_mul pivotB pivotB
      rw [← pow_add] at this
      exact this.trans (Nat.pow_le_pow_right (by decide) (by unfold lovaszProductBits; omega))
    obtain ⟨finish,steps,cycles,run,cost,rest⟩ :=
      run_lovaszBits state native k (min (35*(k.val+1)) (Nat.size N)) (min (35*(k.val-1)) (Nat.size P))
        (min (35*k.val-1) (b-1)) (min (35*k.val) b)
        (min (lovaszProductBits k.val) (2*b)) (min (lovaszProductBits k.val + 1) (2*b))
        positive nle pc index stack stored deltaNumerator deltaDenominator (by rw [hN]; exact nSize)
        (by rw [hP]; exact pSize) (by rw [hC]; exact cSize) (by rw [hD]; exact dSize)
        (by rw [hN, hP]; exact sProd) (by rw [hC]; exact sSq) xNum (by rw [hD]; exact xPiv)
        (by omega) (by omega) (by omega) (by omega) (by unfold lovaszProductBits; omega)
    have m1 := lovaszMulBudget_mono (min_le_left (35*(k.val+1)) (Nat.size N)) (min_le_left (35*(k.val-1)) (Nat.size P))
    have m2 := lovaszMulBudget_mono (min_le_left (35*k.val-1) (b-1)) (min_le_left (35*k.val-1) (b-1))
    have m3 := lovaszMulBudget_mono (min_le_left (35*k.val) b) (min_le_left (35*k.val) b)
    have a1 := addSubCallBudget_mono (min_le_left (lovaszProductBits k.val) (2*b))
    have x1 := Nat.div_le_div_right (c := 32) (min_le_left (lovaszProductBits k.val + 1) (2*b))
    have q1 := lovaszMulBudget_pair (a := min (35*(k.val+1)) (Nat.size N)) (c := min (35*(k.val-1)) (Nat.size P)) (b := b)
      (by have := min_le_right (35*(k.val+1)) (Nat.size N); have := min_le_right (35*(k.val-1)) (Nat.size P); omega)
    have q2 := lovaszMulBudget_mono (min_le_right (35*k.val-1) (b-1)) (min_le_right (35*k.val-1) (b-1))
    have q3 := lovaszMulBudget_mono (min_le_right (35*k.val) b) (min_le_right (35*k.val) b)
    have b1 := addSubCallBudget_mono (min_le_right (lovaszProductBits k.val) (2*b))
    have y1 := Nat.div_le_div_right (c := 32) (min_le_right (lovaszProductBits k.val + 1) (2*b))
    have outer : cycles ≤ outerLovaszBudget k.val - 4 := by
      unfold outerLovaszBudget lovaszArithmeticBudget lovaszCompareBudget
      omega
    have raw : cycles ≤ lovaszSwapRaw b - 4 := by
      unfold lovaszSwapRaw
      omega
    refine ⟨finish,steps,cycles,run,outer,fun _ => ?_,rest⟩
    unfold lovaszSwapBudget
    rcases le_total (outerLovaszBudget k.val) (lovaszSwapRaw b) with h | h
    · rw [min_eq_left h]; exact outer
    · rw [min_eq_right h]; exact raw
  · obtain ⟨finish,steps,cycles,run,cost,rest⟩ :=
      run_lovasz state native k positive nle pc index stack stored deltaNumerator deltaDenominator
        determinants coefficientBound
    exact ⟨finish,steps,cycles,run,cost,fun h => absurd h fails,rest⟩

/-- A failing Lovász test bounds the product of the two neighbouring determinants. -/
theorem fails_pair_lt {n : Nat} (native : LLLState n n) (k : Fin n) (b : Nat)
    (pivotCap : pivotDeterminant native k ≤ 2^b) (fails : leftValue native k < rightValue native k) :
    nextDeterminant native k * previousDeterminant native k < 2^(2*b) := by
  generalize hN : nextDeterminant native k = N
  generalize hP : previousDeterminant native k = P
  generalize hD : pivotDeterminant native k = D at pivotCap
  generalize hC : pivotCoefficient native k = C
  have numEq : numerator native k = (N:Int)*P + C*C := by
    unfold numerator; rw [hN, hP, hC]
  have failEq : numerator native k * 96 < ((D:Int) * D) * lovaszNumerator k.val := by
    have h := fails
    unfold leftValue rightValue at h
    rw [hD] at h
    exact h
  rw [numEq] at failEq
  have parts := numerator_parts N P C
  have p89 := lovaszNumerator_le k.val
  have below := failing_numerator_lt _ D _ (by omega) parts.1 failEq
  have DD : D * D ≤ 2^(2*b) := by
    have := Nat.mul_le_mul pivotCap pivotCap
    rwa [← pow_add, show b + b = 2*b by omega] at this
  exact lt_of_le_of_lt parts.2.1 (lt_of_lt_of_le below DD)

end HermiteSVP.RiscvCandidate.MainLovasz
