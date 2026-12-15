import Submission.CellReductionProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellReduction64 CellOperationSafety64 LLLBounds
open CellSafety64 (Digits)

def doubleDigits (j : Nat) : Nat := TargetBudget.digits (70*(j+1)+2)
def columnAnnotations (values : Heap) (n j : Nat) : Annotated := guardAnnotations j++
  if executeCalls (guardPlan j) values (wide 2)<0 then
    quotientAnnotations j (TargetBudget.determinantDigits (j+1)) (doubleDigits j)++updateAllAnnotations n j
  else []

theorem columnAnnotations_calls (values : Heap) (n j : Nat) :
    calls (columnAnnotations values n j)=CellReductionSafety64.selectedCalls values n j := by
  unfold columnAnnotations CellReductionSafety64.selectedCalls
  rw [calls_append,guardAnnotations_calls]
  split_ifs
  · rw [calls_append,quotientAnnotations_calls,updateAllAnnotations_calls];rfl
  · rfl

theorem native_column_profiles {n steps : Nat} (values : Heap) (nativeState : Core.State n n) (k j : Fin n)
    (small : n ≤ 64) (count : steps ≤ 63) (before : j.val < k.val)
    (view : Controller64.NativeView (activeProject values k.val) nativeState)
    (phase : TargetBounds.SizeBounds k (TargetBounds.stageLimit steps) nativeState)
    (gram : TargetBounds.GramGrowth n (dAt nativeState)) : Profiles (columnAnnotations values n j.val) values := by
  have other : j≠k := by intro eq;subst j;omega
  have dEq : values (determinant (j.val+1))=D nativeState j.succ :=
    CellReductionSafetyNative64.determinant_eq view j.succ
  have positive : 0 < values (determinant (j.val+1)) := by rw [dEq];exact phase.positive j.succ
  have preciseD : Digits (values (determinant (j.val+1))) (TargetBudget.determinantDigits (j.val+1)) := by
    rw [dEq];exact CellProfileNativeBounds64.phase_determinant phase gram j.succ
  have den : Digits (values (determinant (j.val+1))) 141 := by
    exact Initializer64Safety.digits_mono preciseD (by unfold TargetBudget.determinantDigits TargetBudget.digits;have := j.isLt;omega)
  have entry (l : Fin n) (below : l.val < k.val) : Digits (values (activeNu l.val)) 213 := by
    rw [CellReductionSafetyNative64.active_nu_eq view l below]
    exact ⟨by decide,(TargetOperandBounds.active_coefficient small count phase gram l below).mono (by decide)⟩
  have q : Digits (CellReductionSafety64.columnQuotient values j.val) 73 := by
    rw [CellReductionSafetyNative64.quotient_eq view j before]
    exact CellProfileNativeBounds64.quotient count phase j before
  have double : Digits (values (determinant (j.val+1))+values (determinant (j.val+1))) (doubleDigits j.val) := by
    apply CellProfileNativeBounds64.digits_bound _ _ (by omega)
    have power := gram.power (j.val+1) (by omega)
    have power : values (determinant (j.val+1))≤(2:Int)^(70*(j.val+1)) := by
      have raw : dAt nativeState (j.val+1)≤(2:Int)^(70*(j.val+1)) := by
        simpa only [TargetBounds.A,←pow_mul] using power
      have atEq : dAt nativeState (j.val+1)=D nativeState j.succ := by
        rw [dAt,dite_eq_left (by omega)]
        congr 1
      rw [dEq,←atEq]
      exact raw
    rw [abs_of_pos (by omega : 0 < values (determinant (j.val+1))+values (determinant (j.val+1)))]
    calc
      _ ≤ (2:Int)^(70*(j.val+1))+2^(70*(j.val+1)) := add_le_add power power
      _ = 2^(70*(j.val+1)+1) := by rw [pow_succ];ring
      _ < 2^(70*(j.val+1)+2) := pow_lt_pow_right₀ (by decide) (by omega)
  rw [columnAnnotations,profiles_append,guardAnnotations_calls]
  refine ⟨guard_profiles values j.val (entry j before) den,?_⟩
  split_ifs
  · rw [profiles_append,quotientAnnotations_calls]
    have denFrame := guard_frame values j.val (determinant (j.val+1)) (by simp [determinant])
    refine ⟨quotient_profiles _ j.val (TargetBudget.determinantDigits (j.val+1)) (doubleDigits j.val) ?_ ?_ ?_ ?_ ?_,?_⟩
    · rw [guard_sum];exact digits_add (entry j before) (entry j before)
    · rw [denFrame];exact preciseD
    · rw [denFrame];exact positive
    · rw [denFrame];exact double
    · rw [guard_sum,denFrame];exact q
    · change Profiles (updateAllAnnotations n j.val) (prepared values j.val)
      have frame (cell : Cell) (notWide : cell.kind≠.wide) (notQ : cell≠quotient) :=
        prepared_frame values j.val cell notWide notQ
      apply updateAll_profiles
      · rw [CellReductionSafetyNative64.prepared_q view j before]
        exact CellProfileNativeBounds64.quotient count phase j before
      · intro l hl
        rw [frame (basis j.val l) (by simp [basis]) (by simp [basis,quotient]),
          CellReductionSafetyNative64.basis_eq view j ⟨l,hl⟩ other]
        exact Initializer64Safety.digits_of_bits _ 38 2 (by decide) (by decide) (phase.otherCoordinates j other ⟨l,hl⟩)
      · intro l hl
        rw [frame (activeBasis l) (by simp [activeBasis]) (by simp [activeBasis,quotient]),
          CellReductionSafetyNative64.active_basis_eq view ⟨l,hl⟩]
        exact Initializer64Safety.digits_of_bits _ 2345 74 (by decide) (by decide) (phase.coordinate_bound count ⟨l,hl⟩)
      · intro l hl
        rw [frame (nu j.val l) (by simp [nu]) (by simp [nu,quotient]),
          CellReductionSafetyNative64.nu_eq view j ⟨l,by omega⟩ other hl]
        exact CellProfileNativeBounds64.other_coefficient phase j ⟨l,by omega⟩ other hl
      · intro l hl
        rw [frame (activeNu l) (by simp [activeNu]) (by simp [activeNu,quotient])]
        exact entry ⟨l,by omega⟩ (show l < k.val by omega)
      · rw [frame (determinant (j.val+1)) (by simp [determinant]) (by simp [determinant,quotient])]
        exact preciseD
  · trivial

end HermiteSVP.Lll.CellProfileCost64
