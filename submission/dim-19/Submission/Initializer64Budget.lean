import Submission.Initializer64Plan
import Submission.TargetFullBudget

/-! Exact source-call counts and control envelopes for the dynamic initializer. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace HermiteSVP.Lll.Initializer64Budget
open Initializer64

theorem flatMap_range_length {α : Type} (f : Nat → List α) (n : Nat) :
    ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,List.flatMap_append,Finset.sum_range_succ,ih]

theorem flatMap_constant_length {α β : Type} (xs : List α) (f : α → List β) (length : Nat)
    (same : ∀i∈xs,(f i).length=length) : (xs.flatMap f).length=xs.length*length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,same x (by simp),ih (by intro i hi;exact same i (by simp [hi]))]
    simp only [List.length_cons]
    ring

theorem gramCell_length (n i j : Nat) : (gramCell n i j).length=2+3*n := by
  have count := flatMap_constant_length (List.range n) (gramStep i j) 3 (by intro k _;rfl)
  simp only [gramCell,List.length_append,List.length_singleton,count,List.length_range]
  omega

theorem gramPlan_length (n : Nat) : (gramPlan n).length=n*n*(2+3*n) := by
  unfold gramPlan
  rw [flatMap_constant_length _ _ (n*(2+3*n))]
  · simp only [List.length_range];ring
  · intro i _
    rw [flatMap_constant_length _ _ (2+3*n)]
    · simp only [List.length_range]
    · intro j _;exact gramCell_length n i j

theorem schurCell_length (i j : Nat) : (schurCell i j).length=if j=0 then 1 else 4*j := by
  by_cases zero : j=0
  · simp [schurCell,zero]
  · have count := flatMap_constant_length (List.range' 1 (j-1)) (sigmaStep i j) 4 (by intro p _;rfl)
    simp only [schurCell,if_neg zero,List.length_append,count,List.length_range',List.length_cons,List.length_nil]
    omega

def schurMass (n : Nat) : Nat := ∑ i ∈ Finset.range n,
  ∑ j ∈ Finset.range (i+1), if j=0 then 1 else 4*j

theorem plan_length (n : Nat) :
    (plan n).length=n*n*(2+3*n)+n*n+schurMass n+n+1 := by
  simp only [plan,List.length_append,gramPlan_length,schurPlan,zeroNu,
    flatMap_range_length,List.length_map,List.length_range,determinantPlan,List.length_cons,List.length_nil]
  simp only [schurCell_length,schurMass,Finset.sum_const,Finset.card_range,smul_eq_mul]
  omega

theorem schurMass_mono (n N : Nat) (hn : n ≤ N) : schurMass n ≤ schurMass N := by
  unfold schurMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (by intros;omega)

theorem initializer_calls (n : Nat) (small : n ≤ 64) : (plan n).length ≤ 973569 := by
  rw [plan_length]
  have mass := schurMass_mono n 64 small
  have evaluated : schurMass 64=174784 := by decide
  have square : n*n ≤ 64*64 := Nat.mul_le_mul small small
  have cubic : n*n*(2+3*n) ≤ 64*64*(2+3*64) := Nat.mul_le_mul square (by omega)
  omega

/-- Loop costs exclude call-site pointer setup (charged by call_setup_cost).
Each for-loop contributes7 per iteration,4 at exit, and2 to initialize its counter. -/
def forControl (iterations : Nat) : Nat := 7*iterations+6

def initializerControl (n : Nat) : Nat :=
  forControl n+n*(forControl n+n*forControl n)+
  forControl n+n*forControl n+
  forControl n+(∑ i ∈ Finset.range n,
    (3+forControl (i+1)+(∑ j ∈ Finset.range (i+1), (4+forControl (j-1)))))+
  forControl n

theorem forControl_mono (n N : Nat) (hn : n ≤ N) : forControl n ≤ forControl N := by unfold forControl;omega

/-- A deliberately generous envelope for the initializer's ordinary control instructions. -/
theorem initializer_control (n : Nat) (small : n ≤ 64) : initializerControl n ≤ 10000000 := by
  have fc : forControl n ≤ 454 := forControl_mono n 64 small
  have terms : ∑ i ∈ Finset.range n,
      (3+forControl (i+1)+(∑ j ∈ Finset.range (i+1), (4+forControl (j-1)))) ≤ 64*(3+454+64*458) := by
    calc
      _  ≤  ∑ i ∈ Finset.range n, (3+454+64*458) := by
        apply Finset.sum_le_sum
        intro i hi
        have iSmall : i+1 ≤ 64 := by have := Finset.mem_range.mp hi;omega
        have fi : forControl (i+1) ≤ 454 := forControl_mono (i+1) 64 iSmall
        have js : ∑ j ∈ Finset.range (i+1), (4+forControl (j-1)) ≤ 64*458 := by
          calc
            _  ≤  ∑ j ∈ Finset.range (i+1), 458 := by
              apply Finset.sum_le_sum
              intro j hj
              have fj : forControl (j-1) ≤ 454 := forControl_mono (j-1) 64 (by have := Finset.mem_range.mp hj;omega)
              omega
            _ = (i+1)*458 := by simp
            _  ≤  _ := Nat.mul_le_mul_right _ iSmall
        omega
      _ = n*(3+454+64*458) := by simp
      _  ≤  _ := Nat.mul_le_mul_right _ small
  have nfc : n*forControl n ≤ 64*454 := Nat.mul_le_mul small fc
  have nested : n*(forControl n+n*forControl n) ≤ 64*(454+64*454) := Nat.mul_le_mul small (by omega)
  unfold initializerControl
  omega

def floorCall : Call → Nat | .floor _ _ _ => 1 | _ => 0
def floors (calls : List Call) : Nat := (calls.map floorCall).sum

theorem floors_append (xs ys : List Call) : floors (xs++ys)=floors xs+floors ys := by simp [floors]

theorem floors_flatMap_constant (xs : List Nat) (f : Nat → List Call) (count : Nat)
    (same : ∀i∈xs,floors (f i)=count) : floors (xs.flatMap f)=xs.length*count := by
  induction xs with
  | nil => simp [floors]
  | cons x xs ih =>
    rw [List.flatMap_cons,floors_append,same x (by simp),ih (by intro i hi;exact same i (by simp [hi]))]
    simp only [List.length_cons]
    ring

theorem floors_flatMap_range (f : Nat → List Call) (n : Nat) :
    floors ((List.range n).flatMap f)=∑i∈Finset.range n,floors (f i) := by
  induction n with
  | zero => simp [floors]
  | succ n ih => simp [List.range_succ,List.flatMap_append,floors_append,Finset.sum_range_succ,ih]

theorem gramCell_floors (n i j : Nat) : floors (gramCell n i j)=0 := by
  have mid := floors_flatMap_constant (List.range n) (gramStep i j) 0 (by intro k _;rfl)
  simp only [gramCell,floors_append,mid]
  simp [floors,floorCall]

theorem schurCell_floors (i j : Nat) : floors (schurCell i j)=j-1 := by
  by_cases zero : j=0
  · simp [schurCell,zero,floors,floorCall]
  · have mid := floors_flatMap_constant (List.range' 1 (j-1)) (sigmaStep i j) 1 (by intro p _;rfl)
    simp only [schurCell,if_neg zero,floors_append,mid]
    simp [floors,floorCall]

def floorMass (n : Nat) : Nat := ∑i∈Finset.range n,∑j∈Finset.range (i+1),(j-1)

theorem plan_floors (n : Nat) : floors (plan n)=floorMass n := by
  have gram : floors (gramPlan n)=0 := by
    simp [gramPlan,floors_flatMap_range,gramCell_floors]
  have zero : floors (zeroNu n)=0 := by
    simp only [zeroNu,floors_flatMap_range]
    simp [floors,List.map_map,Function.comp_def,floorCall]
  have determinant : floors (determinantPlan n)=0 := by
    simp [determinantPlan,floors,List.map_map,Function.comp_def,floorCall]
  simp only [plan,floors_append,gram,schurPlan,zero,determinant,zero_add,add_zero,
    floors_flatMap_range,schurCell_floors,floorMass]

theorem initializer_floors (n : Nat) (small : n ≤ 64) : floors (plan n) ≤ 41664 := by
  rw [plan_floors]
  have mono : floorMass n ≤ floorMass 64 := by
    unfold floorMass
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono small) (by intros;omega)
  have evaluated : floorMass 64=41664 := by decide
  omega

end HermiteSVP.Lll.Initializer64Budget
