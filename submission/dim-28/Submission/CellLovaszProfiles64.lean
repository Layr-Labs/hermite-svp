import Submission.CellColumnProfileCost64
import Submission.CellLovaszSafety64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellReduction64 CellOperationSafety64 CellLovasz64 LLLBounds
open CellSafety64 (Digits)

def sumWidth (dp dn pv : Nat) : Nat := max (dn+dp) (pv+pv)+1
def lovaszAnnotations (k : Nat) : Annotated :=
  let dp := TargetBudget.determinantDigits (k-1)
  let dn := TargetBudget.determinantDigits (k+1)
  let pv := TargetBudget.coefficientDigits (k-1)
  let dk := TargetBudget.determinantDigits k
  [(.mul (wide 0) (determinant (k+1)) (determinant (k-1)),⟨dn,dp,0⟩),
   (.mul (wide 1) (nu k (k-1)) (nu k (k-1)),⟨pv,pv,0⟩),
   (.add (wide 2) (wide 0) (wide 1),⟨dn+dp,pv+pv,0⟩),
   (.add (wide 0) (wide 2) (wide 2),⟨sumWidth dp dn pv,sumWidth dp dn pv,0⟩),
   (.add (wide 1) (wide 0) (wide 0),⟨sumWidth dp dn pv+1,sumWidth dp dn pv+1,0⟩),
   (.mul (wide 0) (determinant k) (determinant k),⟨dk,dk,0⟩),
   (.mul (wide 2) (wide 0) constantThree,⟨dk+dk,1,0⟩),
   (.sub (wide 3) (wide 1) (wide 2),⟨sumWidth dp dn pv+2,dk+dk+1,0⟩)]

theorem lovaszAnnotations_calls (k : Nat) : calls (lovaszAnnotations k)=plan k := rfl

theorem lovasz_profiles (values : Heap) (k : Nat)
    (dp : Digits (values (determinant (k-1))) (TargetBudget.determinantDigits (k-1)))
    (dn : Digits (values (determinant (k+1))) (TargetBudget.determinantDigits (k+1)))
    (pv : Digits (values (nu k (k-1))) (TargetBudget.coefficientDigits (k-1)))
    (dk : Digits (values (determinant k)) (TargetBudget.determinantDigits k))
    (constant : Digits (values constantThree) 1) : Profiles (lovaszAnnotations k) values := by
  have product := digits_mul dn dp
  have pivot := digits_mul pv pv
  have sum := digits_add product pivot
  have twice := digits_add sum sum
  have four := digits_add twice twice
  have square := digits_mul dk dk
  have triple := digits_mul square constant
  simp only [Nat.max_self] at twice four
  simp only [lovaszAnnotations,Profiles,Profile]
  refine ⟨⟨dn,dp⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,True.intro⟩
  all_goals simpa [executeCall,Call.target,Call.result,CellHeap64.assign,wide,nu,determinant,constantThree,sumWidth,Nat.add_assoc]
    using (by assumption : Digits _ _)

theorem native_lovasz_profiles {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n)
    (positive : 0 < k.val) (view : Controller64.NativeView (project values) nativeState)
    (boundary : TargetBounds.Boundary nativeState) (constant : Digits (values constantThree) 1) :
    Profiles (lovaszAnnotations k.val) values := by
  have d (i : Nat) (hi : i ≤ n) : Digits (values (determinant i)) (TargetBudget.determinantDigits i) := by
    have eq := view.determinant ⟨i,by omega⟩
    change values (determinant i)=D nativeState ⟨i,by omega⟩ at eq
    rw [eq];exact CellProfileNativeBounds64.determinant boundary ⟨i,by omega⟩
  have p : Digits (values (nu k.val (k.val-1))) (TargetBudget.coefficientDigits (k.val-1)) := by
    have below : k.val-1 < k.val := by omega
    have eq := view.coefficient k ⟨k.val-1,by omega⟩ below
    change values (nu k.val (k.val-1))=Nu nativeState k ⟨k.val-1,by omega⟩ at eq
    rw [eq];exact CellProfileNativeBounds64.coefficient boundary k ⟨k.val-1,by omega⟩ below
  exact lovasz_profiles values k.val (d (k.val-1) (by omega)) (d (k.val+1) (by omega)) p (d k.val (by omega)) constant

theorem lovasz_core (k : Nat) : coreCost (lovaszAnnotations k)=
    14*(TargetBudget.lovaszPairs k+2*TargetBudget.determinantDigits k) := by
  simp only [lovaszAnnotations,coreCost,core,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    TargetBudget.lovaszPairs]
  ring

theorem lovasz_widths (k : Nat) (small : k < 64) : WidthBound (lovaszAnnotations k) 300 := by
  have dp : TargetBudget.determinantDigits (k-1) ≤ 141 := by unfold TargetBudget.determinantDigits TargetBudget.digits;omega
  have dn : TargetBudget.determinantDigits (k+1) ≤ 141 := by unfold TargetBudget.determinantDigits TargetBudget.digits;omega
  have dk : TargetBudget.determinantDigits k ≤ 141 := by unfold TargetBudget.determinantDigits TargetBudget.digits;omega
  have pv : TargetBudget.coefficientDigits (k-1) ≤ 141 := by unfold TargetBudget.coefficientDigits TargetBudget.digits;omega
  intro call widths member
  simp only [lovaszAnnotations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with equal|equal|equal|equal|equal|equal|equal|equal
  all_goals cases equal
  all_goals try dsimp only
  all_goals try unfold sumWidth
  all_goals omega

end HermiteSVP.Lll.CellProfileCost64
