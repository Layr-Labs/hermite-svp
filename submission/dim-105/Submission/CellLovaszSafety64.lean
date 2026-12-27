import Submission.CellPhaseSafetyComplete64
import Submission.CellLovasz64

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellLovaszSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellReduction64 CellStaging64
open CellReductionSafety64 CellOperationSafety64 CellLovasz64 LLLBounds
open CellSafety64 (Digits)

theorem plan_safe (values : Heap) (k : Nat) (positive : 0 < k) (small : k < 1024)
    (dprev : Digits (values (determinant (k-1))) 35137)
    (dcur : Digits (values (determinant k)) 35137)
    (dnext : Digits (values (determinant (k+1))) 35137)
    (pivot : Digits (values (nu k (k-1))) 35137)
    (constant : Digits (values constantThree) 1) (fifty : Digits (values constantFifty) 1) : AllSafe (plan k) values := by
  have dp := determinant_placed (k-1) (by omega)
  have dc := determinant_placed k (by omega)
  have dn := determinant_placed (k+1) (by omega)
  have np := nu_placed k (k-1) small (by omega)
  have cp : constantThree.placed := by change 3 < 4;decide
  have cp' : constantFifty.placed := by change 2 < 4;decide
  have w0 := wide_placed 0 (by decide)
  have w1 := wide_placed 1 (by decide)
  have w2 := wide_placed 2 (by decide)
  have w3 := wide_placed 3 (by decide)
  have p := digits_mul dnext dprev
  have q := digits_mul pivot pivot
  have sum := digits_add p q
  have two := digits_add sum sum
  have four := digits_mul two fifty
  have square := digits_mul dcur dcur
  have triple := digits_mul square constant
  simp only [plan,AllSafe]
  refine ⟨⟨w0,?_⟩,⟨w1,?_⟩,⟨w2,?_⟩,⟨w0,?_⟩,⟨w1,?_⟩,⟨w0,?_⟩,⟨w2,?_⟩,⟨w3,?_⟩,True.intro⟩
  all_goals simp only [CellSafety64.Fits,executeCall,Call.target,Call.result,CellHeap64.assign,
    wide,nu,determinant,constantThree,constantFifty,Cell.mk.injEq,reduceCtorEq,true_and,false_and,and_false,
    Nat.reduceEqDiff,ite_true,ite_false,Kind.capacity]
  · exact ⟨dn,dp,by simp,by simp,35137,35137,dnext,dprev,by decide⟩
  · exact ⟨np,np,by simp,by simp,35137,35137,pivot,pivot,by decide⟩
  · exact ⟨w0,w1,by decide,by decide,70274,70274,p,q,by decide⟩
  · exact ⟨w2,w2,by decide,by decide,70275,70275,sum,sum,by decide⟩
  · exact ⟨w0,cp',by decide,by simp,70276,1,two,fifty,by decide⟩
  · exact ⟨dc,dc,by simp,by simp,35137,35137,dcur,dcur,by decide⟩
  · exact ⟨w0,cp,by decide,by simp,70274,1,square,constant,by decide⟩
  · exact ⟨w1,w2,by decide,by decide,70277,70275,four,triple,by decide⟩

theorem native_safe {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n)
    (positive : 0 < k.val) (small : n ≤ 1024)
    (view : Controller64.NativeView (project values) nativeState) (boundary : TargetBounds.Boundary nativeState)
    (constant : Digits (values constantThree) 1) (fifty : Digits (values constantFifty) 1) : AllSafe (plan k.val) values := by
  have d (i : Nat) (hi : i ≤ n) : Digits (values (determinant i)) 35137 := by
    have eq := view.determinant ⟨i,by omega⟩
    change values (determinant i)=D nativeState ⟨i,by omega⟩ at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_determinant boundary small ⟨i,by omega⟩).mono (by decide)⟩
  have pivot : Digits (values (nu k.val (k.val-1))) 35137 := by
    have below : k.val-1 < k.val := by omega
    have eq := view.coefficient k ⟨k.val-1,by omega⟩ below
    change values (nu k.val (k.val-1))=Nu nativeState k ⟨k.val-1,by omega⟩ at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_coefficient boundary small k ⟨k.val-1,by omega⟩ below).mono (by decide)⟩
  exact plan_safe values k.val positive (by have := k.isLt;omega)
    (d (k.val-1) (by omega)) (d k.val (by omega)) (d (k.val+1) (by omega)) pivot constant fifty

end HermiteSVP.Lll.CellLovaszSafety64
