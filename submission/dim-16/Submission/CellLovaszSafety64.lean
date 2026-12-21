import Submission.CellPhaseSafetyComplete64
import Submission.CellLovasz64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellLovaszSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellReduction64 CellStaging64
open CellReductionSafety64 CellOperationSafety64 CellLovasz64 LLLBounds
open CellSafety64 (Digits)

theorem plan_safe (values : Heap) (k : Nat) (positive : 0 < k) (small : k < 256)
    (dprev : Digits (values (determinant (k-1))) 85)
    (dcur : Digits (values (determinant k)) 85)
    (dnext : Digits (values (determinant (k+1))) 85)
    (pivot : Digits (values (nu k (k-1))) 85)
    (constant : Digits (values constantThree) 1) (fifty : Digits (values constantFifty) 1) : AllSafeEff (plan k) values := by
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
  simp only [plan,AllSafeEff]
  refine ⟨⟨w0,?_⟩,⟨w1,?_⟩,⟨w2,?_⟩,⟨w0,?_⟩,⟨w1,?_⟩,⟨w0,?_⟩,⟨w2,?_⟩,⟨w3,?_⟩,True.intro⟩
  all_goals simp only [CellSafety64.FitsEff,CellSafety64.effCap,executeCall,Call.target,Call.result,CellHeap64.assign,
    wide,nu,determinant,constantThree,constantFifty,Cell.mk.injEq,reduceCtorEq,false_and,and_false,
    Nat.reduceEqDiff,ite_true,ite_false,Kind.capacity]
  · exact ⟨dn,dp,by simp,by simp,85,85,dnext,dprev,by decide,by decide,by decide⟩
  · exact ⟨np,np,by simp,by simp,85,85,pivot,pivot,by decide,by decide,by decide⟩
  · exact ⟨w0,w1,by decide,by decide,170,170,p,q,by decide,by decide,by decide⟩
  · exact ⟨w2,w2,by decide,by decide,171,171,sum,sum,by decide,by decide,by decide⟩
  · exact ⟨w0,cp',by decide,by simp,172,1,two,fifty,by decide,by decide,by decide⟩
  · exact ⟨dc,dc,by simp,by simp,85,85,dcur,dcur,by decide,by decide,by decide⟩
  · exact ⟨w0,cp,by decide,by simp,170,1,square,constant,by decide,by decide,by decide⟩
  · exact ⟨w1,w2,by decide,by decide,173,171,four,triple,by decide,by decide,by decide⟩

theorem native_safe {n : Nat} (values : Heap) (nativeState : Core.State n n) (k : Fin n)
    (positive : 0 < k.val) (small : n ≤ 16)
    (view : Controller64.NativeView (project values) nativeState) (boundary : TargetBounds.Boundary nativeState)
    (constant : Digits (values constantThree) 1) (fifty : Digits (values constantFifty) 1) : AllSafeEff (plan k.val) values := by
  have d (i : Nat) (hi : i ≤ n) : Digits (values (determinant i)) 85 := by
    have eq := view.determinant ⟨i,by omega⟩
    change values (determinant i)=D nativeState ⟨i,by omega⟩ at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_determinant_16 boundary small ⟨i,by omega⟩).mono (by decide)⟩
  have pivot : Digits (values (nu k.val (k.val-1))) 85 := by
    have below : k.val-1 < k.val := by omega
    have eq := view.coefficient k ⟨k.val-1,by omega⟩ below
    change values (nu k.val (k.val-1))=Nu nativeState k ⟨k.val-1,by omega⟩ at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_coefficient_16 boundary small k ⟨k.val-1,by omega⟩ below).mono (by decide)⟩
  exact plan_safe values k.val positive (by have := k.isLt;omega)
    (d (k.val-1) (by omega)) (d k.val (by omega)) (d (k.val+1) (by omega)) pivot constant fifty

end HermiteSVP.Lll.CellLovaszSafety64
