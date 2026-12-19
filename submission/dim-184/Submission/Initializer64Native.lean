import Submission.Initializer64Source
import Submission.LLLCore

namespace HermiteSVP.Lll.Initializer64
open Hex.GramSchmidt.Int
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

theorem initial_diagonal {n : Nat} (basis : Hex.Matrix Int n n) (i : Nat) (hi : i<n) :
    getArrayEntry (scaledCoeffRowsSchur basis) i i=((Core.initial basis).d.get ⟨i+1,by omega⟩ : Int) := by
  rw [← scaledCoeffs_entry_eq_getArrayEntry basis ⟨i,hi⟩ ⟨i,hi⟩,scaledCoeffs_diag]
  have hd := (Core.initial_valid basis).d_eq (i+1) (by omega)
  exact congrArg Int.ofNat hd.symm

theorem plan_nu_initial {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) (i j : Fin n) :
    executeCalls (plan n) heap (.nu i.val j.val)=((Core.initial basis).ν.row i)[j] := by
  have source : executeCalls (plan n) heap (.nu i.val j.val)=getArrayEntry (scaledCoeffRowsSchur basis) i.val j.val := by
    rw [← plan_source heap basis stored,grid_entry _ n i.val j.val _ i.isLt j.isLt]
  exact source.trans (scaledCoeffs_entry_eq_getArrayEntry basis i j).symm

theorem plan_d_initial {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) (j : Fin (n+1)) :
    executeCalls (plan n) heap (.determinant j.val)=((Core.initial basis).d.get j : Int) := by
  rw [plan_determinant_source heap basis stored j.val (by omega)]
  by_cases zero : j.val=0
  · simp only [zero,ite_true]
    have d := (Core.initial_valid basis).d_eq 0 (by omega)
    have index : j=⟨0,by omega⟩ := Fin.ext zero
    rw [index,d,gramDet_zero]
    rfl
  · simp only [zero,ite_false]
    have diagonal := initial_diagonal basis (j.val-1) (by omega)
    have index : (⟨j.val-1+1,by omega⟩ : Fin (n+1))=j := by apply Fin.ext;change j.val-1+1=j.val;omega
    rw [index] at diagonal
    exact diagonal

structure RepresentsInitial {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) : Prop where
  basisStored : StoresBasis heap basis
  coefficients : ∀i j : Fin n,heap (.nu i.val j.val)=((Core.initial basis).ν.row i)[j]
  determinants : ∀j : Fin (n+1),heap (.determinant j.val)=((Core.initial basis).d.get j : Int)

/-- The complete generic call schedule agrees with every field of the pinned native initializer. -/
theorem plan_initial {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) :
    RepresentsInitial (executeCalls (plan n) heap) basis := by
  refine ⟨?_,plan_nu_initial heap basis stored,plan_d_initial heap basis stored⟩
  intro i j
  rw [plan_preserves_basis,stored i j]

def nativeState (n : Nat) (heap : Heap) : Core.State n n :=
  { b := Hex.Matrix.ofFn (fun (i j : Fin n) => heap (.basis i.val j.val))
    ν := Hex.Matrix.ofFn (fun (i j : Fin n) => heap (.nu i.val j.val))
    d := Vector.ofFn (fun j => (heap (.determinant j.val)).toNat) }

theorem RepresentsInitial.state_eq {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n)
    (represented : RepresentsInitial heap basis) : nativeState n heap=Core.initial basis := by
  have hb : (nativeState n heap).b=(Core.initial basis).b := by
    apply Hex.Matrix.ext_getElem
    intro i j
    change (Hex.Matrix.ofFn (fun (i j : Fin n) => heap (.basis i.val j.val)))[i][j]=basis[i][j]
    rw [Hex.Matrix.getElem_ofFn]
    exact represented.basisStored i j
  have hn : (nativeState n heap).ν=(Core.initial basis).ν := by
    apply Hex.Matrix.ext_getElem
    intro i j
    change (Hex.Matrix.ofFn (fun (i j : Fin n) => heap (.nu i.val j.val)))[i][j]=(Core.initial basis).ν[i][j]
    rw [Hex.Matrix.getElem_ofFn]
    exact represented.coefficients i j
  have hd : (nativeState n heap).d=(Core.initial basis).d := by
    apply Vector.ext
    intro i hi
    change (Vector.ofFn (fun j : Fin (n+1) => (heap (.determinant j.val)).toNat))[i]=_
    simp only [Vector.getElem_ofFn]
    have result := congrArg Int.toNat (represented.determinants ⟨i,hi⟩)
    exact result
  have ext (left right : Core.State n n) (b : left.b=right.b) (nu : left.ν=right.ν) (d : left.d=right.d) : left=right := by
    cases left;cases right;simp_all
  exact ext _ _ hb hn hd

/-- Exact state equality, with no fixed-dimension enumeration and no machine-execution claim. -/
theorem plan_nativeState {n : Nat} (heap : Heap) (basis : Hex.Matrix Int n n) (stored : StoresBasis heap basis) :
    nativeState n (executeCalls (plan n) heap)=Core.initial basis := (plan_initial heap basis stored).state_eq _ _
end HermiteSVP.Lll.Initializer64
