import Submission.Initializer64Native

set_option autoImplicit false
namespace HermiteSVP.Lll.Controller64
open Initializer64

def Relevant (n : Nat) : Cell → Prop
  | .basis i j => i < n ∧ j < n
  | .nu i j => i < n ∧ j < i
  | .determinant i => i ≤ n
  | _ => False

def reduceGuard (heap : Heap) (k j : Nat) : Bool :=
  decide (|heap (.determinant (j+1))| < |heap (.nu k j)+heap (.nu k j)|)

def quotient (heap : Heap) (k j : Nat) : Int :=
  Int.fdiv (heap (.nu k j)+heap (.nu k j)+heap (.determinant (j+1)))
    (heap (.determinant (j+1))+heap (.determinant (j+1)))

def reducedHeap (heap : Heap) (n k j : Nat) : Heap := fun cell =>
  let r := quotient heap k j
  match cell with
  | .basis i l => if i=k ∧ l < n then heap cell-r*heap (.basis j l) else heap cell
  | .nu i l => if i=k then
      if l < j then heap cell-r*heap (.nu j l)
      else if l=j then heap cell-r*heap (.determinant (j+1)) else heap cell
    else heap cell
  | _ => heap cell

def reducedColumn (heap : Heap) (n k j : Nat) : Heap :=
  if reduceGuard heap k j then reducedHeap heap n k j else heap

def newDet (heap : Heap) (k : Nat) : Int :=
  Int.fdiv (heap (.determinant (k-1))*heap (.determinant (k+1))+heap (.nu k (k-1))^2)
    (heap (.determinant k))

def swappedHeap (heap : Heap) (k : Nat) : Heap := fun cell =>
  let pivot := heap (.nu k (k-1))
  match cell with
  | .basis i l => if i=k-1 then heap (.basis k l)
      else if i=k then heap (.basis (k-1) l) else heap cell
  | .nu i l => if i=k-1 ∧ l < k-1 then heap (.nu k l)
      else if i=k ∧ l < k-1 then heap (.nu (k-1) l)
      else if k < i ∧ l=k-1 then
        Int.fdiv (heap (.determinant (k-1))*heap (.nu i k)+pivot*heap (.nu i (k-1)))
          (heap (.determinant k))
      else if k < i ∧ l=k then
        Int.fdiv (heap (.determinant (k+1))*heap (.nu i (k-1))-pivot*heap (.nu i k))
          (heap (.determinant k))
      else heap cell
  | .determinant i => if i=k then newDet heap k else heap cell
  | _ => heap cell

def lovaszLeft (heap : Heap) (k : Nat) : Int :=
  1000*(heap (.determinant (k-1))*heap (.determinant (k+1))+heap (.nu k (k-1))^2)
def lovaszRight (heap : Heap) (k : Nat) : Int := 999*heap (.determinant k)^2


/-- Execute columns count-1 down through zero, at the supplied active row. -/
def reducedColumns (heap : Heap) (n k count : Nat) : Heap :=
  Fin.foldr count (fun j current => reducedColumn current n k j.val) heap

def reducedRow (heap : Heap) (n k : Nat) : Heap :=
  if k<n then reducedColumns heap n k k else heap

theorem reducedColumns_zero (heap : Heap) (n k : Nat) : reducedColumns heap n k 0=heap := rfl

theorem reducedColumns_succ (heap : Heap) (n k count : Nat) :
    reducedColumns heap n k (count+1)=reducedColumns (reducedColumn heap n k count) n k count := by
  unfold reducedColumns
  rw [Fin.foldr_succ_last]
  rfl

def lovaszGuard (heap : Heap) (k : Nat) (delta : Rat) : Bool :=
  decide ((delta.den : Int)*(heap (.determinant (k+1))*heap (.determinant (k-1))+heap (.nu k (k-1))^2) ≥
    delta.num*heap (.determinant k)^2)

theorem lovaszGuard_three_quarters (heap : Heap) (k : Nat) :
    lovaszGuard heap k (999/1000)=decide (lovaszLeft heap k≥lovaszRight heap k) := by
  simp only [lovaszGuard,lovaszLeft,lovaszRight]
  congr 1
  norm_num
  ring_nf

end HermiteSVP.Lll.Controller64
