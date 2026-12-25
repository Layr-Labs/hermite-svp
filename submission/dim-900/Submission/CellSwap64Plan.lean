import Submission.CellStaging64
import Submission.Controller64Swap

set_option autoImplicit false
namespace HermiteSVP.Lll.CellSwap64
open CellLayout64 CellHeap64 CellPlan64 CellStaging64

def saved (i : Nat) : Cell := ⟨.saved,i⟩
def wide (i : Nat) : Cell := ⟨.wide,i⟩
def determinant (i : Nat) : Cell := ⟨.determinant,i⟩
def coordinate (kind : Kind) (i j : Nat) : Cell := ⟨kind,1024*i+j⟩

/-- The four old operands and new determinant are saved before any matrix writes. -/
def prepareCalls (k : Nat) : List Call :=
  [.copy (saved 0) (determinant (k-1)),.copy (saved 1) (determinant k),
   .copy (saved 2) (determinant (k+1)),.copy (saved 3) (nu k (k-1)),
   .mul (wide 0) (saved 2) (saved 0),.mul (wide 1) (saved 3) (saved 3),
   .add (wide 2) (wide 0) (wide 1),.floor (wide 0) (wide 2) (saved 1),.copy (saved 4) (wide 0)]
def prepare (heap : Heap) (k : Nat) : Heap := executeCalls (prepareCalls k) heap

/-- The generator uses the same three-copy coordinate swap for B and the ν prefix. -/
def coordinateStep (kind : Kind) (k j : Nat) : List Call :=
  [.copy (wide 0) (coordinate kind (k-1) j),
   .copy (coordinate kind (k-1) j) (coordinate kind k j),
   .copy (coordinate kind k j) (wide 0)]
def coordinateCalls (kind : Kind) (k count : Nat) : List Call :=
  (List.range count).flatMap (coordinateStep kind k)
def coordinates (heap : Heap) (kind : Kind) (k count : Nat) : Heap :=
  executeCalls (coordinateCalls kind k count) heap

/-- Both numerators read the old row; saved5 retains its new previous coefficient. -/
def tailStep (k i : Nat) : List Call :=
  [.mul (wide 0) (saved 0) (nu i k),.mul (wide 1) (saved 3) (nu i (k-1)),
   .add (wide 2) (wide 0) (wide 1),.floor (wide 0) (wide 2) (saved 1),.copy (saved 5) (wide 0),
   .mul (wide 0) (saved 2) (nu i (k-1)),.mul (wide 1) (saved 3) (nu i k),
   .sub (wide 2) (wide 0) (wide 1),.floor (wide 0) (wide 2) (saved 1),
   .copy (nu i k) (wide 0),.copy (nu i (k-1)) (saved 5)]
def tailCalls (n k : Nat) : List Call := (List.range' (k+1) (n-(k+1))).flatMap (tailStep k)
def tails (heap : Heap) (n k : Nat) : Heap := executeCalls (tailCalls n k) heap

/-- This is the call sequence at lll_swap through the final determinant copy. -/
def plan (n k : Nat) : List Call :=
  prepareCalls k++coordinateCalls .basis k n++coordinateCalls .nu k (k-1)++tailCalls n k++
    [.copy (determinant k) (saved 4)]
def state (heap : Heap) (n k : Nat) : Heap := executeCalls (plan n k) heap

theorem state_parts (heap : Heap) (n k : Nat) :
    state heap n k=executeCall
      (tails (coordinates (coordinates (prepare heap k) .basis k n) .nu k (k-1)) n k)
      (.copy (determinant k) (saved 4)) := by
  simp only [state,plan,executeCalls_append]
  rfl

theorem coordinates_succ (heap : Heap) (kind : Kind) (k count : Nat) :
    coordinates heap kind k (count+1)=executeCalls (coordinateStep kind k count) (coordinates heap kind k count) := by
  simp only [coordinates,coordinateCalls,List.range_succ,List.flatMap_append,List.flatMap_singleton,executeCalls_append]

end HermiteSVP.Lll.CellSwap64
