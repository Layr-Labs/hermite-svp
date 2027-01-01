import Submission.Initializer64Plan

namespace HermiteSVP.Lll.Initializer64
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

def gramSum (n i j : Nat) (heap : Heap) : Int :=
  (List.range n).foldl (fun sum k => sum+heap (.basis i k)*heap (.basis j k)) 0

theorem gramStep_accumulator (i j k : Nat) (heap : Heap) :
    executeCalls (gramStep i j k) heap (.wide 0)=heap (.wide 0)+heap (.basis i k)*heap (.basis j k) := by
  simp [gramStep,executeCalls,executeCall,Call.target,Call.result]
theorem gramStep_basis (i j k r c : Nat) (heap : Heap) : executeCalls (gramStep i j k) heap (.basis r c)=heap (.basis r c) := by
  simp [gramStep,executeCalls,executeCall,Call.target,Call.result]

theorem gramSteps_accumulator (ks : List Nat) (i j : Nat) (heap : Heap) :
    executeCalls (ks.flatMap (gramStep i j)) heap (.wide 0)=
      ks.foldl (fun sum k => sum+heap (.basis i k)*heap (.basis j k)) (heap (.wide 0)) := by
  induction ks generalizing heap with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,executeCalls_append,ih,List.foldl_cons,gramStep_accumulator]
    apply List.foldl_congr
    intro total index member
    rw [gramStep_basis,gramStep_basis]

theorem gramCell_value (n i j : Nat) (heap : Heap) : executeCalls (gramCell n i j) heap (.gram i j)=gramSum n i j heap := by
  have last (h : Heap) : executeCalls [.copy (.gram i j) (.wide 0)] h (.gram i j)=h (.wide 0) := by
    simp [executeCalls,executeCall,Call.target,Call.result]
  unfold gramCell
  rw [executeCalls_append,last,executeCalls_append,gramSteps_accumulator]
  simp [executeCalls,executeCall,Call.target,Call.result,gramSum]

theorem gramCell_frame (n i j : Nat) (heap : Heap) (cell : Cell)
    (kind : cell≠.gram i j ∧ cell≠.wide 0 ∧ cell≠.wide 1 ∧ cell≠.wide 2) :
    executeCalls (gramCell n i j) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [gramCell,gramStep,List.mem_append,List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  aesop (add simp [Call.target])

theorem gramCell_basis (n i j r c : Nat) (heap : Heap) : executeCalls (gramCell n i j) heap (.basis r c)=heap (.basis r c) :=
  gramCell_frame n i j heap _ (by simp)

theorem gramCell_sum (n i j r c : Nat) (heap : Heap) : gramSum n r c (executeCalls (gramCell n i j) heap)=gramSum n r c heap := by
  unfold gramSum
  apply List.foldl_congr
  intro total index member
  rw [gramCell_basis,gramCell_basis]

def gramEntries (n : Nat) : List (Nat×Nat) :=
  (List.range n).flatMap (fun i => (List.range n).map (fun j => (i,j)))
def gramCells (n : Nat) (entries : List (Nat×Nat)) : List Call := entries.flatMap (fun e => gramCell n e.1 e.2)

theorem gramPlan_entries (n : Nat) : gramPlan n=gramCells n (gramEntries n) := by
  simp [gramPlan,gramCells,gramEntries,List.flatMap_assoc,List.flatMap_map,Function.comp_def]

theorem gramCells_value (n : Nat) (entries : List (Nat×Nat)) (i j : Nat) (heap : Heap) :
    executeCalls (gramCells n entries) heap (.gram i j)=if (i,j)∈entries then gramSum n i j heap else heap (.gram i j) := by
  induction entries generalizing heap with
  | nil => rfl
  | cons entry entries ih =>
    rcases entry with ⟨r,c⟩
    change executeCalls (gramCell n r c++gramCells n entries) heap (.gram i j)=_
    rw [executeCalls_append,ih,gramCell_sum]
    by_cases tail : (i,j)∈entries
    · simp [tail]
    · by_cases same : (i,j)=(r,c)
      · have row := congrArg Prod.fst same
        have col := congrArg Prod.snd same
        simp only [Prod.fst,Prod.snd] at row col
        subst r;subst c
        simp only [tail,ite_false,List.mem_cons,eq_self_iff_true,true_or,ite_true]
        exact gramCell_value n i j heap
      · have frame := gramCell_frame n r c heap (.gram i j) (by simpa [Cell.gram.injEq] using same)
        simpa [tail,same] using frame

theorem gramPlan_value (n i j : Nat) (hi : i < n) (hj : j < n) (heap : Heap) :
    executeCalls (gramPlan n) heap (.gram i j)=gramSum n i j heap := by
  rw [gramPlan_entries,gramCells_value]
  have member : (i,j)∈gramEntries n := by simp [gramEntries,hi,hj]
  rw [if_pos member]

theorem gramPlan_preserves_basis (n i j : Nat) (heap : Heap) : executeCalls (gramPlan n) heap (.basis i j)=heap (.basis i j) := by
  apply executeCalls_frame
  intro call member
  simp only [gramPlan,gramCell,gramStep,List.mem_append,List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  aesop (add simp [Call.target])
end HermiteSVP.Lll.Initializer64
