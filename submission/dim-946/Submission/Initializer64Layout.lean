import Submission.Initializer64Plan
import Submission.CellLayout64

namespace HermiteSVP.Lll.Initializer64
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

def Cell.allocated : Cell → Prop
  | .basis i j | .gram i j | .nu i j => i<1024 ∧ j<1024
  | .determinant j => j<1025 | .wide j => j<4

def Cell.toLayout : Cell → CellLayout64.Cell
  | .basis i j => ⟨.basis,1024*i+j⟩ | .gram i j => ⟨.gram,1024*i+j⟩ | .nu i j => ⟨.nu,1024*i+j⟩
  | .determinant j => ⟨.determinant,j⟩ | .wide j => ⟨.wide,j⟩

theorem Cell.toLayout_placed (cell : Cell) (allocated : cell.allocated) : cell.toLayout.placed := by
  cases cell <;> simp_all [Cell.allocated,Cell.toLayout,CellLayout64.Cell.placed,CellLayout64.Kind.count] <;> omega

theorem Cell.toLayout_injective (left right : Cell) (leftAllocated : left.allocated) (rightAllocated : right.allocated)
    (same : left.toLayout=right.toLayout) : left=right := by
  cases left <;> cases right <;> simp_all [Cell.toLayout,Cell.allocated,CellLayout64.Cell.mk.injEq] <;> omega

theorem Cell.layout_apart (left right : Cell) (leftAllocated : left.allocated) (rightAllocated : right.allocated)
    (different : left≠right) : left.toLayout.finish≤right.toLayout.offset ∨ right.toLayout.finish≤left.toLayout.offset :=
  left.toLayout.apart right.toLayout (left.toLayout_placed leftAllocated) (right.toLayout_placed rightAllocated)
    (fun same => different (Cell.toLayout_injective left right leftAllocated rightAllocated same))

def Call.allocated (call : Call) : Prop := call.target.allocated ∧ ∀cell∈call.sources,cell.allocated

theorem gramStep_allocated (i j k : Nat) (hi : i < 1024) (hj : j < 1024) (hk : k < 1024)
    (call : Call) (member : call∈gramStep i j k) : call.allocated := by
  simp only [gramStep,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl <;> simp [Call.allocated,Call.target,Call.sources,Cell.allocated,hi,hj,hk]

theorem gramCell_allocated (n i j : Nat) (small : n ≤ 1024) (hi : i < 1024) (hj : j < 1024)
    (call : Call) (member : call∈gramCell n i j) : call.allocated := by
  simp only [gramCell,List.mem_append,List.mem_flatMap,List.mem_singleton] at member
  rcases member with (rfl|⟨k,hk,member⟩)|rfl
  · simp [Call.allocated,Call.target,Call.sources,Cell.allocated]
  · exact gramStep_allocated i j k hi hj (lt_of_lt_of_le (List.mem_range.mp hk) small) call member
  · simp [Call.allocated,Call.target,Call.sources,Cell.allocated,hi,hj]

theorem sigmaStep_allocated (i j p : Nat) (hi : i < 1024) (hj : j < 1024) (hp : p < 1024)
    (call : Call) (member : call∈sigmaStep i j p) : call.allocated := by
  simp only [sigmaStep,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> simp [Call.allocated,Call.target,Call.sources,Cell.allocated] <;> omega

theorem schurCell_allocated (i j : Nat) (hi : i < 1024) (hj : j ≤ i)
    (call : Call) (member : call∈schurCell i j) : call.allocated := by
  by_cases first : j=0
  · subst j
    simp only [schurCell,ite_true,List.mem_singleton] at member
    subst call
    simp [Call.allocated,Call.target,Call.sources,Cell.allocated,hi]
  · simp only [schurCell,first,ite_false,List.mem_append,List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
    rcases member with (rfl|⟨p,hp,member⟩)|(rfl|rfl|rfl)
    · simp [Call.allocated,Call.target,Call.sources,Cell.allocated] <;> omega
    · have range := List.mem_range'.mp hp
      exact sigmaStep_allocated i j p hi (by omega) (by omega) call member
    · simp [Call.allocated,Call.target,Call.sources,Cell.allocated] <;> omega
    · simp [Call.allocated,Call.target,Call.sources,Cell.allocated]
    · simp [Call.allocated,Call.target,Call.sources,Cell.allocated] <;> omega

theorem plan_allocated (n : Nat) (small : n ≤ 1024) (call : Call) (member : call∈plan n) : call.allocated := by
  simp only [plan,List.mem_append] at member
  rcases member with (gram|schur)|det
  · obtain ⟨i,hi,j,hj,member⟩ : ∃i∈List.range n,∃j∈List.range n,call∈gramCell n i j := by
      simpa only [gramPlan,List.mem_flatMap] using gram
    exact gramCell_allocated n i j small (lt_of_lt_of_le (List.mem_range.mp hi) small)
      (lt_of_lt_of_le (List.mem_range.mp hj) small) call member
  · simp only [schurPlan,List.mem_append] at schur
    rcases schur with zeros|cells
    · obtain ⟨i,hi,j,hj,rfl⟩ : ∃i∈List.range n,∃j∈List.range n,Call.zero (.nu i j)=call := by
        simpa only [zeroNu,List.mem_flatMap,List.mem_map] using zeros
      have a := List.mem_range.mp hi
      have b := List.mem_range.mp hj
      simp [Call.allocated,Call.target,Call.sources,Cell.allocated] <;> omega
    · obtain ⟨i,hi,j,hj,member⟩ : ∃i∈List.range n,∃j∈List.range (i+1),call∈schurCell i j := by
        simpa only [List.mem_flatMap] using cells
      exact schurCell_allocated i j (lt_of_lt_of_le (List.mem_range.mp hi) small) (by have h:=List.mem_range.mp hj;omega) call member
  · simp only [determinantPlan,List.mem_append,List.mem_singleton,List.mem_map] at det
    rcases det with rfl|⟨i,hi,rfl⟩
    · simp [Call.allocated,Call.target,Call.sources,Cell.allocated]
    · have h := List.mem_range.mp hi
      simp [Call.allocated,Call.target,Call.sources,Cell.allocated] <;> omega

theorem plan_layout_separation (n : Nat) (small : n≤1024) (call : Call) (member : call∈plan n)
    (source : Cell) (read : source∈call.sources) :
    call.target.toLayout.finish≤source.toLayout.offset ∨ source.toLayout.finish≤call.target.toLayout.offset := by
  have all := plan_allocated n small call member
  apply Cell.layout_apart call.target source all.1 (all.2 source read)
  intro same
  apply plan_output_separation n call member
  rw [same];exact read

end HermiteSVP.Lll.Initializer64
