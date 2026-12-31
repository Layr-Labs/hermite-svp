import Submission.InitializerPlan

namespace HermiteSVP.Lll.InitializerPlan

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gramSum (n i j : Nat) (heap : Heap) : Int :=
  (List.range n).foldl (fun sum k => sum+heap (.basis i k)*heap (.basis j k)) 0

private theorem gramCell_target_mem {n a b : Nat} {call : Call} (h : call ∈ gramCell n a b) :
    call.target = .wide 0 ∨ call.target = .wide 1 ∨ call.target = .wide 2 ∨
      call.target = .gram a b := by
  simp only [gramCell, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with (rfl | ⟨_, _, rfl | rfl | rfl⟩) | rfl <;> simp [Call.target]

private theorem gramCell_preserves_basis (n a b r c : Nat) (heap : Heap) :
    executeCalls (gramCell n a b) heap (.basis r c) = heap (.basis r c) := by
  apply executeCalls_frame
  intro call hmem
  rcases gramCell_target_mem hmem with h | h | h | h <;> (rw [h]; intro heq; cases heq)

private theorem gramCell_frame_gram {n a b i j : Nat} (hne : (i, j) ≠ (a, b)) (heap : Heap) :
    executeCalls (gramCell n a b) heap (.gram i j) = heap (.gram i j) := by
  apply executeCalls_frame
  intro call hmem
  rcases gramCell_target_mem hmem with h | h | h | h
  · rw [h]; intro heq; cases heq
  · rw [h]; intro heq; cases heq
  · rw [h]; intro heq; cases heq
  · rw [h]; intro heq; cases heq; exact hne rfl

private theorem gramCell_loop_value (i j : Nat) (ks : List Nat) (heap : Heap) :
    executeCalls (ks.flatMap (fun k =>
      [.mul4 (.wide 1) (.basis i k) (.basis j k),
       .add8 (.wide 2) (.wide 0) (.wide 1),
       .copy8 (.wide 0) (.wide 2)])) heap (.wide 0) =
    ks.foldl (fun sum k => sum + heap (.basis i k) * heap (.basis j k)) (heap (.wide 0)) := by
  induction ks generalizing heap with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.flatMap_cons, List.foldl_cons, executeCalls_append]
    let step : List Call :=
      [.mul4 (.wide 1) (.basis i k) (.basis j k),
       .add8 (.wide 2) (.wide 0) (.wide 1),
       .copy8 (.wide 0) (.wide 2)]
    have hstep_w0 : executeCalls step heap (.wide 0) =
        heap (.wide 0) + heap (.basis i k) * heap (.basis j k) := by
      simp [step, executeCalls, executeCall, Call.target, Call.result]
    have hstep_basis : ∀ r c, executeCalls step heap (.basis r c) = heap (.basis r c) := by
      intro r c; apply executeCalls_frame
      intro call hmem
      simp only [step, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> simp [Call.target]
    rw [ih (executeCalls step heap), hstep_w0]
    simp only [hstep_basis]

private theorem gramCell_value (n i j : Nat) (heap : Heap) :
    executeCalls (gramCell n i j) heap (.gram i j) = gramSum n i j heap := by
  unfold gramCell gramSum
  rw [executeCalls_append, executeCalls_append]
  have hnarrow : ∀ h : Heap, executeCalls [.narrow4 (.gram i j) (.wide 0)] h (.gram i j) = h (.wide 0) := by
    intro h; simp [executeCalls, executeCall, Call.target, Call.result]
  rw [hnarrow, gramCell_loop_value]
  have hzero_w0 : executeCalls [.zero (.wide 0)] heap (.wide 0) = 0 := by
    simp [executeCalls, executeCall, Call.target, Call.result]
  have hzero_basis : ∀ r c, executeCalls [.zero (.wide 0)] heap (.basis r c) = heap (.basis r c) := by
    intro r c; simp [executeCalls, executeCall, Call.target]
  rw [hzero_w0]
  simp only [hzero_basis]

private theorem gramRow_preserves_basis (n a r c : Nat) (js : List Nat) (heap : Heap) :
    executeCalls (js.flatMap (gramCell n a)) heap (.basis r c) = heap (.basis r c) := by
  induction js generalizing heap with
  | nil => rfl
  | cons b rest ih =>
    rw [List.flatMap_cons, executeCalls_append, ih, gramCell_preserves_basis]

private theorem gramRow_frame_gram {n a i j : Nat} (js : List Nat)
    (hnot : ∀ b ∈ js, (i, j) ≠ (a, b)) (heap : Heap) :
    executeCalls (js.flatMap (gramCell n a)) heap (.gram i j) = heap (.gram i j) := by
  induction js generalizing heap with
  | nil => rfl
  | cons b rest ih =>
    rw [List.flatMap_cons, executeCalls_append,
      ih (fun b' hb' => hnot b' (List.mem_cons_of_mem b hb')),
      gramCell_frame_gram (hnot b List.mem_cons_self)]

private theorem gramRow_value {n i j : Nat} (js : List Nat) (hnd : js.Nodup) (hj : j ∈ js) (heap : Heap) :
    executeCalls (js.flatMap (gramCell n i)) heap (.gram i j) = gramSum n i j heap := by
  induction js generalizing heap with
  | nil => cases hj
  | cons b rest ih =>
    rw [List.flatMap_cons, executeCalls_append]
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hj with rfl | hmem
    · rw [gramRow_frame_gram rest (fun b' hb' heq => hnd.1 (by cases heq; exact hb'))]
      exact gramCell_value n i j heap
    · rw [ih hnd.2 hmem]
      unfold gramSum
      simp only [gramCell_preserves_basis]

private theorem gramRows_frame_gram {n i j : Nat} (is js : List Nat)
    (hnot : ∀ a ∈ is, a ≠ i) (heap : Heap) :
    executeCalls (is.flatMap (fun a => js.flatMap (gramCell n a))) heap (.gram i j) = heap (.gram i j) := by
  induction is generalizing heap with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, executeCalls_append,
      ih (fun a' ha' => hnot a' (List.mem_cons_of_mem a ha')),
      gramRow_frame_gram js (fun _ _ heq => hnot a List.mem_cons_self (by cases heq; rfl))]

private theorem gramRows_value {n i j : Nat} (is js : List Nat)
    (hndi : is.Nodup) (hi : i ∈ is) (hndj : js.Nodup) (hj : j ∈ js) (heap : Heap) :
    executeCalls (is.flatMap (fun a => js.flatMap (gramCell n a))) heap (.gram i j) = gramSum n i j heap := by
  induction is generalizing heap with
  | nil => cases hi
  | cons a rest ih =>
    rw [List.flatMap_cons, executeCalls_append]
    rw [List.nodup_cons] at hndi
    rcases List.mem_cons.mp hi with rfl | hmem
    · rw [gramRows_frame_gram rest js (fun a' ha' heq => hndi.1 (by subst heq; exact ha'))]
      exact gramRow_value js hndj hj heap
    · rw [ih hndi.2 hmem]
      unfold gramSum
      simp only [gramRow_preserves_basis]

theorem gramPlan_preserves_basis (n i j : Nat) (heap : Heap) :
    executeCalls (gramPlan n) heap (.basis i j)=heap (.basis i j) := by
  apply executeCalls_frame
  intro call member
  simp only [gramPlan, List.mem_flatMap] at member
  rcases member with ⟨_, _, _, _, hcell⟩
  rcases gramCell_target_mem hcell with h | h | h | h <;> (rw [h]; intro heq; cases heq)

/-- The active finite schedule computes precisely the source's integer dot-product fold. -/
theorem gramPlan_value (n i j : Nat) (small : n≤4) (hi : i<n) (hj : j<n) (heap : Heap) :
    executeCalls (gramPlan n) heap (.gram i j)=gramSum n i j heap := by
  have _ := small
  exact gramRows_value (List.range n) (List.range n)
    List.nodup_range (List.mem_range.mpr hi)
    List.nodup_range (List.mem_range.mpr hj) heap

theorem gramPlan_frame (n : Nat) (heap : Heap) (cell : Cell)
    (kind : (∀ i j, cell≠.gram i j) ∧ cell≠.wide 0 ∧ cell≠.wide 1 ∧ cell≠.wide 2) :
    executeCalls (gramPlan n) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [gramPlan, List.mem_flatMap] at member
  rcases member with ⟨a, _, b, _, hcell⟩
  rcases gramCell_target_mem hcell with h | h | h | h
  · rw [h]; exact kind.2.1
  · rw [h]; exact kind.2.2.1
  · rw [h]; exact kind.2.2.2
  · rw [h]; exact kind.1 a b

end HermiteSVP.Lll.InitializerPlan
