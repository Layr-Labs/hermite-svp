import Submission.BKZRectLovasz
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
open scoped BigOperators
set_option maxHeartbeats 0

/-- Row-lattice preservation also preserves the deliberately zero last
coordinate. This identifies the mathematical padded matrix with the
physical rectangular layout throughout size reduction and swaps. -/
theorem padRows_of_sameRowLat {k : Nat}
    (B C : Fin (k+1) → Fin (k+1) → Int)
    (hz : ∀ r, B r (Fin.last k) = 0)
    (h : SameRowLat C B) :
    padRows (fun (r : Fin (k+1)) (c : Fin k) => C r c.castSucc) = C := by
  have hc : ∀ r, C r (Fin.last k) = 0 := by
    intro r
    obtain ⟨coeff,he⟩ := h.2 r
    rw [he]
    simp [hz]
  funext r c
  refine Fin.lastCases ?_ (fun j => ?_) c
  · simp [padRows,hc]
  · simp only [padRows, Fin.val_castSucc, j.isLt, dite_true]

/-- The expanded row layout matches the exact pointer adjustments made by
the machine (the constants depend on the actual fixed-point widths). -/
theorem rect_layout_offsets {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (rect : RectLayout regions k inL outL)
    (hs : rect.sb = lay.sb) :
    rect.bBase = lay.bBase ∧ rect.bStride = lay.bStride ∧
    rect.btmpBase = lay.btmpBase + lay.bStride ∧
    rect.dBase = lay.dBase + lay.bStride + 16 ∧
    rect.rBase = lay.rBase + lay.bStride + 72 ∧
    rect.muRowBase = lay.muRowBase + lay.bStride + 128 ∧
    rect.muBase = lay.muBase + lay.bStride + 184 := by
  simp only [RectLayout.bBase, RectLayout.bStride, RectLayout.btmpBase,
    RectLayout.dBase, RectLayout.rBase, RectLayout.muRowBase, RectLayout.muBase,
    RectLayout.tb, FPLayout.bBase, FPLayout.bStride, FPLayout.btmpBase,
    FPLayout.dBase, FPLayout.rBase, FPLayout.muRowBase, FPLayout.muBase,
    FPLayout.tb, hs]
  norm_num [FP_L_B,FP_L_BTMP,FP_L_W]
  repeat' constructor
  all_goals ring

/-- The nonzero witness returned by the machine zero scan gives the
integer row-square lower bound needed by the first-index swap. -/
theorem rowSqQ_one_le_of_nonzero_coordinate {k : Nat}
    (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k)
    (c : Fin k) (hc : B ⟨i,hi⟩ c ≠ 0) : 1 ≤ rowSqQ B i hi := by
  rw [rowSqQ_eq_sum]
  have hI : (1 : Int) ≤ B ⟨i,hi⟩ c ^ 2 := by
    rcases lt_or_gt_of_ne hc with h|h <;> nlinarith
  have hQ : (1 : ℚ) ≤ (B ⟨i,hi⟩ c : ℚ)^2 := by exact_mod_cast hI
  exact hQ.trans (Finset.single_le_sum (fun j _ => sq_nonneg (B ⟨i,hi⟩ j : ℚ)) (Finset.mem_univ c))

#print axioms rowSqQ_one_le_of_nonzero_coordinate
#print axioms padRows_of_sameRowLat
#print axioms rect_layout_offsets
end HermiteSVP.Gen
