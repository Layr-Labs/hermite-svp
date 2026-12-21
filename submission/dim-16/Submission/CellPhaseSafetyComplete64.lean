import Submission.CellPhaseSafety64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellPhaseSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellReduction64 CellStaging64
open CellReductionSafety64 CellOperationSafety64 CellReductionRow64 LLLBounds
open CellSafety64 (Digits)

def PhaseSafe (values : Heap) (n k : Nat) : Prop :=
  AllSafe (stageCalls k n) values ∧
  AllSafeEff (columnsCalls (stage values k n) n k) (stage values k n) ∧
  AllSafe (commitCalls k n) (columns (stage values k n) n k)

theorem phase_safe {n : Nat} (values : Heap) (state : Core.State n n) (k : Fin n) (small : n ≤ 16)
    (view : Controller64.NativeView (project values) state) (boundary : TargetBounds.Boundary state)
    (reduced : Hex.prefixLLLReduced state.b k.val (99/100))
    (storedNu : ∀l,l < n → Digits (values (nu k.val l)) 1345) : PhaseSafe values n k.val := by
  have row : k.val < 256 := by have := k.isLt;omega
  have basisDigits (l : Nat) (hl : l < n) : Digits (values (basis k.val l)) 4 := by
    have eq := view.basis k ⟨l,hl⟩
    change values (basis k.val l)=B state k ⟨l,hl⟩ at eq
    rw [eq]
    exact ⟨by decide,(TargetOperandBounds.permanent_coordinate boundary k ⟨l,hl⟩).mono (by decide)⟩
  have stagedView := stage_native values k.val state view
  have phaseStart : TargetBounds.SizeBounds k (TargetOperandBounds.stageLimit16 0) state := by
    simpa only [TargetOperandBounds.stageLimit16,pow_zero,one_mul] using TargetOperandBounds.phase_start_16 boundary small k (99/100) reduced
  have steps : k.val ≤ 15 := by have := k.isLt;omega
  have stagedSafe := CellStageSafety64.stage_safe values k.val n row (by omega) basisDigits storedNu
  have columnsSafe := columns_safe (stage values k.val n) state k k.val 0 small (Nat.le_refl _) (by omega)
    stagedView phaseStart boundary.gram
  let result := columns (stage values k.val n) n k.val
  have outputView : Controller64.NativeView (activeProject result k.val) (state.sizeReduce k.val) := by
    have out := columns_native (stage values k.val n) state k k.val stagedView (Nat.le_refl _)
    simpa only [Hex.Internal.LLLState.sizeReduce,dite_eq_left k.isLt] using out
  have after := boundary.phase (by omega) k
  have commitBasis (l : Nat) (hl : l < n) : Digits (result (activeBasis l)) 4 := by
    rw [CellReductionSafetyNative64.active_basis_eq outputView ⟨l,hl⟩]
    exact ⟨by decide,(TargetOperandBounds.permanent_coordinate after k ⟨l,hl⟩).mono (by decide)⟩
  have commitNu (l : Nat) (hl : l < n) : Digits (result (activeNu l)) 1345 := by
    by_cases below : l < k.val
    · rw [CellReductionSafetyNative64.active_nu_eq outputView ⟨l,hl⟩ below]
      exact ⟨by decide,(TargetOperandBounds.permanent_coefficient after (by omega) k ⟨l,hl⟩ below).mono (by decide)⟩
    · change Digits (columns (stage values k.val n) n k.val (activeNu l)) 1345
      rw [columns_upper _ n k.val l (by omega),stage_nu values k.val n l hl]
      exact storedNu l hl
  have commitSafe := CellStageSafety64.commit_safe result k.val n row (by omega) commitBasis commitNu
  exact ⟨stagedSafe,columnsSafe,commitSafe⟩

theorem phase_safe_realized {n : Nat} (values : Heap) (state : Core.State n n) (k : Fin n) (small : n ≤ 16)
    (view : Controller64.NativeView (project values) state) (boundary : TargetBounds.Boundary state)
    (reduced : Hex.prefixLLLReduced state.b k.val (99/100))
    (s : Riscv.State) (heap : Nat) (realizes : Realizes s heap values) :
    PhaseSafe values n k.val := by
  apply phase_safe values state k small view boundary reduced
  intro l hl
  exact CellRealizedDigits64.realized_digits s heap values realizes (nu k.val l)
    (nu_placed k.val l (by have := k.isLt;omega) (by omega))

end HermiteSVP.Lll.CellPhaseSafety64
