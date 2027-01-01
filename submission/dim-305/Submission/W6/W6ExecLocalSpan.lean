import Submission.W6.W6ExecLocal
import Submission.W6.W6BlockMath

/-!
# Wave-6 `BlockSubspaceSpan` Helpers & `w6_local_lll_span_at` (`W6ExecLocalSpan`)

Exports:
1. `blockSubspaceSpan_lift_subblock`: 1-line sub-block lifting for universal `BlockSubspaceSpan`.
2. `sizeReduce_blockSubspaceSpan` & `swapStep_blockSubspaceSpan`: single-step span preservation
   for `Core.State.sizeReduce` and `Core.State.swapStep`.
3. `w6_local_lll_span_at`: `fn_local_lll` execution spec with universal `BlockSubspaceSpan`
   (zero edits to `W6ExecLocal.lean`, keeping `W6ExecEuclidA`/`B1` cached!).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecLocalSpan

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.BlockMath

/-! ## Section 1: Universal `BlockSubspaceSpan` Helpers -/

theorem blockSubspaceSpan_lift_subblock {n pos s pos' s' : Nat} {b0 b1 : Hex.Matrix Int n n}
    (hlo : pos ≤ pos') (hhi : pos' + s' ≤ pos + s)
    (hsub : ∀ bound (hb1 : pos' + s' ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan b0 b1 pos' (bound - pos')) :
    ∀ bound (hb1 : pos + s ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan b0 b1 pos (bound - pos) := by
  intro bound hb1 hb2
  have h1 := hsub bound (by omega) hb2
  refine ⟨fun r hr => h1.1 r (by omega), fun r hr1 hr2 => ?_⟩
  by_cases hlt : r.1 < pos'
  · refine ⟨fun j => if j.1 = r.1 then 1 else 0, fun col => ?_⟩
    rw [h1.1 r hlt, Finset.sum_eq_single ⟨r.1, hr2⟩]
    · simp
    · intro j _ hne; have : j.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · obtain ⟨c, hc⟩ := h1.2 r (by omega) (by omega)
    refine ⟨fun j => c ⟨j.1, by omega⟩, fun col => ?_⟩
    rw [hc col]
    refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)

private theorem rowAdd_blockSubspaceSpan {n pos bound : Nat} (b : Hex.Matrix Int n n)
    (j k : Fin n) (c : Int) (hjk : j.1 < k.1) (hpk : pos ≤ k.1) (hkb : k.1 < bound) (hbn : bound ≤ n) :
    BlockSubspaceSpan b (Hex.Matrix.rowAdd b j k c) pos (bound - pos) := by
  refine ⟨fun r hr => Hex.Matrix.row_rowAdd_of_ne b j c (by intro h; have := congrArg Fin.val h; omega),
    fun r hr1 hr2 => ?_⟩
  by_cases hrk : r = k
  · subst hrk
    refine ⟨fun u => (if u.1 = r.1 then 1 else 0) + (if u.1 = j.1 then c else 0), fun col => ?_⟩
    rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_rowAdd]
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ u : Fin (pos + (bound - pos)), (if u.1 = r.1 then (1 : Int) else 0) * (b.row ⟨u.1, by omega⟩)[col] =
        (b.row r)[col] := by
      rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
      · simp
      · intro u _ hne; have : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ u : Fin (pos + (bound - pos)), (if u.1 = j.1 then c else 0) * (b.row ⟨u.1, by omega⟩)[col] =
        c * (b.row j)[col] := by
      rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
      · simp
      · intro u _ hne; have : u.1 ≠ j.1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, Hex.Matrix.getElem_row, Hex.Matrix.getElem_row, ite_true]
  · refine ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => ?_⟩
    rw [Hex.Matrix.row_rowAdd_of_ne b j c hrk, Finset.sum_eq_single ⟨r.1, hr2⟩]
    · simp
    · intro u _ hne; have : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem sizeReduceColumn_blockSubspaceSpan {n pos bound : Nat} (st : Core.State n n)
    (j k : Fin n) (hjk : j.1 < k.1) (hpk : pos ≤ k.1) (hkb : k.1 < bound) (hbn : bound ≤ n) :
    BlockSubspaceSpan st.b (st.sizeReduceColumn j k hjk).b pos (bound - pos) := by
  unfold Hex.Internal.LLLState.sizeReduceColumn
  dsimp only
  split_ifs
  · exact rowAdd_blockSubspaceSpan st.b j k _ hjk hpk hkb hbn
  · exact BlockSubspaceSpan.refl st.b pos (bound - pos) (by omega)

theorem sizeReduce_blockSubspaceSpan {n pos bound k : Nat} (st : Core.State n n)
    (hpk : pos ≤ k) (hkb : k < bound) (hbn : bound ≤ n) :
    BlockSubspaceSpan st.b (st.sizeReduce k).b pos (bound - pos) := by
  have hk : k < n := by omega
  unfold Hex.Internal.LLLState.sizeReduce
  rw [dite_eq_left hk]
  let kFin : Fin n := ⟨k, hk⟩
  let step : Fin k → Core.State n n → Core.State n n :=
    fun j s => s.sizeReduceColumn ⟨j.1, Nat.lt_trans j.isLt hk⟩ kFin j.isLt
  have hfold : ∀ (m : Nat) (f : Fin m → Core.State n n → Core.State n n) (s : Core.State n n),
      (∀ (j : Fin m) (cur : Core.State n n), BlockSubspaceSpan cur.b (f j cur).b pos (bound - pos)) →
      BlockSubspaceSpan s.b (Fin.foldr m f s).b pos (bound - pos) := by
    intro m
    induction m with
    | zero => intro f s _; rw [Fin.foldr_zero]; exact BlockSubspaceSpan.refl s.b pos (bound - pos) (by omega)
    | succ m' ih =>
      intro f s hf
      rw [Fin.foldr_succ]
      exact (ih (fun j => f j.succ) s (fun j cur => hf j.succ cur)).trans (hf 0 _)
  exact hfold k step st (fun j cur => sizeReduceColumn_blockSubspaceSpan cur ⟨j.1, Nat.lt_trans j.isLt hk⟩ kFin j.isLt hpk hkb hbn)

theorem swapStep_blockSubspaceSpan {n pos bound k : Nat} (st : Core.State n n)
    (hpk : pos < k) (hkb : k < bound) (hbn : bound ≤ n) :
    BlockSubspaceSpan st.b (st.swapStep k).b pos (bound - pos) := by
  have hk : k < n := by omega
  have hk0 : 0 < k := by omega
  unfold Hex.Internal.LLLState.swapStep
  rw [dite_eq_left hk, dite_eq_left hk0]
  dsimp only [Hex.GramSchmidt.Int.adjacentSwap]
  let kFin : Fin n := ⟨k, hk⟩
  let km1 : Fin n := Hex.GramSchmidt.prevRow kFin hk0
  have hkm1 : km1.1 = k - 1 := rfl
  refine ⟨fun r hr => Hex.Matrix.row_rowSwap_of_ne st.b
      (by intro h; have := congrArg Fin.val h; simp [Hex.GramSchmidt.prevRow] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
    fun r hr1 hr2 => ?_⟩
  by_cases h1 : r = km1
  · subst h1
    refine ⟨fun u => if u.1 = k then 1 else 0, fun col => ?_⟩
    rw [Hex.Matrix.row_rowSwap_left, Finset.sum_eq_single ⟨k, by omega⟩]
    · simp
    · intro u _ hne; have : u.1 ≠ k := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h2 : r = kFin
    · subst h2
      refine ⟨fun u => if u.1 = k - 1 then 1 else 0, fun col => ?_⟩
      rw [Hex.Matrix.row_rowSwap_right, Finset.sum_eq_single ⟨k - 1, by omega⟩]
      · simp [Hex.GramSchmidt.prevRow]
      · intro u _ hne; have : u.1 ≠ k - 1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => ?_⟩
      rw [Hex.Matrix.row_rowSwap_of_ne st.b h1 h2, Finset.sum_eq_single ⟨r.1, hr2⟩]
      · simp
      · intro u _ hne; have : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 2: `w6_local_lll_span_at` (`LBL_fn_local_lll = 3669`) -/

private theorem sizeReduce_D_eq {n : Nat} (st : Core.State n n) (row : Nat) (j : Fin (n + 1)) :
    D (st.sizeReduce row) j = D st j := by
  simp only [D, Hex.Internal.LLLState.sizeReduce_d]

private theorem swapStep_D_eq_of_ne {n : Nat} (st : Core.State n n) (row : Fin n) (hpos : 0 < row.val)
    (j : Fin (n + 1)) (hne : j.val ≠ row.val) :
    D (st.swapStep row.val) j = D st j := by
  have h := LLLBounds.swap_dAt st row hpos
  have h1 := congrFun h j.val
  rw [dAt_fin, dAt_fin] at h1
  simpa only [ite_eq_right hne] using h1

private theorem swapStep_D_lt_of_fail {n : Nat} (st : Core.State n n) (hbdry : TargetBounds.Boundary st)
    (row : Fin n) (hpos : 0 < row.val)
    (hfail : 100 * (D st row.succ * D st (Hex.GramSchmidt.prevRow row hpos).castSucc +
      Nu st row (Hex.GramSchmidt.prevRow row hpos) ^ 2) < 99 * (D st row.castSucc) ^ 2) :
    100 * D (st.swapStep row.val) row.castSucc < 99 * D st row.castSucc := by
  have hprod := LLLBounds.swap_pivot_product st hbdry.valid hbdry.independent row hpos
  have hd_pos : 0 < D st row.castSucc := (hbdry.determinant row.castSucc).1
  nlinarith

private theorem sizeReduce_prefixSizeReduced {n : Nat} (st : Core.State n n)
    (hbdry : TargetBounds.Boundary st) (row : Fin n)
    (hpre : PrefixSizeReduced st.b row.val) :
    PrefixSizeReduced (st.sizeReduce row.val).b (row.val + 1) := by
  intro i j hi hin hji
  rcases Nat.lt_or_ge i row.val with hlt | hge
  · have hrow := Hex.Internal.LLLState.sizeReduce_coeffs_row_of_ne st row.val ⟨i, hin⟩ (Nat.ne_of_lt hlt)
    have hμ : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.sizeReduce row.val).b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ =
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ := by
      unfold Hex.GramSchmidt.entry
      exact congrArg (fun r => r.get ⟨j, Nat.lt_trans hji hin⟩) hrow
    rw [hμ]; exact hpre i j hlt hin hji
  · have heq : i = row.val := by omega
    subst heq
    exact Hex.Internal.LLLState.sizeReduce_size_reduced st row.val row.isLt hbdry.valid hbdry.independent j hji

private theorem nu_eq_d_mul_entry {n : Nat} (st : Core.State n n) (hvalid : st.Valid)
    (i j : Fin n) (hji : j.val < i.val) :
    ((Nu st i j : Int) : Rat) =
      ((D st j.succ : Int) : Rat) *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) i j := by
  have h := HexLLLTheory.lllState_ν_eq_coeffs st hvalid i.val j.val i.isLt j.isLt hji
  change ((Nu st i j : Int) : Rat) =
    (st.d.get j.succ : Rat) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) i j at h
  simpa only [D, Int.ofNat_eq_natCast, Int.cast_natCast] using h

private theorem sizeReduce_lovasz_of_ne {n : Nat} (st : Core.State n n) (row : Nat)
    (r : Fin n) (hr0 : 0 < r.val) (hne : r.val ≠ row) (hbdry : TargetBounds.Boundary st)
    (hlov : LLLBounds.Lovasz st r hr0) :
    LLLBounds.Lovasz (st.sizeReduce row) r hr0 := by
  have hvalid' := Hex.Internal.LLLState.sizeReduce_valid st row hbdry.valid
  have hμ : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.sizeReduce row).b) r (Hex.GramSchmidt.prevRow r hr0) =
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) r (Hex.GramSchmidt.prevRow r hr0) := by
    have hrow := Hex.Internal.LLLState.sizeReduce_coeffs_row_of_ne st row r hne
    unfold Hex.GramSchmidt.entry
    exact congrArg (fun rowV => rowV.get (Hex.GramSchmidt.prevRow r hr0)) hrow
  have hnu_eq : Nu (st.sizeReduce row) r (Hex.GramSchmidt.prevRow r hr0) = Nu st r (Hex.GramSchmidt.prevRow r hr0) := by
    have hprev_lt : (Hex.GramSchmidt.prevRow r hr0).val < r.val := by simp [Hex.GramSchmidt.prevRow]; omega
    have h1 := nu_eq_d_mul_entry (st.sizeReduce row) hvalid' r (Hex.GramSchmidt.prevRow r hr0) hprev_lt
    have h2 := nu_eq_d_mul_entry st hbdry.valid r (Hex.GramSchmidt.prevRow r hr0) hprev_lt
    have hd_eq : D (st.sizeReduce row) (Hex.GramSchmidt.prevRow r hr0).succ = D st (Hex.GramSchmidt.prevRow r hr0).succ :=
      sizeReduce_D_eq st row _
    have hcast : ((Nu (st.sizeReduce row) r (Hex.GramSchmidt.prevRow r hr0) : Int) : Rat) =
        ((Nu st r (Hex.GramSchmidt.prevRow r hr0) : Int) : Rat) := by
      rw [h1, h2, hd_eq, hμ]
    exact_mod_cast hcast
  unfold LLLBounds.Lovasz at hlov ⊢
  rw [sizeReduce_D_eq, sizeReduce_D_eq, sizeReduce_D_eq, hnu_eq]
  exact hlov

private theorem swapStep_lovasz_below {n : Nat} (st : Core.State n n) (hbdry : TargetBounds.Boundary st)
    (row : Fin n) (hpos : 0 < row.val) (r : Fin n) (hr0 : 0 < r.val) (hlt : r.val + 1 < row.val)
    (hlov : LLLBounds.Lovasz st r hr0) :
    LLLBounds.Lovasz (st.swapStep row.val) r hr0 := by
  have hvalid' := Hex.Internal.LLLState.swapStep_valid st row.val hbdry.independent hbdry.valid
  have hμ := Hex.Internal.LLLState.swapStep_coeffs_below st row.val row.isLt hpos r.val (r.val - 1) hlt (by omega)
  have hd1 := swapStep_D_eq_of_ne st row hpos r.succ (by simp; omega)
  have hd2 := swapStep_D_eq_of_ne st row hpos (Hex.GramSchmidt.prevRow r hr0).castSucc (by simp [Hex.GramSchmidt.prevRow]; omega)
  have hd3 := swapStep_D_eq_of_ne st row hpos r.castSucc (by simp; omega)
  have hd4 := swapStep_D_eq_of_ne st row hpos (Hex.GramSchmidt.prevRow r hr0).succ (by simp [Hex.GramSchmidt.prevRow]; omega)
  have hnu_eq : Nu (st.swapStep row.val) r (Hex.GramSchmidt.prevRow r hr0) = Nu st r (Hex.GramSchmidt.prevRow r hr0) := by
    have hprev_lt : (Hex.GramSchmidt.prevRow r hr0).val < r.val := by simp [Hex.GramSchmidt.prevRow]; omega
    have h1 := nu_eq_d_mul_entry (st.swapStep row.val) hvalid' r (Hex.GramSchmidt.prevRow r hr0) hprev_lt
    have h2 := nu_eq_d_mul_entry st hbdry.valid r (Hex.GramSchmidt.prevRow r hr0) hprev_lt
    have hμ' : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.swapStep row.val).b) r (Hex.GramSchmidt.prevRow r hr0) =
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) r (Hex.GramSchmidt.prevRow r hr0) := hμ
    have hcast : ((Nu (st.swapStep row.val) r (Hex.GramSchmidt.prevRow r hr0) : Int) : Rat) =
        ((Nu st r (Hex.GramSchmidt.prevRow r hr0) : Int) : Rat) := by
      rw [h1, h2, hd4, hμ']
    exact_mod_cast hcast
  unfold LLLBounds.Lovasz at hlov ⊢
  rw [hd1, hd2, hd3, hnu_eq]
  exact hlov

/-- Swapping rows `row - 1` and `row` AFTER size-reducing row `row` preserves `PrefixSizeReduced`
up to `row` (including the new row `row - 1`, which IS the old row `row`!). -/
private theorem swapStep_prefixSizeReduced_of_cellSwap {n : Nat} (values : Heap)
    (st : Core.State n n) (hbdry : TargetBounds.Boundary st) (hsmall : n ≤ 1024)
    (row : Fin n) (hpos : 0 < row.val)
    (hview : Controller64.NativeView (project values) st)
    (hpre : PrefixSizeReduced st.b (row.val + 1)) :
    PrefixSizeReduced (st.swapStep row.val).b row.val := by
  have hvalid' := Hex.Internal.LLLState.swapStep_valid st row.val hbdry.independent hbdry.valid
  have hswapView := CellSwap64.native values st row hpos hsmall hview
  intro i j hi hin hji
  rcases Nat.lt_or_ge (i + 1) row.val with hlt | hge
  · have hμ := Hex.Internal.LLLState.swapStep_coeffs_below st row.val row.isLt hpos i j hlt hji
    have hμ' : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.swapStep row.val).b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ =
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ := hμ
    rw [hμ']; exact hpre i j (by omega) hin hji
  · have hi_eq : i = row.val - 1 := by omega
    subst hi_eq
    have hjrow : j < row.val := by omega
    have hjn : j < n := Nat.lt_trans hjrow row.isLt
    let jFin : Fin n := ⟨j, hjn⟩
    have hnu_eq : Nu (st.swapStep row.val) ⟨row.val - 1, hin⟩ jFin = Nu st row jFin := by
      have hsem := hview.swappedHeap_view (project values) st row hpos
      have hv1 : Controller64.swappedHeap (project values) row.val (.nu (row.val - 1) j) =
          Nu (st.swapStep row.val) ⟨row.val - 1, hin⟩ jFin :=
        hsem.coefficient ⟨row.val - 1, hin⟩ jFin hji
      have hv2 : project values (.nu row.val j) = Nu st row jFin :=
        hview.coefficient row jFin hjrow
      have hsw : Controller64.swappedHeap (project values) row.val (.nu (row.val - 1) j) =
          project values (.nu row.val j) := by
        unfold Controller64.swappedHeap
        simp only [show ¬ row.val - 1 = row.val by omega,
          show j < row.val - 1 by omega, show ¬ j = row.val - 1 by omega, show ¬ j = row.val by omega,
          ite_true, ite_false, and_self, and_false, false_and]
      rw [← hv1, hsw, hv2]
    have hd_eq : D (st.swapStep row.val) jFin.succ = D st jFin.succ :=
      swapStep_D_eq_of_ne st row hpos jFin.succ (by simp [jFin]; omega)
    have hd_pos : (0 : Rat) < ((D st jFin.succ : Int) : Rat) := by
      exact_mod_cast (hbdry.determinant jFin.succ).1
    have h1 := nu_eq_d_mul_entry (st.swapStep row.val) hvalid' ⟨row.val - 1, hin⟩ jFin hji
    have h2 := nu_eq_d_mul_entry st hbdry.valid row jFin hjrow
    have hμ_eq : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.swapStep row.val).b) ⟨row.val - 1, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ =
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) row jFin := by
      have hmul : ((D st jFin.succ : Int) : Rat) *
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.swapStep row.val).b) ⟨row.val - 1, hin⟩ jFin =
          ((D st jFin.succ : Int) : Rat) *
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) row jFin := by
        conv_lhs => rw [← hd_eq, ← h1, hnu_eq, h2]
      exact mul_left_cancel₀ (ne_of_gt hd_pos) hmul
    rw [hμ_eq]
    exact hpre row.val j (by omega) row.isLt hjrow


private structure LocalLLLSpanInvData {n : Nat} (st0 : Core.State n n) (lo hi : Nat)
    (values : Heap) (row swaps : Nat) where
  st : Core.State n n
  view : Controller64.NativeView (project values) st
  boundary : TargetBounds.Boundary st
  const : CellLovasz64.Constants values
  row_bounds : lo + 1 ≤ row ∧ row ≤ hi
  size_red : PrefixSizeReduced st.b row
  local_lov : ∀ r (hr1 : lo < r) (hr2 : r < row) (hrn : r < n), LLLBounds.Lovasz st ⟨r, hrn⟩ (by dsimp only; omega)
  pot_prog : (100 : Int) ^ swaps * LLLBounds.loopPotential st ≤
             (99 : Int) ^ swaps * LLLBounds.loopPotential st0
  det_mono : ∀ j : Fin (n + 1), D st j ≤ D st0 j
  det_out : ∀ j : Fin (n + 1), (j.val ≤ lo ∨ hi ≤ j.val) → D st j = D st0 j
  full_det : Hex.GramSchmidt.Int.gramDet st.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl
  lattice : ∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice st0.b v
  span : ∀ bound (hb1 : hi ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b st.b lo (bound - lo) (by have := row_bounds.1; have := row_bounds.2; omega)

private def LocalLLLSpanInv {n : Nat} (st0 : Core.State n n) (lo hi : Nat)
    (values : Heap) (row swaps : Nat) : Prop :=
  Nonempty (LocalLLLSpanInvData st0 lo hi values row swaps)

/-- Budget per `fn_local_lll` call (well under `2^{88}` cycles!). -/
private def localLLLSpanBudget : Nat :=
  (2 * 40257423360 + 1025) * (CapacityBudget.phaseCap + CapacityBudget.swapCap + 120) + CapacityBudget.phaseCap + 100

private theorem bitvec_slt_ofNat_small {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega)]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega)]
  rw [h1, h2]; simp

/-- Complete execution spec for `fn_local_lll(x10 = lo, x11 = hi)` (`LBL_fn_local_lll = 3669`). -/
theorem w6_local_lll_span_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n lo hi : Nat) (values : Heap) (st0 : Core.State n n) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_local_lll)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 lo)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 hi)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hlo_lt : lo < hi) (hhi_le : hi ≤ n) (hsmall : n ≤ 1024)
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hview : Controller64.NativeView (project values) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants values)
    (hpre : PrefixSizeReduced st0.b lo) :
    ∃ (t : State) (steps cycles : Nat) (values1 : Heap) (st1 : Core.State n n),
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t (w6Heap cfg p k a b) values1 ∧
      Controller64.NativeView (project values1) st1 ∧
      TargetBounds.Boundary st1 ∧
      CellLovasz64.Constants values1 ∧
      PrefixSizeReduced st1.b hi ∧
      (∀ r (hr1 : lo < r) (hr2 : r < hi) (hrn : r < n), LLLBounds.Lovasz st1 ⟨r, hrn⟩ (by dsimp only; omega)) ∧
      (∀ j : Fin (n + 1), D st1 j ≤ D st0 j) ∧
      (∀ j : Fin (n + 1), (j.val ≤ lo ∨ hi ≤ j.val) → D st1 j = D st0 j) ∧
      Hex.GramSchmidt.Int.gramDet st1.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice st1.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ bound (hb1 : hi ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b st1.b lo (bound - lo)) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress (w6Heap cfg p k a b) slot) = s.getMem (slotAddress (w6Heap cfg p k a b) slot)) ∧
      W6ExtraPreservedExcept (w6Heap cfg p k a b) s t [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE] ∧
      steps ≤ ExecLocal.localLLLBudget ∧
      cycles ≤ ExecLocal.localLLLBudget := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  let changed : List Nat := [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE]
  -- Helper: loop induction from `3677` (`lll_loop`) with measure `M = 2 * (40257423360 - swaps) + (hi - row)`!
  have hloop : ∀ (M : Nat) (row swaps : Nat) (vals : Heap) (u : State),
      2 * (40257423360 - swaps) + (hi - row) ≤ M →
      LocalLLLSpanInv st0 lo hi vals row swaps →
      u.pc = pcAt 3677 →
      u.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
      u.getReg .x29 = BitVec.ofNat 64 heap →
      u.getMem (slotAddress heap 2) = BitVec.ofNat 64 n →
      u.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC →
      u.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 lo →
      u.getMem (w6CtrlAddr heap CTRL_TMP1) = BitVec.ofNat 64 hi →
      u.getMem (w6CtrlAddr heap CTRL_TMP2) = BitVec.ofNat 64 row →
      Realizes u heap vals →
      ∃ (t : State) (steps cycles : Nat) (vals1 : Heap) (st1 : Core.State n n),
        Cps (w6Image cfg) regs u t steps cycles ∧
        t.pc = retPC ∧
        t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧
        t.getReg .x30 = u.getReg .x30 ∧
        Realizes t heap vals1 ∧
        Controller64.NativeView (project vals1) st1 ∧
        TargetBounds.Boundary st1 ∧
        CellLovasz64.Constants vals1 ∧
        PrefixSizeReduced st1.b hi ∧
        (∀ r (hr1 : lo < r) (hr2 : r < hi) (hrn : r < n), LLLBounds.Lovasz st1 ⟨r, hrn⟩ (by dsimp only; omega)) ∧
        (∀ j : Fin (n + 1), D st1 j ≤ D st0 j) ∧
        (∀ j : Fin (n + 1), (j.val ≤ lo ∨ hi ≤ j.val) → D st1 j = D st0 j) ∧
        Hex.GramSchmidt.Int.gramDet st1.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice st1.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
        (∀ bound (hb1 : hi ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b st1.b lo (bound - lo)) ∧
        (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = u.getMem (slotAddress heap slot)) ∧
        W6ExtraPreservedExcept heap u t changed ∧
        steps ≤ (M + 1) * (CapacityBudget.phaseCap + CapacityBudget.swapCap + 120) ∧
        cycles ≤ (M + 1) * (CapacityBudget.phaseCap + CapacityBudget.swapCap + 120) := by
    intro M
    induction M with
    | zero =>
      intro row swaps vals u hM hinv hpcu hu28 hu29 hus2 hura hulo huhi hurow hureal
      obtain ⟨inv⟩ := hinv
      have hsw_lt := TargetIterationBounds.swap_count_bound swaps (LLLBounds.loopPotential inv.st)
        (LLLBounds.loopPotential st0) (TargetIterationBounds.potential_positive inv.boundary)
        (TargetIterationBounds.potential_bound hbdry hsmall) inv.pot_prog
      omega
    | succ M ih =>
      intro row swaps vals u hM hinv hpcu hu28 hu29 hus2 hura hulo huhi hurow hureal
      obtain ⟨inv⟩ := hinv
      have hsw_lt := TargetIterationBounds.swap_count_bound swaps (LLLBounds.loopPotential inv.st)
        (LLLBounds.loopPotential st0) (TargetIterationBounds.potential_positive inv.boundary)
        (TargetIterationBounds.potential_bound hbdry hsmall) inv.pot_prog
      -- `3677`: LD x10, TMP2(row); `3678`: LD x11, TMP1(hi); `3679`: BGE x10, x11, 3696
      have c0 := w6_step_ld (regions := regs) (by decide) .x10 .x28 _ (w6_code_localLLL_at cfg 3677 8 rfl (by decide) _ rfl)
        u hpcu (addr := w6CtrlAddr heap CTRL_TMP2) (val := BitVec.ofNat 64 row) (by rw [hu28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
        (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide)) hurow
      have c1 := w6_step_ld (regions := regs) (by decide) .x11 .x28 _ (w6_code_localLLL_at cfg 3678 9 rfl (by decide) _ rfl)
        ((u.setReg .x10 (BitVec.ofNat 64 row)).setPC (pcAt 3678)) rfl (addr := w6CtrlAddr heap CTRL_TMP1) (val := BitVec.ofNat 64 hi)
        (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hu28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
        (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) (by rw [getMem_setPC, getMem_setReg]; exact huhi)
      let u2 := (u.setReg .x10 (BitVec.ofNat 64 row)).setReg .x11 (BitVec.ofNat 64 hi)
      have c01 : Cps (w6Image cfg) regs u (u2.setPC (pcAt 3679)) 2 2 :=
        cps_finish (c0.trans c1) (by rw [setPC_setReg_comm, setPC_overwrite]) rfl rfl
      by_cases hdone : hi ≤ row
      · -- Exit loop: `3679 → 3696 → 3697 → retPC`!
        have hrow_eq : row = hi := by have := inv.row_bounds.2; omega
        have c2 := w6_step_bge_ge (regions := regs) (target := 3696) (by decide) .x10 .x11 _
          (w6_code_localLLL_at cfg 3679 10 rfl (by decide) _ rfl) (u2.setPC (pcAt 3679)) rfl
          (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [bitvec_slt_ofNat_small (by omega) (by omega)]; exact decide_eq_false (by omega))
          (by decide)
        have c3 := w6_step_ld (regions := regs) (by decide) .x1 .x28 _ (w6_code_localLLL_at cfg 3696 27 rfl (by decide) _ rfl)
          (u2.setPC (pcAt 3696)) rfl (addr := w6CtrlAddr heap CTRL_RA_SAVE) (val := retPC)
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), hu28]; exact w6_ctrl_addr_eq heap CTRL_RA_SAVE (by decide))
          (hs.w6_rw hkp hp (off := CTRL_RA_SAVE * 8) (by decide) (by decide)) (by rw [getMem_setPC, getMem_setReg, getMem_setReg]; exact hura)
        have c4 := w6_step_jalr_x0 (regions := regs) (by decide) .x1 (w6_code_localLLL_at cfg 3697 28 rfl (by decide) _ rfl)
          ((u2.setReg .x1 retPC).setPC (pcAt 3697)) rfl (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) hret_even
        have cAll : Cps (w6Image cfg) regs u ((u2.setReg .x1 retPC).setPC retPC) 5 5 :=
          cps_finish (cps_chain (cps_chain (c01.trans c2) c3 (by rw [setPC_overwrite])) c4 (by rw [setPC_setReg_comm, setPC_overwrite]))
            (by rw [setPC_overwrite]) rfl rfl
        rw [hrow_eq] at inv
        refine ⟨_, 5, 5, vals, inv.st, cAll, rfl,
          by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu28,
          by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu29,
          by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          realizes_of_memory hureal (by simp only [u2, mem_setPC, mem_setReg_eq]),
          inv.view, inv.boundary, inv.const, inv.size_red, inv.local_lov, inv.det_mono, inv.det_out,
          inv.full_det, inv.lattice, inv.span, fun _ _ => by simp only [u2, getMem_setPC, getMem_setReg], fun _ _ _ _ => by simp only [u2, getMem_setPC, getMem_setReg],
          by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩
      · -- Active iteration: `row < hi`!
        have hrow_lt : row < hi := by omega
        have hrow_n : row < n := by omega
        have hrow_pos : 1 ≤ row := by have := inv.row_bounds.1; omega
        let rFin : Fin n := ⟨row, hrow_n⟩
        have c2 := w6_step_bge_lt (regions := regs) (by decide) .x10 .x11 _
          (w6_code_localLLL_at cfg 3679 10 rfl (by decide) _ rfl) (u2.setPC (pcAt 3679)) rfl
          (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [bitvec_slt_ofNat_small (by omega) (by omega)]; exact decide_eq_true hrow_lt)
        have c3 := w6_step_jal_x1 (regions := regs) (target := LBL_fn_call_reduce_test) (by decide) (BitVec.ofNat 21 2097012)
          (w6_code_localLLL_at cfg 3680 11 rfl (by decide) _ rfl) (u2.setPC (pcAt 3680)) rfl (by decide)
        let u3 := (u2.setReg .x1 (pcAt 3681)).setPC (pcAt LBL_fn_call_reduce_test)
        have c03 : Cps (w6Image cfg) regs u u3 4 4 :=
          cps_finish (cps_chain (c01.trans c2) c3 (by rw [setPC_overwrite])) (by rw [setPC_setReg_comm, setPC_overwrite]) rfl rfl
        -- Safety for `fn_call_reduce_test(row)`
        have hps := w6_phase_safe_realized vals inv.st rFin hsmall inv.view inv.boundary inv.size_red u heap hureal
        have hpv := CellReductionRow64.phase_native vals inv.st rFin hsmall inv.view
        have hpb := inv.boundary.phase hsmall rFin
        have hpc3 := CellPersistent64.phase_constants vals n row inv.const
        have hct : CellSafety64.Digits (CellReductionRow64.phase vals n row CellLovasz64.constantThree) 1 := by
          rw [hpc3.1]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
        have hcf : CellSafety64.Digits (CellReductionRow64.phase vals n row CellLovasz64.constantFifty) 1 := by
          rw [hpc3.2]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
        have hls := CellLovaszSafety64.native_safe (CellReductionRow64.phase vals n row)
          (inv.st.sizeReduce row) rFin hrow_pos hsmall hpv hpb hct hcf
        obtain ⟨u4, rS, rC, cRed, hu4_pc, hu4_28, hu4_29, hu4_30, hu4_real, hu4_lres, hu4_slots, hu4_ext, hrSB, hrCB⟩ :=
          w6_call_reduce_test_at hs hkp hp n row vals u3 (pcAt 3681) rfl
            (by dsimp only [u3]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) (pcAt_even 3681)
            (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
            (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu28)
            (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu29)
            hsmall hrow_pos hrow_n (by simpa only [u3, u2, getMem_setPC, getMem_setReg] using hus2)
            (realizes_of_memory hureal (by simp only [u3, u2, mem_setPC, mem_setReg_eq])) hps hls
        let measured := CellLovasz64.state (CellReductionRow64.phase vals n row) row
        have hmv := CellLovasz64.native_view (CellReductionRow64.phase vals n row) row (inv.st.sizeReduce row) hpv
        have hmc3 := CellPersistent64.lovasz_constants (CellReductionRow64.phase vals n row) row hpc3
        have hsr_red : PrefixSizeReduced (inv.st.sizeReduce row).b (row + 1) :=
          sizeReduce_prefixSizeReduced inv.st inv.boundary rFin inv.size_red
        have hpot_sr : LLLBounds.loopPotential (inv.st.sizeReduce row) = LLLBounds.loopPotential inv.st :=
          LLLBounds.phase_potential inv.st row
        have hu4_ctrl : ∀ c ∈ ([CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE] : List Nat),
            u4.getMem (w6CtrlAddr heap c) = u.getMem (w6CtrlAddr heap c) := by
          intro c hc
          have hnc : ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), c * 8 ≠ x * 8 := by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hx
            rcases hc with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> decide
          have hc_lt : c * 8 + 8 ≤ W6_EXTRA_BYTES := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl <;> decide
          have h1 := hu4_ext (c * 8) hc_lt (by omega) hnc
          rw [w6CtrlAddr_eq]; exact h1.trans (by simp only [u3, u2, getMem_setPC, getMem_setReg]; rfl)
        have cLoadRes := w6_step_ld (regions := regs) (by decide) .x2 .x28 _ (w6_code_localLLL_at cfg 3681 12 rfl (by decide) _ rfl)
          u4 hu4_pc (addr := w6CtrlAddr heap CTRL_LOVASZ_RES) (val := if CellOuter64.negative measured then 1#64 else 0#64)
          (by rw [hu4_28]; exact w6_ctrl_addr_eq heap CTRL_LOVASZ_RES (by decide))
          (hs.w6_rw hkp hp (off := CTRL_LOVASZ_RES * 8) (by decide) (by decide)) hu4_lres
        by_cases hneg : CellOuter64.negative measured
        · -- FAIL branch (`3682 → 3687 → fn_call_swap → update k → 3677`)
          have cBr := w6_step_bne_ne (regions := regs) (target := 3687) (by decide) .x2 .x0 _
            (w6_code_localLLL_at cfg 3682 13 rfl (by decide) _ rfl)
            ((u4.setReg .x2 (if CellOuter64.negative measured then 1#64 else 0#64)).setPC (pcAt 3682)) rfl
            (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), ite_eq_left hneg, getReg_x0]; decide) (by decide)
          let u5 := (u4.setReg .x2 1#64)
          have cLdK := w6_step_ld (regions := regs) (by decide) .x10 .x28 _ (w6_code_localLLL_at cfg 3687 18 rfl (by decide) _ rfl)
            (u5.setPC (pcAt 3687)) rfl (addr := w6CtrlAddr heap CTRL_TMP2) (val := BitVec.ofNat 64 row)
            (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hu4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
            (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide))
            (by rw [getMem_setPC, getMem_setReg]; exact (hu4_ctrl CTRL_TMP2 (by simp)).trans hurow)
          have cJalSw := w6_step_jal_x1 (regions := regs) (target := LBL_fn_call_swap) (by decide) (BitVec.ofNat 21 2097016)
            (w6_code_localLLL_at cfg 3688 19 rfl (by decide) _ rfl)
            ((u5.setReg .x10 (BitVec.ofNat 64 row)).setPC (pcAt 3688)) rfl (by decide)
          let u6 := ((u5.setReg .x10 (BitVec.ofNat 64 row)).setReg .x1 (pcAt 3689)).setPC (pcAt LBL_fn_call_swap)
          have cToSw : Cps (w6Image cfg) regs u4 u6 4 4 := by
            have p1 := cps_chain cLoadRes cBr rfl
            have p2 := cps_chain p1 cLdK (by simp only [u5, ite_eq_left hneg, setPC_overwrite])
            have p3 := cps_chain p2 cJalSw (by rw [setPC_setReg_comm, setPC_overwrite])
            exact cps_finish p3 (by rw [setPC_setReg_comm, setPC_overwrite]) rfl rfl
          have hgd := (CellLovasz64.negative_iff_swap (CellReductionRow64.phase vals n row) row hpc3).mp hneg
          rw [hpv.lovasz_classical _ _ rFin hrow_pos] at hgd
          have hnotlov : ¬ LLLBounds.Lovasz (inv.st.sizeReduce row) rFin hrow_pos := decide_eq_false_iff_not.mp hgd
          have hst : 100 * (D (inv.st.sizeReduce row) rFin.succ * D (inv.st.sizeReduce row) (Hex.GramSchmidt.prevRow rFin hrow_pos).castSucc +
              Nu (inv.st.sizeReduce row) rFin (Hex.GramSchmidt.prevRow rFin hrow_pos) ^ 2) <
              99 * (D (inv.st.sizeReduce row) rFin.castSucc) ^ 2 := lt_of_not_ge hnotlov
          have hss := CellSwapSafety64.swap_safe measured (inv.st.sizeReduce row) rFin hrow_pos hsmall hmv hpb hst
          obtain ⟨u7, swS, swC, cSw, hu7_pc, hu7_28, hu7_29, hu7_30, hu7_real, hu7_slots, hu7_ext, hswSB, hswCB⟩ :=
            w6_call_swap_at hs hkp hp n row measured u6 (pcAt 3689) rfl
              (by dsimp only [u6]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) (pcAt_even 3689)
              (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
              (by simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_28)
              (by simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_29)
              hsmall hrow_pos hrow_n (by simpa only [u6, u5, getMem_setPC, getMem_setReg] using (hu4_slots 2 (by simp)).trans (by simpa only [u3, u2, getMem_setPC, getMem_setReg] using hus2))
              (realizes_of_memory hu4_real (by simp only [u6, u5, mem_setPC, mem_setReg_eq])) hss
          have hu7_ctrl : ∀ c ∈ ([CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE] : List Nat),
              u7.getMem (w6CtrlAddr heap c) = u.getMem (w6CtrlAddr heap c) := by
            intro c hc
            have hnc : ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC] : List Nat), c * 8 ≠ x * 8 := by
              intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hx
              rcases hc with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide
            have hc_lt : c * 8 + 8 ≤ W6_EXTRA_BYTES := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl | rfl | rfl <;> decide
            have h1 := hu7_ext (c * 8) hc_lt (by omega) hnc
            have h1' : u7.getMem (w6CtrlAddr heap c) = u4.getMem (w6CtrlAddr heap c) := by
              rw [w6CtrlAddr_eq]; exact h1.trans (by simp only [u6, u5, getMem_setPC, getMem_setReg]; rfl)
            exact h1'.trans (hu4_ctrl c hc)
          -- `3689..3695`: update `row` to `max (lo + 1) (row - 1)` and jump to `3677`!
          have cL1 := w6_step_ld (regions := regs) (by decide) .x10 .x28 _ (w6_code_localLLL_at cfg 3689 20 rfl (by decide) _ rfl)
            u7 hu7_pc (addr := w6CtrlAddr heap CTRL_TMP2) (val := BitVec.ofNat 64 row)
            (by rw [hu7_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
            (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide)) ((hu7_ctrl CTRL_TMP2 (by simp)).trans hurow)
          have cL2 := w6_step_ld (regions := regs) (by decide) .x11 .x28 _ (w6_code_localLLL_at cfg 3690 21 rfl (by decide) _ rfl)
            ((u7.setReg .x10 (BitVec.ofNat 64 row)).setPC (pcAt 3690)) rfl (addr := w6CtrlAddr heap CTRL_TMP0) (val := BitVec.ofNat 64 lo)
            (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hu7_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
            (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) (by rw [getMem_setPC, getMem_setReg]; exact (hu7_ctrl CTRL_TMP0 (by simp)).trans hulo)
          have cAdd := w6_step_addi (regions := regs) (by decide) .x11 .x11 _ (w6_code_localLLL_at cfg 3691 22 rfl (by decide) _ rfl)
            (((u7.setReg .x10 (BitVec.ofNat 64 row)).setReg .x11 (BitVec.ofNat 64 lo)).setPC (pcAt 3691)) rfl
            (val := BitVec.ofNat 64 (lo + 1)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add])
          let u8 := (u7.setReg .x10 (BitVec.ofNat 64 row)).setReg .x11 (BitVec.ofNat 64 (lo + 1))
          have cPost0 : Cps (w6Image cfg) regs u7 (u8.setPC (pcAt 3692)) 3 3 := by
            have p1 := cps_chain cL1 cL2 rfl
            exact cps_finish (cps_chain p1 cAdd (by rw [setPC_setReg_comm, setPC_overwrite]))
              (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]) rfl rfl
          have hcon := TargetIterationBounds.swap_contraction hpb rFin hrow_pos hnotlov
          let nextRow := max (lo + 1) (row - 1)
          have hnextInv : LocalLLLSpanInv st0 lo hi (CellSwap64.state measured n row) nextRow (swaps + 1) := by
            have hrb := inv.row_bounds
            refine ⟨⟨(inv.st.sizeReduce row).swapStep row, CellSwap64.native _ _ rFin hrow_pos hsmall hmv,
              hpb.swap rFin hrow_pos hst, CellPersistent64.swap_constants _ n row hmc3, ⟨by dsimp only [nextRow]; omega, by dsimp only [nextRow]; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
            · exact (swapStep_prefixSizeReduced_of_cellSwap measured (inv.st.sizeReduce row) hpb hsmall rFin hrow_pos hmv hsr_red).mono (by dsimp only [nextRow, rFin]; omega)
            · intro r hr1 hr2 hrn
              have hr_lt : r + 1 < row := by dsimp only [nextRow] at hr2; omega
              have hlov_sr := sizeReduce_lovasz_of_ne inv.st row ⟨r, hrn⟩ (by dsimp only; omega) (by dsimp only; omega) inv.boundary (inv.local_lov r hr1 (by omega) hrn)
              exact swapStep_lovasz_below (inv.st.sizeReduce row) hpb rFin hrow_pos ⟨r, hrn⟩ (by dsimp only; omega) hr_lt hlov_sr
            · calc (100 : Int) ^ (swaps + 1) * LLLBounds.loopPotential ((inv.st.sizeReduce row).swapStep row)
                  = (100 : Int) ^ swaps * (100 * LLLBounds.loopPotential ((inv.st.sizeReduce row).swapStep row)) := by ring
                _ ≤ (100 : Int) ^ swaps * (99 * LLLBounds.loopPotential (inv.st.sizeReduce row)) :=
                    mul_le_mul_of_nonneg_left hcon.le (by positivity)
                _ = 99 * ((100 : Int) ^ swaps * LLLBounds.loopPotential inv.st) := by rw [hpot_sr]; ring
                _ ≤ 99 * ((99 : Int) ^ swaps * LLLBounds.loopPotential st0) :=
                    mul_le_mul_of_nonneg_left inv.pot_prog (by norm_num)
                _ = _ := by ring
            · intro j
              by_cases hj : j.val = row
              · have hjeq : j = rFin.castSucc := Fin.ext hj
                rw [hjeq]
                have hdrop := swapStep_D_lt_of_fail (inv.st.sizeReduce row) hpb rFin hrow_pos hst
                have h1 : D ((inv.st.sizeReduce row).swapStep row) rFin.castSucc ≤ D (inv.st.sizeReduce row) rFin.castSucc := by
                  have hd0 : (0 : Int) < D (inv.st.sizeReduce row) rFin.castSucc := (hpb.determinant rFin.castSucc).1
                  change 100 * D ((inv.st.sizeReduce row).swapStep row) rFin.castSucc < 99 * D (inv.st.sizeReduce row) rFin.castSucc at hdrop
                  omega
                exact h1.trans (by rw [sizeReduce_D_eq]; exact inv.det_mono _)
              · rw [swapStep_D_eq_of_ne (inv.st.sizeReduce row) rFin hrow_pos j hj, sizeReduce_D_eq]
                exact inv.det_mono j
            · intro j hj
              rw [swapStep_D_eq_of_ne (inv.st.sizeReduce row) rFin hrow_pos j (by dsimp only [rFin]; rcases hj with hj1 | hj2 <;> omega), sizeReduce_D_eq]
              exact inv.det_out j hj
            · exact (TargetHermite.swap_fullDet _ row).trans ((TargetHermite.phase_fullDet _ row inv.boundary.valid).trans inv.full_det)
            · intro v; exact (Hex.Internal.LLLState.swapStep_memLattice_iff _ row v).trans
                ((Hex.Internal.LLLState.sizeReduce_memLattice_iff _ row v).trans (inv.lattice v))
            · intro bound hb1 hb2
              exact ((inv.span bound hb1 hb2).trans (sizeReduce_blockSubspaceSpan (inv.st) (by omega) (by omega) hb2)).trans
                (swapStep_blockSubspaceSpan (inv.st.sizeReduce row) (by omega) (by omega) hb2)
          -- Finish branch `lo + 1 >= row` vs `lo + 1 < row` and invoke IH!
          by_cases hstay : row ≤ lo + 1
          · have hnr : nextRow = row := by have := inv.row_bounds.1; dsimp only [nextRow]; omega
            have cStay := w6_step_bge_ge (regions := regs) (target := 3677) (by decide) .x11 .x10 _
              (w6_code_localLLL_at cfg 3692 23 rfl (by decide) _ rfl) (u8.setPC (pcAt 3692)) rfl
              (by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [bitvec_slt_ofNat_small (by omega) (by omega)]; exact decide_eq_false (by omega))
              (by decide)
            let u9 := u8.setPC (pcAt 3677)
            have cIter : Cps (w6Image cfg) regs u u9 (4 + rS + 4 + swS + 4) (4 + rC + 4 + swC + 4) :=
              cps_finish (((((c03.trans cRed).trans cToSw).trans cSw).trans cPost0).trans cStay) (by rw [setPC_overwrite]) (by omega) (by omega)
            obtain ⟨t, tS, tC, vals1, st1, cRest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hspan1, h15, h16, htSB, htCB⟩ :=
              ih nextRow (swaps + 1) _ u9 (by omega) hnextInv rfl
                (by simp only [u9, u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_28)
                (by simp only [u9, u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_29)
                (by simpa only [u9, u8, getMem_setPC, getMem_setReg] using (hu7_slots 2 (by simp)).trans (by simpa only [u6, u5, getMem_setPC, getMem_setReg] using (hu4_slots 2 (by simp)).trans (by simpa only [u3, u2, getMem_setPC, getMem_setReg] using hus2)))
                (by simpa only [u9, u8, getMem_setPC, getMem_setReg] using (hu7_ctrl CTRL_RA_SAVE (by simp)).trans hura)
                (by simpa only [u9, u8, getMem_setPC, getMem_setReg] using (hu7_ctrl CTRL_TMP0 (by simp)).trans hulo)
                (by simpa only [u9, u8, getMem_setPC, getMem_setReg] using (hu7_ctrl CTRL_TMP1 (by simp)).trans huhi)
                (by rw [hnr]; simpa only [u9, u8, getMem_setPC, getMem_setReg] using (hu7_ctrl CTRL_TMP2 (by simp)).trans hurow)
                (realizes_of_memory hu7_real (by simp only [u9, u8, mem_setPC, mem_setReg_eq]))
            refine ⟨t, _, _, vals1, st1, cIter.trans cRest, h1, h2, h3,
              h4.trans (by simp only [u9, u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_30.trans (by simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_30.trans (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]))),
              h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hspan1,
              fun slot hm => (h15 slot hm).trans (by simp only [u9, u8, getMem_setPC, getMem_setReg]; exact (hu7_slots slot hm).trans (by simp only [u6, u5, getMem_setPC, getMem_setReg]; exact (hu4_slots slot hm).trans (by simp only [u3, u2, getMem_setPC, getMem_setReg]; rfl))),
              fun off hoff hal hnc => (h16 off hoff hal hnc).trans (by
                have hnc1 : ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC] : List Nat), off ≠ x * 8 := fun x hx => hnc x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp only [changed, List.mem_cons, or_true, true_or])
                have hnc2 : ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), off ≠ x * 8 := fun x hx => hnc x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp only [changed, List.mem_cons, or_true, true_or])
                simp only [u9, u8, getMem_setPC, getMem_setReg]
                exact (hu7_ext off hoff hal hnc1).trans (by simp only [u6, u5, getMem_setPC, getMem_setReg]; exact (hu4_ext off hoff hal hnc2).trans (by simp only [u3, u2, getMem_setPC, getMem_setReg]; rfl))),
              by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩
          · have hnr : nextRow = row - 1 := by dsimp only [nextRow]; omega
            have cDec0 := w6_step_bge_lt (regions := regs) (by decide) .x11 .x10 _
              (w6_code_localLLL_at cfg 3692 23 rfl (by decide) _ rfl) (u8.setPC (pcAt 3692)) rfl
              (by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [bitvec_slt_ofNat_small (by omega) (by omega)]; exact decide_eq_true (by omega))
            have hrowm1 : BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (row - 1) := by
              apply BitVec.eq_of_toNat_eq
              have hsgn : signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
              rw [hsgn, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : row < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : row - 1 < 2 ^ 64)]
              have hrew : row + (2 ^ 64 - 1) = (row - 1) + 2 ^ 64 := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have cDec1 := w6_step_addi (regions := regs) (by decide) .x10 .x10 _ (w6_code_localLLL_at cfg 3693 24 rfl (by decide) _ rfl)
              (u8.setPC (pcAt 3693)) rfl (val := BitVec.ofNat 64 (row - 1))
              (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_self _ _ (by decide)]; exact hrowm1)
            have cDec2 := w6_step_sd (regions := regs) (by decide) .x28 .x10 _ (w6_code_localLLL_at cfg 3694 25 rfl (by decide) _ rfl)
              ((u8.setReg .x10 (BitVec.ofNat 64 (row - 1))).setPC (pcAt 3694)) rfl (addr := w6CtrlAddr heap CTRL_TMP2) (val := BitVec.ofNat 64 (row - 1))
              (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), hu7_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
              (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
            let u9' := (u8.setReg .x10 (BitVec.ofNat 64 (row - 1))).setMem (w6CtrlAddr heap CTRL_TMP2) (BitVec.ofNat 64 (row - 1))
            have cDec3 := w6_step_jal_x0 (regions := regs) (target := 3677) (by decide) (BitVec.ofNat 21 2097080)
              (w6_code_localLLL_at cfg 3695 26 rfl (by decide) _ rfl) (u9'.setPC (pcAt 3695)) rfl (by decide)
            let u9 := u9'.setPC (pcAt 3677)
            have cTail : Cps (w6Image cfg) regs (u8.setPC (pcAt 3692)) u9 4 4 := by
              have p1 := cps_chain cDec0 cDec1 (by rw [setPC_overwrite])
              have p2 := cps_chain p1 cDec2 (by rw [setPC_setReg_comm, setPC_overwrite])
              exact cps_finish (cps_chain p2 cDec3 (by rw [setPC_setMem_comm, setPC_overwrite])) (by rw [setPC_overwrite]) rfl rfl
            have cIter : Cps (w6Image cfg) regs u u9 (4 + rS + 4 + swS + 7) (4 + rC + 4 + swC + 7) :=
              cps_finish (((((c03.trans cRed).trans cToSw).trans cSw).trans cPost0).trans cTail) rfl (by omega) (by omega)
            obtain ⟨t, tS, tC, vals1, st1, cRest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hspan1, h15, h16, htSB, htCB⟩ :=
              ih nextRow (swaps + 1) _ u9 (by omega) hnextInv rfl
                (by simp only [u9, u9', u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_28)
                (by simp only [u9, u9', u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_29)
                (by
                  simp only [u9, u9', u8, getMem_setPC]
                  rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP2) (by decide) (by decide) hf.2.2.2.1).symm,
                    getMem_setReg, getMem_setReg, getMem_setReg]
                  exact (hu7_slots 2 (by simp)).trans (by simpa [u6, u5] using (hu4_slots 2 (by simp)).trans (by simpa [u3, u2] using hus2)))
                (by
                  simp only [u9, u9', u8, getMem_setPC]
                  rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_RA_SAVE) (j := CTRL_TMP2) (by decide) (by decide) (by decide) hf.2.2.2.1),
                    getMem_setReg, getMem_setReg, getMem_setReg]
                  exact (hu7_ctrl CTRL_RA_SAVE (by simp)).trans hura)
                (by
                  simp only [u9, u9', u8, getMem_setPC]
                  rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_TMP0) (j := CTRL_TMP2) (by decide) (by decide) (by decide) hf.2.2.2.1),
                    getMem_setReg, getMem_setReg, getMem_setReg]
                  exact (hu7_ctrl CTRL_TMP0 (by simp)).trans hulo)
                (by
                  simp only [u9, u9', u8, getMem_setPC]
                  rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_TMP1) (j := CTRL_TMP2) (by decide) (by decide) (by decide) hf.2.2.2.1),
                    getMem_setReg, getMem_setReg, getMem_setReg]
                  exact (hu7_ctrl CTRL_TMP1 (by simp)).trans huhi)
                (by rw [hnr]; simp only [u9, u9', getMem_setPC]; exact MachineState.getMem_setMem_eq)
                (realizes_of_memory (realizes_setMem_w6Ctrl (realizes_of_memory hu7_real (by simp only [u8, mem_setReg_eq]))
                  (idx := CTRL_TMP2) (by decide) hf.2.2.2.1) (mem_setPC _ _))
            refine ⟨t, _, _, vals1, st1, cIter.trans cRest, h1, h2, h3,
              h4.trans (by simp only [u9, u9', u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_30.trans (by simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_30.trans (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]))),
              h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hspan1, ?_, ?_, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩
            · intro slot hm
              have hsl : slot < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
              refine (h15 slot hm).trans ?_
              simp only [u9, u9', u8, getMem_setPC]
              rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP2) (by decide) hsl hf.2.2.2.1).symm,
                getMem_setReg, getMem_setReg, getMem_setReg]
              exact (hu7_slots slot hm).trans (by simp only [u6, u5, getMem_setPC, getMem_setReg]; exact (hu4_slots slot hm).trans (by simp only [u3, u2, getMem_setPC, getMem_setReg]; rfl))
            · intro off hoff hal hnc
              refine (h16 off hoff hal hnc).trans ?_
              simp only [u9, u9', u8, getMem_setPC]
              rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_TMP2 < 64) (hnc CTRL_TMP2 (by simp only [changed, List.mem_cons, or_true, true_or])) hf.2.2.2.1),
                getMem_setReg, getMem_setReg, getMem_setReg]
              have hnc1 : ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC] : List Nat), off ≠ x * 8 := fun x hx => hnc x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp only [changed, List.mem_cons, or_true, true_or])
              have hnc2 : ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), off ≠ x * 8 := fun x hx => hnc x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp only [changed, List.mem_cons, or_true, true_or])
              exact (hu7_ext off hoff hal hnc1).trans (by simp only [u6, u5, getMem_setPC, getMem_setReg]; exact (hu4_ext off hoff hal hnc2).trans (by simp only [u3, u2, getMem_setPC, getMem_setReg]; rfl))
        · -- PASS branch (`3682 → 3683..3686 → 3677` with `row + 1`)
          have hlov : LLLBounds.Lovasz (inv.st.sizeReduce row) rFin hrow_pos := by
            by_contra hnf
            have hgd := (CellLovasz64.negative_iff_swap (CellReductionRow64.phase vals n row) row hpc3).mpr
              (by rw [hpv.lovasz_classical _ _ rFin hrow_pos, decide_eq_false_iff_not]; exact hnf)
            exact hneg hgd
          have cBr := w6_step_bne_eq (regions := regs) (by decide) .x2 .x0 _ (w6_code_localLLL_at cfg 3682 13 rfl (by decide) _ rfl)
            ((u4.setReg .x2 (if CellOuter64.negative measured then 1#64 else 0#64)).setPC (pcAt 3682)) rfl
            (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), ite_eq_right hneg]; rfl)
          let u5 := u4.setReg .x2 0#64
          have cLd := w6_step_ld (regions := regs) (by decide) .x10 .x28 _ (w6_code_localLLL_at cfg 3683 14 rfl (by decide) _ rfl)
            (u5.setPC (pcAt 3683)) rfl (addr := w6CtrlAddr heap CTRL_TMP2) (val := BitVec.ofNat 64 row)
            (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hu4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
            (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide)) (by rw [getMem_setPC, getMem_setReg]; exact (hu4_ctrl CTRL_TMP2 (by simp)).trans hurow)
          have cInc := w6_step_addi (regions := regs) (by decide) .x10 .x10 _ (w6_code_localLLL_at cfg 3684 15 rfl (by decide) _ rfl)
            ((u5.setReg .x10 (BitVec.ofNat 64 row)).setPC (pcAt 3684)) rfl (val := BitVec.ofNat 64 (row + 1))
            (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add])
          have cSd := w6_step_sd (regions := regs) (by decide) .x28 .x10 _ (w6_code_localLLL_at cfg 3685 16 rfl (by decide) _ rfl)
            ((u5.setReg .x10 (BitVec.ofNat 64 (row + 1))).setPC (pcAt 3685)) rfl (addr := w6CtrlAddr heap CTRL_TMP2) (val := BitVec.ofNat 64 (row + 1))
            (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), hu4_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
            (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
          let u6' := (u5.setReg .x10 (BitVec.ofNat 64 (row + 1))).setMem (w6CtrlAddr heap CTRL_TMP2) (BitVec.ofNat 64 (row + 1))
          have cJmp := w6_step_jal_x0 (regions := regs) (target := 3677) (by decide) (BitVec.ofNat 21 2097116)
            (w6_code_localLLL_at cfg 3686 17 rfl (by decide) _ rfl) (u6'.setPC (pcAt 3686)) rfl (by decide)
          let u6 := u6'.setPC (pcAt 3677)
          have cPass : Cps (w6Image cfg) regs u4 u6 6 6 := by
            have p1 := cps_chain cLoadRes cBr rfl
            have p2 := cps_chain p1 cLd (by simp only [u5, ite_eq_right hneg, setPC_overwrite])
            have p3 := cps_chain p2 cInc (by rw [setPC_setReg_comm, setPC_overwrite])
            have p4 := cps_chain p3 cSd (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
            exact cps_finish (cps_chain p4 cJmp (by rw [setPC_setMem_comm, setPC_overwrite])) (by rw [setPC_overwrite]) rfl rfl
          have hnextInv : LocalLLLSpanInv st0 lo hi measured (row + 1) swaps := by
            have hrb := inv.row_bounds
            refine ⟨⟨inv.st.sizeReduce row, hmv, hpb, hmc3, ⟨by omega, by omega⟩, hsr_red, ?_,
              by rw [hpot_sr]; exact inv.pot_prog, fun j => by rw [sizeReduce_D_eq]; exact inv.det_mono j,
              fun j hj => by rw [sizeReduce_D_eq]; exact inv.det_out j hj,
              (TargetHermite.phase_fullDet _ row inv.boundary.valid).trans inv.full_det,
              fun v => (Hex.Internal.LLLState.sizeReduce_memLattice_iff _ row v).trans (inv.lattice v),
              fun bound hb1 hb2 => (inv.span bound hb1 hb2).trans (sizeReduce_blockSubspaceSpan inv.st (by omega) (by omega) hb2)⟩⟩
            intro r hr1 hr2 hrn
            rcases Nat.lt_or_ge r row with hlt | hge
            · exact sizeReduce_lovasz_of_ne inv.st row ⟨r, hrn⟩ (by dsimp only; omega) (by dsimp only; omega) inv.boundary (inv.local_lov r hr1 hlt hrn)
            · have hreq : r = row := by omega
              subst hreq; exact hlov
          obtain ⟨t, tS, tC, vals1, st1, cRest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hspan1, h15, h16, htSB, htCB⟩ :=
            ih (row + 1) swaps measured u6 (by omega) hnextInv rfl
              (by simp only [u6, u6', u5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_28)
              (by simp only [u6, u6', u5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_29)
              (by
                simp only [u6, u6', u5, getMem_setPC]
                rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP2) (by decide) (by decide) hf.2.2.2.1).symm,
                  getMem_setReg, getMem_setReg]
                exact (hu4_slots 2 (by simp)).trans (by simpa only [u3, u2, getMem_setPC, getMem_setReg] using hus2))
              (by
                simp only [u6, u6', u5, getMem_setPC]
                rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_RA_SAVE) (j := CTRL_TMP2) (by decide) (by decide) (by decide) hf.2.2.2.1),
                  getMem_setReg, getMem_setReg]
                exact (hu4_ctrl CTRL_RA_SAVE (by simp)).trans hura)
              (by
                simp only [u6, u6', u5, getMem_setPC]
                rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_TMP0) (j := CTRL_TMP2) (by decide) (by decide) (by decide) hf.2.2.2.1),
                  getMem_setReg, getMem_setReg]
                exact (hu4_ctrl CTRL_TMP0 (by simp)).trans hulo)
              (by
                simp only [u6, u6', u5, getMem_setPC]
                rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_TMP1) (j := CTRL_TMP2) (by decide) (by decide) (by decide) hf.2.2.2.1),
                  getMem_setReg, getMem_setReg]
                exact (hu4_ctrl CTRL_TMP1 (by simp)).trans huhi)
              (by simp only [u6, u6', getMem_setPC]; exact MachineState.getMem_setMem_eq)
              (realizes_of_memory (realizes_setMem_w6Ctrl (realizes_of_memory hu4_real (by simp only [u5, mem_setReg_eq]))
                (idx := CTRL_TMP2) (by decide) hf.2.2.2.1) (mem_setPC _ _))
          refine ⟨t, _, _, vals1, st1, ((c03.trans cRed).trans cPass).trans cRest, h1, h2, h3,
            h4.trans (by simp only [u6, u6', u5, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_30.trans (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])),
            h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hspan1, ?_, ?_, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩
          · intro slot hm
            have hsl : slot < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
            refine (h15 slot hm).trans ?_
            simp only [u6, u6', u5, getMem_setPC]
            rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP2) (by decide) hsl hf.2.2.2.1).symm,
              getMem_setReg, getMem_setReg]
            exact (hu4_slots slot hm).trans (by simp only [u3, u2, getMem_setPC, getMem_setReg]; rfl)
          · intro off hoff hal hnc
            refine (h16 off hoff hal hnc).trans ?_
            simp only [u6, u6', u5, getMem_setPC]
            rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_TMP2 < 64) (hnc CTRL_TMP2 (by simp only [changed, List.mem_cons, or_true, true_or])) hf.2.2.2.1),
              getMem_setReg, getMem_setReg]
            have hnc2 : ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), off ≠ x * 8 := fun x hx => hnc x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp only [changed, List.mem_cons, or_true, true_or])
            exact (hu4_ext off hoff hal hnc2).trans (by simp only [u3, u2, getMem_setPC, getMem_setReg]; rfl)
  -- Prologue `3669..3676` → `3677` (handles `lo = 0` vs `lo > 0` row-`lo` size-reduction!)
  have cP0 := w6_step_sd (regions := regs) (by decide) .x28 .x1 _ (w6_code_localLLL_at cfg 3669 0 rfl (by decide) _ rfl)
    s hpc (addr := w6CtrlAddr heap CTRL_RA_SAVE) (val := retPC) (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_RA_SAVE (by decide))
    (hs.w6_rw hkp hp (off := CTRL_RA_SAVE * 8) (by decide) (by decide)) hx1
  let sp1 := s.setMem (w6CtrlAddr heap CTRL_RA_SAVE) retPC
  have cP1 := w6_step_sd (regions := regs) (by decide) .x28 .x10 _ (w6_code_localLLL_at cfg 3670 1 rfl (by decide) _ rfl)
    (sp1.setPC (pcAt 3670)) rfl (addr := w6CtrlAddr heap CTRL_TMP0) (val := BitVec.ofNat 64 lo)
    (by rw [getReg_setPC, getReg_setMem, hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) (by rw [getReg_setPC, getReg_setMem]; exact hx10)
  let sp2 := sp1.setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 lo)
  have cP2 := w6_step_sd (regions := regs) (by decide) .x28 .x11 _ (w6_code_localLLL_at cfg 3671 2 rfl (by decide) _ rfl)
    (sp2.setPC (pcAt 3671)) rfl (addr := w6CtrlAddr heap CTRL_TMP1) (val := BitVec.ofNat 64 hi)
    (by rw [getReg_setPC, getReg_setMem, getReg_setMem, hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP1 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP1 * 8) (by decide) (by decide)) (by rw [getReg_setPC, getReg_setMem, getReg_setMem]; exact hx11)
  let sp3 := sp2.setMem (w6CtrlAddr heap CTRL_TMP1) (BitVec.ofNat 64 hi)
  have cPre0 : Cps (w6Image cfg) regs s (sp3.setPC (pcAt 3672)) 3 3 :=
    cps_finish (cps_chain (cps_chain cP0 cP1 rfl) cP2 (by rw [setPC_setMem_comm, setPC_overwrite])) (by rw [setPC_setMem_comm, setPC_overwrite]) rfl rfl
  have hsp3_real : Realizes sp3 heap values :=
    realizes_setMem_w6Ctrl (realizes_setMem_w6Ctrl (realizes_setMem_w6Ctrl hreal (idx := CTRL_RA_SAVE) (by decide) hf.2.2.2.1)
      (idx := CTRL_TMP0) (by decide) hf.2.2.2.1) (idx := CTRL_TMP1) (by decide) hf.2.2.2.1
  have hsp3_slots : ∀ slot < 64, sp3.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot) := by
    intro slot hsl; simp only [sp3, sp2, sp1]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP1) (by decide) hsl hf.2.2.2.1).symm,
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP0) (by decide) hsl hf.2.2.2.1).symm,
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RA_SAVE) (by decide) hsl hf.2.2.2.1).symm]
  have hsp3_ra : sp3.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC := by
    simp only [sp3, sp2, sp1]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_RA_SAVE) (j := CTRL_TMP1) (by decide) (by decide) (by decide) hf.2.2.2.1),
      getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_RA_SAVE) (j := CTRL_TMP0) (by decide) (by decide) (by decide) hf.2.2.2.1)]
    exact MachineState.getMem_setMem_eq
  have hsp3_lo : sp3.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 lo := by
    simp only [sp3, sp2]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_TMP0) (j := CTRL_TMP1) (by decide) (by decide) (by decide) hf.2.2.2.1)]
    exact MachineState.getMem_setMem_eq
  have hsp3_hi : sp3.getMem (w6CtrlAddr heap CTRL_TMP1) = BitVec.ofNat 64 hi := MachineState.getMem_setMem_eq
  have hsp3_ext : W6ExtraPreservedExcept heap s sp3 changed := by
    intro off hoff hal hnc; simp only [sp3, sp2, sp1]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_TMP1 < 64) (hnc CTRL_TMP1 (by simp only [changed, List.mem_cons, or_true, true_or])) hf.2.2.2.1),
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_TMP0 < 64) (hnc CTRL_TMP0 (by simp only [changed, List.mem_cons, or_true, true_or])) hf.2.2.2.1),
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_RA_SAVE < 64) (hnc CTRL_RA_SAVE (by simp only [changed, List.mem_cons, or_true, true_or])) hf.2.2.2.1)]
  -- Branch on `lo = 0` vs `lo > 0` to reach `3675` (`lll_init_k`) with `x10 = lo` and `PrefixSizeReduced (lo + 1)`!
  have hreach3675 : ∃ spMid mS mC valsMid,
      Cps (w6Image cfg) regs (sp3.setPC (pcAt 3672)) spMid mS mC ∧
      spMid.pc = pcAt 3675 ∧
      spMid.getReg .x10 = BitVec.ofNat 64 lo ∧
      spMid.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      spMid.getReg .x29 = BitVec.ofNat 64 heap ∧
      spMid.getReg .x30 = s.getReg .x30 ∧
      Realizes spMid heap valsMid ∧
      LocalLLLSpanInv st0 lo hi valsMid (lo + 1) 0 ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), spMid.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      spMid.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC ∧
      spMid.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 lo ∧
      spMid.getMem (w6CtrlAddr heap CTRL_TMP1) = BitVec.ofNat 64 hi ∧
      W6ExtraPreservedExcept heap s spMid changed ∧
      mS ≤ CapacityBudget.phaseCap + 55 ∧ mC ≤ CapacityBudget.phaseCap + 55 := by
    by_cases hlo0 : lo = 0
    · have cBeq := w6_step_beq_eq (regions := regs) (target := 3675) (by decide) .x10 .x0 _
        (w6_code_localLLL_at cfg 3672 3 rfl (by decide) _ rfl) (sp3.setPC (pcAt 3672)) rfl
        (by rw [getReg_setPC, getReg_setMem, getReg_setMem, getReg_setMem, hx10, hlo0]; rfl) (by decide)
      refine ⟨sp3.setPC (pcAt 3675), 1, 1, values, cps_finish cBeq (by rw [setPC_overwrite]) rfl rfl,
        rfl, by rw [getReg_setPC]; simp only [sp3, sp2, sp1, getReg_setMem]; exact hx10,
        by rw [getReg_setPC]; simp only [sp3, sp2, sp1, getReg_setMem]; exact hx28,
        by rw [getReg_setPC]; simp only [sp3, sp2, sp1, getReg_setMem]; exact hx29,
        by rw [getReg_setPC]; simp only [sp3, sp2, sp1, getReg_setMem],
        realizes_of_memory hsp3_real (mem_setPC _ _),
        ⟨⟨st0, hview, hbdry, hconst, ⟨le_rfl, by omega⟩, by rw [hlo0]; exact PrefixSizeReduced.one st0.b,
          fun _ h1 h2 _ => by omega, le_rfl, fun _ => le_rfl, fun _ _ => rfl, rfl, fun _ => Iff.rfl,
          fun bound hb1 hb2 => BlockSubspaceSpan.refl st0.b lo (bound - lo) (by omega)⟩⟩,
        fun slot hm => by rw [getMem_setPC]; exact hsp3_slots slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega),
        by rw [getMem_setPC]; exact hsp3_ra,
        by rw [getMem_setPC]; exact hsp3_lo,
        by rw [getMem_setPC]; exact hsp3_hi,
        fun off hoff hal hnc => by rw [getMem_setPC]; exact hsp3_ext off hoff hal hnc, by omega, by omega⟩
    · have hlo_pos : 1 ≤ lo := by omega
      have hlo_n : lo < n := by omega
      let loFin : Fin n := ⟨lo, hlo_n⟩
      have hne0 : BitVec.ofNat 64 lo ≠ 0#64 := fun heq => by
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lo < 2 ^ 64)] at this
        omega
      have cBne := w6_step_beq_ne (regions := regs) (by decide) .x10 .x0 _
        (w6_code_localLLL_at cfg 3672 3 rfl (by decide) _ rfl) (sp3.setPC (pcAt 3672)) rfl
        (by rw [getReg_setPC, getReg_setMem, getReg_setMem, getReg_setMem, hx10, getReg_x0]; exact hne0)
      have cJal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_call_reduce_test) (by decide) (BitVec.ofNat 21 2097040)
        (w6_code_localLLL_at cfg 3673 4 rfl (by decide) _ rfl) (sp3.setPC (pcAt 3673)) rfl (by decide)
      let sp4 := (sp3.setReg .x1 (pcAt 3674)).setPC (pcAt LBL_fn_call_reduce_test)
      have cToR : Cps (w6Image cfg) regs (sp3.setPC (pcAt 3672)) sp4 2 2 :=
        cps_finish (cps_chain cBne cJal (by rw [setPC_overwrite])) (by rw [setPC_setReg_comm, setPC_overwrite]) rfl rfl
      have hps := w6_phase_safe_realized values st0 loFin hsmall hview hbdry hpre s heap hreal
      have hpv := CellReductionRow64.phase_native values st0 loFin hsmall hview
      have hpb := hbdry.phase hsmall loFin
      have hpc3 := CellPersistent64.phase_constants values n lo hconst
      have hct : CellSafety64.Digits (CellReductionRow64.phase values n lo CellLovasz64.constantThree) 1 := by
        rw [hpc3.1]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
      have hcf : CellSafety64.Digits (CellReductionRow64.phase values n lo CellLovasz64.constantFifty) 1 := by
        rw [hpc3.2]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
      have hls := CellLovaszSafety64.native_safe (CellReductionRow64.phase values n lo)
        (st0.sizeReduce lo) loFin hlo_pos hsmall hpv hpb hct hcf
      obtain ⟨sp5, rS, rC, cRed, hsp5_pc, hsp5_28, hsp5_29, hsp5_30, hsp5_real, _, hsp5_slots, hsp5_ext, hrSB, hrCB⟩ :=
        w6_call_reduce_test_at hs hkp hp n lo values sp4 (pcAt 3674) rfl
          (by dsimp only [sp4]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) (pcAt_even 3674)
          (by simp only [sp4, sp3, sp2, sp1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_setMem]; exact hx10)
          (by simp only [sp4, sp3, sp2, sp1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_setMem]; exact hx28)
          (by simp only [sp4, sp3, sp2, sp1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_setMem]; exact hx29)
          hsmall hlo_pos hlo_n (by simpa only [sp4, getMem_setPC, getMem_setReg] using (hsp3_slots 2 (by decide)).trans hslot2)
          (realizes_of_memory hsp3_real (by simp only [sp4, mem_setPC, mem_setReg_eq])) hps hls
      have hsp5_ctrl : ∀ c ∈ ([CTRL_TMP0, CTRL_TMP1, CTRL_RA_SAVE] : List Nat),
          sp5.getMem (w6CtrlAddr heap c) = sp3.getMem (w6CtrlAddr heap c) := by
        intro c hc
        have hnc : ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), c * 8 ≠ x * 8 := by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hx
          rcases hc with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> decide
        have hc_lt : c * 8 + 8 ≤ W6_EXTRA_BYTES := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> decide
        rw [w6CtrlAddr_eq]; exact (hsp5_ext (c * 8) hc_lt (by omega) hnc).trans (by simp only [sp4, getMem_setPC, getMem_setReg]; rfl)
      have cLdLo := w6_step_ld (regions := regs) (by decide) .x10 .x28 _ (w6_code_localLLL_at cfg 3674 5 rfl (by decide) _ rfl)
        sp5 hsp5_pc (addr := w6CtrlAddr heap CTRL_TMP0) (val := BitVec.ofNat 64 lo)
        (by rw [hsp5_28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
        (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) ((hsp5_ctrl CTRL_TMP0 (by simp)).trans hsp3_lo)
      let sp6 := (sp5.setReg .x10 (BitVec.ofNat 64 lo)).setPC (pcAt 3675)
      have hpot_sr : LLLBounds.loopPotential (st0.sizeReduce lo) = LLLBounds.loopPotential st0 :=
        LLLBounds.phase_potential st0 lo
      refine ⟨sp6, _, _, CellLovasz64.state (CellReductionRow64.phase values n lo) lo,
        (cToR.trans cRed).trans cLdLo, rfl,
        by simp only [sp6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        by simp only [sp6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsp5_28,
        by simp only [sp6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsp5_29,
        by simp only [sp6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsp5_30.trans (by simp only [sp4, sp3, sp2, sp1, getReg_setPC, getReg_setReg_ite, getReg_setMem, reduceCtorEq, ↓reduceIte]),
        realizes_of_memory hsp5_real (by simp only [sp6, mem_setPC, mem_setReg_eq]),
        ⟨⟨st0.sizeReduce lo, CellLovasz64.native_view _ lo _ hpv, hpb, CellPersistent64.lovasz_constants _ lo hpc3,
          ⟨le_rfl, by omega⟩, sizeReduce_prefixSizeReduced st0 hbdry loFin hpre,
          fun _ h1 h2 _ => by omega, by rw [hpot_sr]; simp, fun j => by rw [sizeReduce_D_eq],
          fun j _ => sizeReduce_D_eq st0 lo j, TargetHermite.phase_fullDet st0 lo hbdry.valid,
          fun v => Hex.Internal.LLLState.sizeReduce_memLattice_iff st0 lo v,
          fun bound hb1 hb2 => sizeReduce_blockSubspaceSpan st0 le_rfl (by omega) hb2⟩⟩,
        fun slot hm => by simp only [sp6, getMem_setPC, getMem_setReg]; exact (hsp5_slots slot hm).trans (by simp only [sp4, getMem_setPC, getMem_setReg]; exact hsp3_slots slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega)),
        by simp only [sp6, getMem_setPC, getMem_setReg]; exact (hsp5_ctrl CTRL_RA_SAVE (by simp)).trans hsp3_ra,
        by simp only [sp6, getMem_setPC, getMem_setReg]; exact (hsp5_ctrl CTRL_TMP0 (by simp)).trans hsp3_lo,
        by simp only [sp6, getMem_setPC, getMem_setReg]; exact (hsp5_ctrl CTRL_TMP1 (by simp)).trans hsp3_hi,
        fun off hoff hal hnc => by
          have hnc2 : ∀ x ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES] : List Nat), off ≠ x * 8 := fun x hx => hnc x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp only [changed, List.mem_cons, or_true, true_or])
          simp only [sp6, getMem_setPC, getMem_setReg]
          exact (hsp5_ext off hoff hal hnc2).trans (by simp only [sp4, getMem_setPC, getMem_setReg]; exact hsp3_ext off hoff hal hnc),
        by omega, by omega⟩
  obtain ⟨spMid, mS, mC, valsMid, cMid, hpm_pc, hpm_10, hpm_28, hpm_29, hpm_30, hpm_real, hpm_inv, hpm_slots, hpm_ra, hpm_lo, hpm_hi, hpm_ext, hmSB, hmCB⟩ := hreach3675
  -- `3675..3676`: `x12 = lo + 1; SD CTRL_TMP2, x12` → `3677`!
  have cK0 := w6_step_addi (regions := regs) (by decide) .x12 .x10 _ (w6_code_localLLL_at cfg 3675 6 rfl (by decide) _ rfl)
    spMid hpm_pc (val := BitVec.ofNat 64 (lo + 1)) (by rw [hpm_10, signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add])
  have cK1 := w6_step_sd (regions := regs) (by decide) .x28 .x12 _ (w6_code_localLLL_at cfg 3676 7 rfl (by decide) _ rfl)
    ((spMid.setReg .x12 (BitVec.ofNat 64 (lo + 1))).setPC (pcAt 3676)) rfl
    (addr := w6CtrlAddr heap CTRL_TMP2) (val := BitVec.ofNat 64 (lo + 1))
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hpm_28]; exact w6_ctrl_addr_eq heap CTRL_TMP2 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP2 * 8) (by decide) (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  let spLoop := ((spMid.setReg .x12 (BitVec.ofNat 64 (lo + 1))).setMem (w6CtrlAddr heap CTRL_TMP2) (BitVec.ofNat 64 (lo + 1))).setPC (pcAt 3677)
  have cToLoop : Cps (w6Image cfg) regs spMid spLoop 2 2 :=
    cps_finish (cK0.trans cK1) (by rw [setPC_setMem_comm, setPC_overwrite]) rfl rfl
  obtain ⟨t, lS, lC, vals1, st1, cLoop, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hspan1, h15, h16, hlSB, hlCB⟩ :=
    hloop (2 * 40257423360 + 1024) (lo + 1) 0 valsMid spLoop (by omega) hpm_inv rfl
      (by simp only [spLoop, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hpm_28)
      (by simp only [spLoop, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hpm_29)
      (by
        simp only [spLoop, getMem_setPC]
        rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP2) (by decide) (by decide) hf.2.2.2.1).symm, getMem_setReg]
        exact (hpm_slots 2 (by simp)).trans hslot2)
      (by
        simp only [spLoop, getMem_setPC]
        rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_RA_SAVE) (j := CTRL_TMP2) (by decide) (by decide) (by decide) hf.2.2.2.1), getMem_setReg]
        exact hpm_ra)
      (by
        simp only [spLoop, getMem_setPC]
        rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_TMP0) (j := CTRL_TMP2) (by decide) (by decide) (by decide) hf.2.2.2.1), getMem_setReg]
        exact hpm_lo)
      (by
        simp only [spLoop, getMem_setPC]
        rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_TMP1) (j := CTRL_TMP2) (by decide) (by decide) (by decide) hf.2.2.2.1), getMem_setReg]
        exact hpm_hi)
      (by simp only [spLoop, getMem_setPC]; exact MachineState.getMem_setMem_eq)
      (realizes_of_memory (realizes_setMem_w6Ctrl (realizes_of_memory hpm_real (mem_setReg_eq _ _ _))
        (idx := CTRL_TMP2) (by decide) hf.2.2.2.1) (mem_setPC _ _))
  refine ⟨t, _, _, vals1, st1, ((cPre0.trans cMid).trans cToLoop).trans cLoop, h1, h2, h3,
    h4.trans (by simp only [spLoop, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hpm_30),
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hspan1, ?_, ?_, ?_, ?_⟩
  · intro slot hm
    have hsl : slot < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    refine (h15 slot hm).trans ?_
    simp only [spLoop, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP2) (by decide) hsl hf.2.2.2.1).symm, getMem_setReg]
    exact hpm_slots slot hm
  · intro off hoff hal hnc
    refine (h16 off hoff hal hnc).trans ?_
    simp only [spLoop, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_TMP2 < 64) (hnc CTRL_TMP2 (by simp only [List.mem_cons, or_true, true_or])) hf.2.2.2.1), getMem_setReg]
    exact hpm_ext off hoff hal hnc
  · unfold ExecLocal.localLLLBudget; omega
  · unfold ExecLocal.localLLLBudget; omega

#print axioms blockSubspaceSpan_lift_subblock
#print axioms sizeReduce_blockSubspaceSpan
#print axioms swapStep_blockSubspaceSpan
#print axioms w6_local_lll_span_at

end HermiteSVP.W6.ExecLocalSpan
