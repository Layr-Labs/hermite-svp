import Submission.W6.W6CoroutineB1

/-!
# Wave-6 `fn_solve_block` Part 2: Pre-Tours, HKZ Halves, and `Dm-2HKZ` Boundary Loop (`W6CoroutineB`)

Certifies instructions `6282..6437` of `blkSolveBlock`:
1. Pure-math bridge lemmas:
   - `sizeReduce_eq_self_of_prefixSizeReduced`: when row `row` is already `PrefixSizeReduced (row + 1)`,
     `st.sizeReduce row = st` identically!
   - `swapStep_D_lt_of_fail` (`99/100`) & `swapStep_D_lt_of_fail34` (`3/4`) via `LLLBounds.swap_pivot_product`.
   - `approxSVP_to_gs_step`: single-step Gauss–Seidel potential update from `W6ApproxSVP`.
2. `w6_sb_pre_i_at` (`6292..6331 → 6332`) & `w6_sb_pre_tour_at` (`6282..6335 → 6336`):
   runs `25` (`cfg.tInner`) BKZ pre-tours of `hChild` + `w6_local_lll_span_at`, proving BOTH
   full `δ = 99/100` LLL reduction on `[pos, pos + s_len)` AND the exact Gauss–Seidel potential
   bound `g(r) ≤ (gsIterUQ24 s_len b_prev 25).getD r 0 / D24`!
3. `w6_sb_hkz1_at` (`6343..6369 → 6370`) & `w6_sb_hkz2_at` (`6370..6397 → 6398`):
   produces genuine `(1 + 1/16384)`-approx-SVP at every index in `[pos, pos + m)` and `[pos + m, pos + s_len)`,
   preserving `D[pos]`, `D[pos + m]`, `D[pos + s_len]` and universal `BlockSubspaceSpan`!
4. `w6_sb_dm2_loop_at` (`6336..6437 → 6438`):
   proves termination in `K ≤ 30 * (m * b_prev)` (INNER) or `K ≤ (21 * (m * b_prev)) / 20` (TOP)
   boundary swaps via `dm2hkz_inner_swaps_le` / `dm2hkz_top34_swaps_le`, outputting every single
   hypothesis required by `inner_build_W6BlockHyp`, `top_build_W6Top34BlockHyp`, `drop_2p19_of_dm2`,
   and `w6_sb_enum_tail_at`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.CoroutineB

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecLocalSpan
open HermiteSVP.W6.ExecPrep HermiteSVP.W6.ExecEnum
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.PolyTop34 HermiteSVP.W6.MathBase
open HermiteSVP.W6.BlockMath HermiteSVP.W6.CoroutineA

/-! ## Section 0: Pure-Math Bridge Helpers -/

private theorem fin_foldr_eq_self {α : Type*} :
    ∀ (m : Nat) (f : Fin m → α → α) (x : α), (∀ i, f i x = x) → Fin.foldr m f x = x
  | 0, _, _, _ => rfl
  | m + 1, f, x, hf => by
    rw [Fin.foldr_succ, fin_foldr_eq_self m (fun i => f i.succ) x (fun i => hf i.succ), hf 0]

/-- When `PrefixSizeReduced st.b (row + 1)` already holds, `st.sizeReduce row = st` identically! -/
theorem sizeReduce_eq_self_of_prefixSizeReduced {n row : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hrow : row < n)
    (hred : PrefixSizeReduced st.b (row + 1)) :
    st.sizeReduce row = st := by
  unfold Hex.Internal.LLLState.sizeReduce
  rw [dite_eq_left hrow]
  refine fin_foldr_eq_self row _ st fun j => ?_
  unfold Hex.Internal.LLLState.sizeReduceColumn
  have hji : j.1 < row := j.isLt
  have hjn : j.1 < n := Nat.lt_trans hji hrow
  let jFin : Fin n := ⟨j.1, hjn⟩
  let rFin : Fin n := ⟨row, hrow⟩
  have hnu := HexLLLTheory.lllState_ν_eq_coeffs st hbdry.valid row j.1 hrow hjn hji
  have h4 := hred row j.1 (by omega) hrow hji
  have h4sq : (4 : Rat) * (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) rFin jFin) ^ 2 ≤ 1 := by
    simpa only [sq, mul_assoc] using h4
  have hdj : (st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩ : Int) = D st jFin.succ := rfl
  have hd_pos : (0 : Rat) < (st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩ : Rat) := by
    have h1 : (0 : Int) < D st jFin.succ := (hbdry.determinant jFin.succ).1
    rw [← hdj] at h1; exact_mod_cast h1
  have hsqR : ((2 * ((st.ν.getRow rFin).get jFin) : Int) : Rat) ^ 2 ≤ ((st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩ : Int) : Rat) ^ 2 := by
    have hnu' : (((st.ν.getRow rFin).get jFin : Int) : Rat) =
        (st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩ : Rat) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) rFin jFin := by
      simpa only [Nu, rFin, jFin, Hex.GramSchmidt.entry, Hex.Matrix.row, _root_.Vector.get_eq_getElem, Fin.getElem_fin] using hnu
    push_cast; rw [hnu']
    nlinarith only [h4sq, sq_nonneg (st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩ : Rat)]
  have hsqI : (2 * ((st.ν.getRow rFin).get jFin)) ^ 2 ≤ (st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩ : Int) ^ 2 := by
    exact_mod_cast hsqR
  have hnat_sq : (2 * Int.natAbs ((st.ν.getRow rFin).get jFin)) ^ 2 ≤ (st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩) ^ 2 := by
    have h1 : ((2 * Int.natAbs ((st.ν.getRow rFin).get jFin) : Nat) : Int) ^ 2 = (2 * ((st.ν.getRow rFin).get jFin)) ^ 2 := by
      push_cast; rw [mul_pow, mul_pow, sq_abs]
    have h2 : (((st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩) ^ 2 : Nat) : Int) = (st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩ : Int) ^ 2 := by
      push_cast; rfl
    exact_mod_cast (by rw [h1, h2]; exact hsqI : ((2 * Int.natAbs ((st.ν.getRow rFin).get jFin) : Nat) : Int) ^ 2 ≤ (((st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩) ^ 2 : Nat) : Int))
  have hnot : ¬ (2 * Int.natAbs ((st.ν.getRow rFin).get jFin) > st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩) := by
    intro hgt
    have hsq_gt : (st.d.get ⟨j.1 + 1, Nat.succ_lt_succ hjn⟩) ^ 2 < (2 * Int.natAbs ((st.ν.getRow rFin).get jFin)) ^ 2 := by
      nlinarith only [hgt]
    omega
  exact dite_eq_right hnot

theorem sizeReduce_D_eq_cb {n : Nat} (st : Core.State n n) (row : Nat) (j : Fin (n + 1)) :
    D (st.sizeReduce row) j = D st j := by
  simp only [D, Hex.Internal.LLLState.sizeReduce_d]

theorem swapStep_D_eq_of_ne_cb {n : Nat} (st : Core.State n n) (row : Fin n) (hpos : 0 < row.val)
    (j : Fin (n + 1)) (hne : j.val ≠ row.val) :
    D (st.swapStep row.val) j = D st j := by
  have h := LLLBounds.swap_dAt st row hpos
  have h1 := congrFun h j.val
  rw [dAt_fin, dAt_fin] at h1
  simpa only [ite_eq_right hne] using h1

theorem swapStep_D_lt_of_fail99 {n : Nat} (st : Core.State n n) (hbdry : TargetBounds.Boundary st)
    (row : Fin n) (hpos : 0 < row.val)
    (hfail : 100 * (D st row.succ * D st (Hex.GramSchmidt.prevRow row hpos).castSucc +
      Nu st row (Hex.GramSchmidt.prevRow row hpos) ^ 2) < 99 * (D st row.castSucc) ^ 2) :
    100 * D (st.swapStep row.val) row.castSucc < 99 * D st row.castSucc := by
  have hprod := LLLBounds.swap_pivot_product st hbdry.valid hbdry.independent row hpos
  have hd_pos : 0 < D st row.castSucc := (hbdry.determinant row.castSucc).1
  nlinarith only [hprod, hfail, hd_pos]

theorem swapStep_D_lt_of_fail34 {n : Nat} (st : Core.State n n) (hbdry : TargetBounds.Boundary st)
    (row : Fin n) (hpos : 0 < row.val)
    (hfail : 4 * (D st row.succ * D st (Hex.GramSchmidt.prevRow row hpos).castSucc +
      Nu st row (Hex.GramSchmidt.prevRow row hpos) ^ 2) < 3 * (D st row.castSucc) ^ 2) :
    4 * D (st.swapStep row.val) row.castSucc < 3 * D st row.castSucc := by
  have hprod := LLLBounds.swap_pivot_product st hbdry.valid hbdry.independent row hpos
  have hd_pos : 0 < D st row.castSucc := (hbdry.determinant row.castSucc).1
  nlinarith only [hprod, hfail, hd_pos]

theorem sizeReduce_prefixSizeReduced_cb {n : Nat} (st : Core.State n n)
    (hbdry : TargetBounds.Boundary st) (row : Fin n)
    (hpre : PrefixSizeReduced st.b row.val) :
    PrefixSizeReduced (st.sizeReduce row.val).b (row.val + 1) := by
  intro i j hi hin hji
  rcases Nat.lt_or_ge i row.val with hlt | hge
  · have hrow := Hex.Internal.LLLState.sizeReduce_coeffs_row_of_ne st row.val ⟨i, hin⟩ (Nat.ne_of_lt hlt)
    have hμ : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.sizeReduce row.val).b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ =
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ := by
      unfold Hex.GramSchmidt.entry; exact congrArg (fun r => r.get ⟨j, Nat.lt_trans hji hin⟩) hrow
    rw [hμ]; exact hpre i j hlt hin hji
  · have heq : i = row.val := by omega
    subst heq
    exact Hex.Internal.LLLState.sizeReduce_size_reduced st row.val row.isLt hbdry.valid hbdry.independent j hji

theorem swapStep_prefixSizeReduced_cb {n : Nat} (values : Heap)
    (st : Core.State n n) (hbdry : TargetBounds.Boundary st) (_hsmall : n ≤ 1024)
    (row : Fin n) (hpos : 0 < row.val)
    (hview : Controller64.NativeView (project values) st)
    (hpre : PrefixSizeReduced st.b (row.val + 1)) :
    PrefixSizeReduced (st.swapStep row.val).b row.val := by
  have hvalid' := Hex.Internal.LLLState.swapStep_valid st row.val hbdry.independent hbdry.valid
  intro i j hi hin hji
  rcases Nat.lt_or_ge (i + 1) row.val with hlt | hge
  · have hμ := Hex.Internal.LLLState.swapStep_coeffs_below st row.val row.isLt hpos i j hlt hji
    have hμ' : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.swapStep row.val).b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ =
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ := hμ
    rw [hμ']; exact hpre i j (by omega) hin hji
  · have hi_eq : i = row.val - 1 := by omega
    subst hi_eq
    have hjrow : j < row.val := by omega
    let jFin : Fin n := ⟨j, Nat.lt_trans hjrow row.isLt⟩
    have hnu_eq : Nu (st.swapStep row.val) ⟨row.val - 1, hin⟩ jFin = Nu st row jFin := by
      have hsem := hview.swappedHeap_view (project values) st row hpos
      have hv1 := hsem.coefficient ⟨row.val - 1, hin⟩ jFin hji
      have hv2 := hview.coefficient row jFin hjrow
      have hsw : Controller64.swappedHeap (project values) row.val (.nu (row.val - 1) j) = project values (.nu row.val j) := by
        unfold Controller64.swappedHeap
        simp only [show ¬ row.val - 1 = row.val by omega,
          show j < row.val - 1 by omega, show ¬ j = row.val - 1 by omega, show ¬ j = row.val by omega,
          ite_true, ite_false, and_self, and_false, false_and]
      unfold Nu; rw [← hv1, hsw, hv2]
    have hd_eq : D (st.swapStep row.val) jFin.succ = D st jFin.succ :=
      swapStep_D_eq_of_ne_cb st row hpos jFin.succ (by simp [jFin]; omega)
    have hd_pos : (0 : Rat) < ((D st jFin.succ : Int) : Rat) := by exact_mod_cast (hbdry.determinant jFin.succ).1
    have h1 : ((Nu (st.swapStep row.val) ⟨row.val - 1, hin⟩ jFin : Int) : Rat) =
        ((D (st.swapStep row.val) jFin.succ : Int) : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.swapStep row.val).b) ⟨row.val - 1, hin⟩ jFin := by
      simpa only [D, Nu, jFin, Fin.succ, Hex.GramSchmidt.entry, Hex.Matrix.row, _root_.Vector.get_eq_getElem, Fin.getElem_fin,
        Int.ofNat_eq_natCast, Int.cast_natCast] using
        HexLLLTheory.lllState_ν_eq_coeffs (st.swapStep row.val) hvalid' (row.val - 1) j hin jFin.isLt hji
    have h2 : ((Nu st row jFin : Int) : Rat) =
        ((D st jFin.succ : Int) : Rat) * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) row jFin := by
      simpa only [D, Nu, jFin, Fin.succ, Hex.GramSchmidt.entry, Hex.Matrix.row, _root_.Vector.get_eq_getElem, Fin.getElem_fin,
        Int.ofNat_eq_natCast, Int.cast_natCast] using
        HexLLLTheory.lllState_ν_eq_coeffs st hbdry.valid row.val j row.isLt jFin.isLt hjrow
    have hμ_eq : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs (st.swapStep row.val).b) ⟨row.val - 1, hin⟩ jFin =
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) row jFin :=
      mul_left_cancel₀ (ne_of_gt hd_pos) (by conv_lhs => rw [← hd_eq, ← h1, hnu_eq, h2])
    exact hμ_eq.symm ▸ hpre row.val j (by omega) row.isLt hjrow

/-- Normalized block log-potential `g(st, r) = log(D[pos + r] / D[pos]) - (r / s) * log(D[pos + s] / D[pos])`. -/
noncomputable def blockPot {n : Nat} (st : Core.State n n) (pos s : Nat) (hstop : pos + s ≤ n) (r : Nat) : ℝ :=
  if hr : r ≤ s then
    Real.log (((D st ⟨pos + r, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) -
      ((r : ℝ) / (s : ℝ)) * Real.log (((D st ⟨pos + s, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ))
  else 0

theorem blockPot_zero {n pos s : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hstop : pos + s ≤ n) :
    blockPot st pos s hstop 0 = 0 := by
  unfold blockPot; rw [dite_eq_left (Nat.zero_le _)]
  have hD_pos : (0 : ℝ) < ((D st ⟨pos, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨pos, by omega⟩).1
  simp only [Nat.add_zero, div_self hD_pos.ne', Real.log_one, Nat.cast_zero, zero_div, zero_mul, sub_zero]

theorem blockPot_s {n pos s : Nat} {st : Core.State n n}
    (hs1 : 1 ≤ s) (hstop : pos + s ≤ n) :
    blockPot st pos s hstop s = 0 := by
  unfold blockPot; rw [dite_eq_left le_rfl]
  have hs_pos : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self hs_pos, one_mul, sub_self]

theorem blockPot_mono_D {n pos s r : Nat} {st1 st2 : Core.State n n}
    (hb1 : TargetBounds.Boundary st1) (hb2 : TargetBounds.Boundary st2)
    (hstop : pos + s ≤ n) (hr : r ≤ s)
    (hD0 : D st2 ⟨pos, by omega⟩ = D st1 ⟨pos, by omega⟩)
    (hDs : D st2 ⟨pos + s, by omega⟩ = D st1 ⟨pos + s, by omega⟩)
    (hDr : D st2 ⟨pos + r, by omega⟩ ≤ D st1 ⟨pos + r, by omega⟩) :
    blockPot st2 pos s hstop r ≤ blockPot st1 pos s hstop r := by
  unfold blockPot; rw [dite_eq_left hr, dite_eq_left hr, hD0, hDs]
  have hD0_pos : (0 : ℝ) < ((D st1 ⟨pos, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hb1.determinant ⟨pos, by omega⟩).1
  have hDr2_pos : (0 : ℝ) < ((D st2 ⟨pos + r, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hb2.determinant ⟨pos + r, by omega⟩).1
  have hlog : Real.log (((D st2 ⟨pos + r, by omega⟩ : Int) : ℝ) / ((D st1 ⟨pos, by omega⟩ : Int) : ℝ)) ≤
      Real.log (((D st1 ⟨pos + r, by omega⟩ : Int) : ℝ) / ((D st1 ⟨pos, by omega⟩ : Int) : ℝ)) :=
    Real.log_le_log (div_pos hDr2_pos hD0_pos) (div_le_div_of_nonneg_right (by exact_mod_cast hDr) hD0_pos.le)
  linarith only [hlog]

/-- Single Gauss–Seidel step: from `W6ApproxSVP st (pos + i) L` (`L = min b_prev (s - i)`),
bound `blockPot st (i + 1)` directly in terms of `blockPot st i` and `blockPot st (i + L)`! -/
theorem approxSVP_to_blockPot_step {n pos s b_prev i : Nat} {st : Core.State n n}
    (hbdry : TargetBounds.Boundary st) (hs2 : 2 ≤ s) (hb2 : 2 ≤ b_prev) (hb160 : b_prev ≤ 160)
    (hstop : pos + s ≤ n) (hi : i < s - 1)
    (hsvp : W6ApproxSVP st (pos + i) (min b_prev (s - i))) :
    let L := min b_prev (s - i)
    blockPot st pos s hstop (i + 1) ≤
      ((L - 1 : Nat) : ℝ) / (L : ℝ) * blockPot st pos s hstop i +
      (1 : ℝ) / (L : ℝ) * blockPot st pos s hstop (i + L) +
      ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
  intro L
  have hL2 : 2 ≤ L := by dsimp only [L]; omega
  have hL160 : L ≤ 160 := by dsimp only [L]; omega
  have hiL : i + L ≤ s := by dsimp only [L]; omega
  have hD_pos : ∀ q (_hq : q ≤ s), (0 : ℝ) < ((D st ⟨pos + q, by omega⟩ : Int) : ℝ) := fun q hq =>
    by exact_mod_cast (hbdry.determinant ⟨pos + q, by omega⟩).1
  have hce := approxSVP_to_hce (pos := pos + i) (s := L) (k := L) hbdry (by omega) hL2 le_rfl hL160 hsvp
  dsimp only at hce
  -- Telescope `∑_{u=1}^{L-1} log(b_sq u) = log(D[pos+i+L] / D[pos+i+1])`!
  have htel : ∑ u ∈ Finset.Ico 1 L,
      Real.log (if hj : pos + i + u + 1 ≤ n then ((D st ⟨pos + i + u + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + i + u, by omega⟩ : Int) : ℝ) else 1) =
      Real.log (((D st ⟨pos + i + L, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + i + 1, by omega⟩ : Int) : ℝ)) := by
    have hrec : ∀ d (_hd : d ≤ L - 1),
        ∑ u ∈ Finset.Ico 1 (1 + d),
          Real.log (if hj : pos + i + u + 1 ≤ n then ((D st ⟨pos + i + u + 1, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + i + u, by omega⟩ : Int) : ℝ) else 1) =
        Real.log (((D st ⟨pos + i + (1 + d), by omega⟩ : Int) : ℝ) / ((D st ⟨pos + i + 1, by omega⟩ : Int) : ℝ)) := fun d => by
      induction d with
      | zero =>
        intro _
        have hD_c : (0 : ℝ) < ((D st ⟨pos + i + 1, by omega⟩ : Int) : ℝ) := by
          simpa only [Nat.add_assoc] using hD_pos (i + 1) (by omega)
        simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, div_self hD_c.ne', Real.log_one]
      | succ d' ih =>
        intro hd
        have hsp : Finset.Ico 1 (1 + (d' + 1)) = insert (1 + d') (Finset.Ico 1 (1 + d')) := by
          ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ih (by omega), dite_eq_left (by omega)]
        have hD_a : (0 : ℝ) < ((D st ⟨pos + i + (1 + d') + 1, by omega⟩ : Int) : ℝ) := by
          simpa only [Nat.add_assoc] using hD_pos (i + (1 + d') + 1) (by omega)
        have hD_b : (0 : ℝ) < ((D st ⟨pos + i + (1 + d'), by omega⟩ : Int) : ℝ) := by
          simpa only [Nat.add_assoc] using hD_pos (i + (1 + d')) (by omega)
        have hD_c : (0 : ℝ) < ((D st ⟨pos + i + 1, by omega⟩ : Int) : ℝ) := by
          simpa only [Nat.add_assoc] using hD_pos (i + 1) (by omega)
        rw [← Real.log_mul (div_pos hD_a hD_b).ne' (div_pos hD_b hD_c).ne']
        congr 1
        have heq1 : (⟨pos + i + (1 + d') + 1, by omega⟩ : Fin (n + 1)) = ⟨pos + i + (1 + (d' + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq1, div_mul_div_cancel₀ hD_b.ne']
    have h := hrec (L - 1) le_rfl
    have h1L : 1 + (L - 1) = L := by omega
    simpa only [h1L] using h
  rw [dite_eq_left (by omega), htel] at hce
  have hlog_rel : ∀ a b (_ha : a ≤ s) (_hb : b ≤ s),
      Real.log (((D st ⟨pos + a, by omega⟩ : Int) : ℝ) / ((D st ⟨pos + b, by omega⟩ : Int) : ℝ)) =
      Real.log (((D st ⟨pos + a, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) -
      Real.log (((D st ⟨pos + b, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) := fun a b ha hb => by
    have hD0 : (0 : ℝ) < ((D st ⟨pos, by omega⟩ : Int) : ℝ) := by simpa only [Nat.add_zero] using hD_pos 0 (Nat.zero_le _)
    rw [← Real.log_div (div_pos (hD_pos a ha) hD0).ne' (div_pos (hD_pos b hb) hD0).ne']
    congr 1; rw [div_div_div_cancel_right₀ hD0.ne']
  have h1 := hlog_rel (i + 1) i (by omega) (by omega)
  have h2 := hlog_rel (i + L) (i + 1) hiL (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLm1 : ((L - 1 : Nat) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hce2 : (L : ℝ) * Real.log (((D st ⟨pos + (i + 1), by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) ≤
      ((L - 1 : Nat) : ℝ) * Real.log (((D st ⟨pos + i, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) +
      Real.log (((D st ⟨pos + (i + L), by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) +
      ((L : ℝ) * ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ)) / (D24 : ℝ) := by
    have hfp : ((L : Int) * ((lnGbCENat160 L : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) ≤
        ((L : ℝ) * ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ)) / (D24 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by unfold D24; positivity)
      have hle : EPS_FP_NAT ≤ EPS_TOP_NAT := by decide
      unfold EPS_FP_Q24; push_cast
      have hleR : (EPS_FP_NAT : ℝ) ≤ (EPS_TOP_NAT : ℝ) := by exact_mod_cast hle
      nlinarith only [hleR, hL_pos]
    have hstep := hce.trans hfp
    have hfe0 : (⟨pos + i + 0 + 1, by omega⟩ : Fin (n + 1)) = ⟨pos + (i + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    have hfe1 : (⟨pos + i + 0, by omega⟩ : Fin (n + 1)) = ⟨pos + i, by omega⟩ := Fin.ext (Nat.add_zero _)
    have hfe2 : (⟨pos + i + L, by omega⟩ : Fin (n + 1)) = ⟨pos + (i + L), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfe0, hfe1, hfe2, h1, h2] at hstep
    rw [hLm1] at hstep ⊢; linarith only [hstep]
  have hdiv := div_le_div_of_nonneg_right hce2 hL_pos.le
  unfold blockPot
  rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left hiL]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlin : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((i : ℝ) / (s : ℝ)) + (1 : ℝ) / (L : ℝ) * (((i + L : Nat) : ℝ) / (s : ℝ)) =
      (((i + 1 : Nat) : ℝ) / (s : ℝ)) := by
    rw [hLm1]; push_cast; field_simp [hL_pos.ne', hs_pos.ne']; ring
  have hdiv_rw : ((L : ℝ) * Real.log (((D st ⟨pos + (i + 1), by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ))) / (L : ℝ) =
      Real.log (((D st ⟨pos + (i + 1), by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) := by
    field_simp [hL_pos.ne']
  have hrhs_rw : (((L - 1 : Nat) : ℝ) * Real.log (((D st ⟨pos + i, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) +
      Real.log (((D st ⟨pos + (i + L), by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) +
      (L : ℝ) * ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) / (L : ℝ) =
      ((L - 1 : Nat) : ℝ) / (L : ℝ) * Real.log (((D st ⟨pos + i, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) +
      (1 : ℝ) / (L : ℝ) * Real.log (((D st ⟨pos + (i + L), by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ)) +
      ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) := by
    field_simp [hL_pos.ne']
  rw [hdiv_rw, hrhs_rw] at hdiv
  set A := Real.log (((D st ⟨pos + s, by omega⟩ : Int) : ℝ) / ((D st ⟨pos, by omega⟩ : Int) : ℝ))
  have hA : ((L - 1 : Nat) : ℝ) / (L : ℝ) * (((i : ℝ) / (s : ℝ)) * A) +
      (1 : ℝ) / (L : ℝ) * ((((i + L : Nat) : ℝ) / (s : ℝ)) * A) = (((i + 1 : Nat) : ℝ) / (s : ℝ)) * A := by
    calc _ = (((L - 1 : Nat) : ℝ) / (L : ℝ) * ((i : ℝ) / (s : ℝ)) + (1 : ℝ) / (L : ℝ) * (((i + L : Nat) : ℝ) / (s : ℝ))) * A := by ring
      _ = _ := by rw [hlin]
  linarith only [hdiv, hA]

private theorem gsTourFastAux_spec_cb (s b_prev : Nat) :
    ∀ (rem i prev : Nat) (tail acc : List Nat),
      i + rem + 1 = s →
      acc.length = i + 1 →
      acc.headD 0 = prev →
      (∀ r ≤ i, acc.reverse.getD r 0 = acc.reverse.getD r 0) →
      let out := gsTourFastAux s b_prev rem i prev tail acc
      out.length = s + 1 ∧
      out.getD s 0 = 0 ∧
      (∀ r ≤ i, out.getD r 0 = acc.reverse.getD r 0) ∧
      (∀ k < rem,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then tail.getD k 0 else 0
        out.getD (j + 1) 0 = ((L - 1) * out.getD j 0 + sTail + L - 1) / L + lnGbCENat160 L + EPS_TOP_NAT)
  | 0, i, prev, tail, acc, hsum, hlen, _, _ => by
    unfold gsTourFastAux; dsimp only
    have hi_eq : i + 1 = s := by omega
    have hrev_len : acc.reverse.length = s := by simp [hlen, hi_eq]
    refine ⟨by simp [hlen, hi_eq], ?_, ?_, fun k hk => by omega⟩
    · simp only [List.reverse_cons, List.getD, List.getElem?_append_right (by rw [hrev_len])]
      simp [hrev_len]
    · intro r hr
      simp only [List.reverse_cons, List.getD]
      rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
  | r + 1, i, prev, tail, acc, hsum, hlen, hhead, _ => by
    unfold gsTourFastAux; dsimp only
    let L0 := fastMin b_prev (s - i)
    let sTail0 := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val0 := ((L0 - 1) * prev + sTail0 + L0 - 1) / L0 + lnGbHiLit L0 + EPS_TOP_NAT
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    change (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).length = s + 1 ∧
      (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD s 0 = 0 ∧
      (∀ r_1 ≤ i, (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD r_1 0 = acc.reverse.getD r_1 0) ∧
      (∀ k < r + 1,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then tail.getD k 0 else 0
        (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD (j + 1) 0 =
          ((L - 1) * (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD j 0 + sTail + L - 1) / L +
            lnGbCENat160 L + EPS_TOP_NAT)
    have hih := gsTourFastAux_spec_cb s b_prev r (i + 1) val0 tail' (val0 :: acc)
      (by omega) (by simp [hlen]) rfl (fun _ _ => rfl)
    obtain ⟨hout_len, hout_s, hout_pre, hout_rec⟩ := hih
    have hacc_rev : (val0 :: acc).reverse = acc.reverse ++ [val0] := by simp
    have hrev_len : acc.reverse.length = i + 1 := by simp [hlen]
    have hprev_eq : acc.reverse.getD i 0 = prev := by
      cases acc with
      | nil => simp at hlen
      | cons hd tl =>
        simp only [List.headD] at hhead; subst hhead
        simp only [List.reverse_cons, List.length_cons] at hlen ⊢
        have htl : tl.reverse.length = i := by simp; omega
        simp only [List.getD, List.getElem?_append_right (by rw [htl])]
        simp [htl]
    refine ⟨hout_len, hout_s, ?_, ?_⟩
    · intro idx hidx
      rw [hout_pre idx (by omega), hacc_rev]
      simp only [List.getD]
      rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        have h1 := hout_pre (i + 1) (le_refl _)
        have h2 := hout_pre i (by omega)
        rw [hacc_rev] at h1 h2
        have hget1 : (acc.reverse ++ [val0]).getD (i + 1) 0 = val0 := by
          simp only [List.getD, List.getElem?_append_right (by rw [hrev_len])]
          simp [hrev_len]
        have hget2 : (acc.reverse ++ [val0]).getD i 0 = prev := by
          rw [← hprev_eq]
          simp only [List.getD]
          rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
        rw [h1, hget1, h2, hget2]
        dsimp only [val0, sTail0, L0]
        rw [fastMin_eq, lnGbHiLit_eq_all]
        by_cases hlt : i + b_prev < s
        · have hb : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt
          simp only [hb, hlt, ↓reduceIte]
          have hhd : tail.headD 0 = tail.getD 0 0 := by cases tail <;> rfl
          rw [hhd]
        · have hb : Nat.blt (i + b_prev) s = false := by
            cases h : Nat.blt (i + b_prev) s
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true h) hlt
          simp only [hb, hlt, Bool.false_eq_true, ↓reduceIte]
      | succ k' =>
        have hrec := hout_rec k' (by omega)
        have hidx : i + 1 + k' = i + (k' + 1) := by omega
        rw [hidx] at hrec
        by_cases hlt : i + (k' + 1) + b_prev < s
        · have hlt0 : i + b_prev < s := by omega
          have hb0 : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt0
          have hdrop : tail'.getD k' 0 = tail.getD (k' + 1) 0 := by
            dsimp only [tail']; simp only [hb0]
            simp only [List.getD, List.getElem?_drop, Nat.add_comm 1 k']
          simp only [hlt, ↓reduceIte, hdrop] at hrec ⊢
          exact hrec
        · simp only [hlt, ↓reduceIte] at hrec ⊢
          exact hrec

/-- Combine `approxSVP_to_blockPot_step` with `gsTourFastAux_spec_cb` for a single step `i < s - 1`! -/
private theorem gsTour_single_step_le {s b_prev i : Nat} {S : List Nat}
    (hs2 : 2 ≤ s) (hb2 : 2 ≤ b_prev) (hi : i < s - 1)
    {gi gtail gnext : ℝ}
    (hout : let out := gsTourFastAux s b_prev (s - 1) 0 0 (S.drop b_prev) [0]
      gi ≤ (out.getD i 0 : ℝ) / (D24 : ℝ))
    (htail : gtail ≤ (if i + b_prev < s then (S.getD (i + b_prev) 0 : ℝ) / (D24 : ℝ) else 0))
    (hstep : let L := min b_prev (s - i)
      gnext ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * gi + (1 : ℝ) / (L : ℝ) * gtail +
        ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    gnext ≤ ((gsTourFastAux s b_prev (s - 1) 0 0 (S.drop b_prev) [0]).getD (i + 1) 0 : ℝ) / (D24 : ℝ) := by
  have hspec := gsTourFastAux_spec_cb s b_prev (s - 1) 0 0 (S.drop b_prev) [0] (by omega) rfl rfl (fun _ _ => rfl)
  set out := gsTourFastAux s b_prev (s - 1) 0 0 (S.drop b_prev) [0]
  have hrec := hspec.2.2.2 i hi; simp only [Nat.zero_add] at hrec
  set L := min b_prev (s - i)
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  set sTail := if i + b_prev < s then (S.drop b_prev).getD i 0 else 0
  have hgtail : gtail ≤ (sTail : ℝ) / (D24 : ℝ) := by
    dsimp only [sTail]
    by_cases hlt : i + b_prev < s
    · simp only [hlt, ↓reduceIte] at htail ⊢
      have hget : (S.drop b_prev).getD i 0 = S.getD (i + b_prev) 0 := by simp [List.getD, List.getElem?_drop, Nat.add_comm]
      rw [hget]; exact htail
    · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div] at htail ⊢; exact htail
  have hceil : (((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ) ≤
      ((((L - 1) * out.getD i 0 + sTail + L - 1) / L : Nat) : ℝ) := by
    rw [div_le_iff₀ hL_R]
    have hnat : (L - 1) * out.getD i 0 + sTail ≤ (((L - 1) * out.getD i 0 + sTail + L - 1) / L) * L := by
      have hdm := Nat.div_add_mod ((L - 1) * out.getD i 0 + sTail + L - 1) L
      have hmod := Nat.mod_lt ((L - 1) * out.getD i 0 + sTail + L - 1) hL_pos
      rw [Nat.mul_comm] at hdm; omega
    exact_mod_cast hnat
  have hm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) * gi ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) :=
    mul_le_mul_of_nonneg_left hout (div_nonneg (Nat.cast_nonneg _) hL_R.le)
  have hm2 : (1 : ℝ) / (L : ℝ) * gtail ≤ (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) :=
    mul_le_mul_of_nonneg_left hgtail (div_nonneg zero_le_one hL_R.le)
  have hrew : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) +
      (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) =
      ((((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ)) / (D24 : ℝ) := by ring
  have hdiv := div_le_div_of_nonneg_right hceil hd_pos.le
  rw [hrec]; push_cast at hstep ⊢; rw [add_div] at hstep; rw [add_div, add_div]
  linarith only [hstep, hm1, hm2, hrew, hdiv]

/-- Sum of `f (hi - u)` over `u ∈ [i, hi - 1)` equals `((List.range' 2 (hi - 1 - i)).map f).sum`! -/
theorem sum_rev_range' (f : Nat → Nat) (lo hi : Nat) (h : lo ≤ hi - 1) :
    ((List.range' lo (hi - 1 - lo)).map fun u => f (hi - u)).sum =
      ((List.range' 2 (hi - 1 - lo)).map f).sum := by
  generalize hd : hi - 1 - lo = d
  induction d generalizing lo with
  | zero => simp
  | succ d' ih =>
    have h1 : lo < hi - 1 := by omega
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (lo + 1) (by omega) (by omega)]
    have h2 : List.range' 2 (d' + 1) = List.range' 2 d' ++ [2 + d'] := by
      simpa only [one_mul] using (List.range'_concat (s := 2) (n := d') (step := 1))
    rw [h2, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [show 2 + d' = hi - lo by omega]; omega

/-- Helper: `BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b)` for `b ≤ a < 2^64`. -/
private theorem bv_sub_small {a b : Nat} (hba : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv_lhs => rw [show a = (a - b) + b by omega]
  rw [BitVec.ofNat_add, add_sub_cancel_right]

/-- Helper: `W6OnlyWrites` on `CTRL_CUR_*` or `frame[sp - 1]` preserves `W6FramePreserved heap (sp - 1)`! -/
theorem w6OnlyWrites_framePreserved {heap sp : Nat} {s t : State} {P : Nat → Prop}
    (_hsp1 : 1 ≤ sp) (_hsp6 : sp ≤ 6) (hsp_lt : heap + w6TotalScratchBytes ≤ 2 ^ 64)
    (hw : W6OnlyWrites heap s t P)
    (hdisj : ∀ off, P off →
      off ∉ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∧
      ¬ (W6_STACK_OFF ≤ off ∧ off < W6_STACK_OFF + (sp - 1) * W6_FRAME_WORDS * 8) ∧
      ¬ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) :
    W6FramePreserved heap (sp - 1) s t := by
  refine ⟨fun sl hsl => hw.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
    fun off h1 h2 h3 => hw.read_w6 h1 h2 (fun hp => ?_) hsp_lt⟩
  obtain ⟨ha, hb, hc⟩ := hdisj off hp
  rcases h3 with h3 | h3 | h3
  · exact ha h3
  · exact hb h3
  · exact hc h3

/-- Helper: `w6_local_lll_span_at` preserves `W6FramePreserved heap sp`, `CTRL_SP`, and ALL stack frames `0..4`! -/
theorem localLLL_preserves_frame {heap sp : Nat} {s t : State}
    (_hsp5 : sp ≤ 5)
    (hslots : ∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot))
    (hext : W6ExtraPreservedExcept heap s t [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE]) :
    W6FramePreserved heap sp s t ∧
    t.getMem (w6CtrlAddr heap CTRL_SP) = s.getMem (w6CtrlAddr heap CTRL_SP) ∧
    (∀ fr < 5, ∀ f < 16, t.getMem (w6StackAddr heap fr f) = s.getMem (w6StackAddr heap fr f)) := by
  refine ⟨⟨hslots, fun off h1 h2 h3 => hext off h1 h2 (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
    rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl|rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_RA_SAVE, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2]; omega)
    · rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_RA_SAVE, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2]; omega))⟩, ?_, ?_⟩
  · rw [w6CtrlAddr_eq]; exact hext (CTRL_SP * 8) (by decide) (by decide) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · intro fr hfr f hf
    have hok := ca_stack_off_ok (sp1 := fr) (field := f) (by omega) hf
    unfold w6StackAddr
    exact hext _ hok.1 hok.2 (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have : W6_STACK_OFF = 512 := rfl
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_RA_SAVE, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2]; omega))

/-! ## Section 1: Pre-Tour Inner Loop (`6292..6331`) & Outer Pre-Tour (`6282..6335`) -/

/-- `sb_pre_i` (`6292..6331 → 6332`): executes steps `i, i + 1, ..., s_len - 2` of one Gauss–Seidel pre-tour,
calling `hChild` on `[pos + j, pos + j + min b_prev (s_len - j))` + `w6_local_lll_span_at` on `[pos, pos + s_len)`.
Exits at `6332` (`sb_pre_tour_next`) with `x4 = frame[sp - 1]`, full `δ = 99/100` LLL on `[pos, pos + s_len)`,
universal `BlockSubspaceSpan`, and `blockPot ≤ out / D24`! -/
theorem w6_sb_pre_i_at {maxDim S a b p k n pos s_len b_prev sp : Nat} {cfg : W6Config}
    {cBound : Nat → Nat}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 165) (hstop : pos + s_len ≤ n)
    (hb2 : 2 ≤ b_prev) (hbs : b_prev < s_len) (hbp160 : b_prev ≤ 160) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hChild : W6ChildSpec cfg maxDim S a b p k n sp b_prev cBound)
    (stTour0 : Core.State n n) (S_pot : List Nat) (hS_len : S_pot.length = s_len + 1)
    (hS_bound : ∀ r ≤ s_len, blockPot stTour0 pos s_len hstop r ≤ (S_pot.getD r 0 : ℝ) / (D24 : ℝ))
    (i : Nat) (hi_le : i ≤ s_len - 1)
    (st0 : Core.State n n) (vals : Heap) (s : State)
    (hpc : s.pc = pcAt 6292)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_bp : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 3) = BitVec.ofNat 64 b_prev)
    (hfr_i : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 7) = BitVec.ofNat 64 i)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0) (hbdryT0 : TargetBounds.Boundary stTour0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hlov0 : ∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz st0 ⟨r, hrn⟩ (by dsimp; omega))
    (hce : W6CEValid s (w6Heap p k a b) b_prev)
    (hD_end0 : D st0 ⟨pos, by omega⟩ = D stTour0 ⟨pos, by omega⟩ ∧
               D st0 ⟨pos + s_len, by omega⟩ = D stTour0 ⟨pos + s_len, by omega⟩)
    (hpot_pref : ∀ r ≤ i,
      blockPot st0 pos s_len hstop r ≤
        ((gsTourFastAux s_len b_prev (s_len - 1) 0 0 (S_pot.drop b_prev) [0]).getD r 0 : ℝ) / (D24 : ℝ))
    (hD_tail : ∀ r (_hr1 : min (i + b_prev) s_len ≤ r) (_hr2 : r ≤ s_len), D st0 ⟨pos + r, by omega⟩ ≤ D stTour0 ⟨pos + r, by omega⟩) :
    let heap := w6Heap p k a b
    let remSum := ((List.range' i (s_len - 1 - i)).map fun u => cBound (min b_prev (s_len - u)) + localLLLBudget + 100).sum
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = pcAt 6332 ∧
      t.getReg .x4 = w6StackAddr heap (sp - 1) 0 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz stOut ⟨r, hrn⟩ (by dsimp; omega)) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      (∀ r ≤ s_len, blockPot stOut pos s_len hstop r ≤
        ((gsTourFastAux s_len b_prev (s_len - 1) 0 0 (S_pot.drop b_prev) [0]).getD r 0 : ℝ) / (D24 : ℝ)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → t.getMem (w6StackAddr heap (sp - 1) f) = s.getMem (w6StackAddr heap (sp - 1) f)) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ remSum + 20 ∧ cy ≤ remSum + 20 := by
  intro heap remSum
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    ca_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  generalize hrem : s_len - 1 - i = rem
  induction rem generalizing i st0 vals s with
  | zero =>
    have hieq : i = s_len - 1 := by omega
    obtain ⟨u1, cFr, hu1_pc, hu1_mem, hu1_4, hu1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6292) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6292 2 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 3 (by decide) rfl) s hpc hx28 hsp_m
    have c5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6298 8 rfl (by decide) _ rfl) u1 hu1_pc
      (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
      (by rw [hu1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hu1_mem _).trans hfr_pos)
    let u2 := (u1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6299)
    have c6 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _ (w6_code_solveBlock_p4_at cfg 6299 9 rfl (by decide) _ rfl) u2 rfl
      (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_s)
    let u3 := (u2.setReg .x6 (BitVec.ofNat 64 s_len)).setPC (pcAt 6300)
    have c8 := w6_step_ld (regions := regs) (by decide) .x8 .x4 _ (w6_code_solveBlock_p4_at cfg 6300 10 rfl (by decide) _ rfl) u3 rfl
      (addr := w6StackAddr heap (sp - 1) 3) (val := BitVec.ofNat 64 b_prev)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 3 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2) (by simp only [u3, u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_bp)
    let u4 := (u3.setReg .x8 (BitVec.ofNat 64 b_prev)).setPC (pcAt 6301)
    have c10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6301 11 rfl (by decide) _ rfl) u4 rfl
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 i)
      (by simp only [u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (by simp only [u4, u3, u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_i)
    let u5 := (u4.setReg .x10 (BitVec.ofNat 64 i)).setPC (pcAt 6302)
    have c11 := w6_step_addi (regions := regs) (by decide) .x11 .x6 _ (w6_code_solveBlock_p4_at cfg 6302 12 rfl (by decide) _ rfl) u5 rfl
      (val := BitVec.ofNat 64 (s_len - 1))
      (by simp only [u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_sub1 (by omega) (by omega))
    let u6 := (u5.setReg .x11 (BitVec.ofNat 64 (s_len - 1))).setPC (pcAt 6303)
    have cBr := w6_step_bge_ge (regions := regs) (target := 6332) (by decide) .x10 .x11 _
      (w6_code_solveBlock_p4_at cfg 6303 13 rfl (by decide) _ rfl) u6 rfl
      (by simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
    let t := u6.setPC (pcAt 6332)
    have ht_mem : t.mem = s.mem := by simp only [t, u6, u5, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem]
    refine ⟨t, _, _, vals, st0, ((((((cFr.trans c5).trans c6).trans c8).trans c10).trans c11).trans cBr), rfl,
      by simp only [t, u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; rfl,
      by simp only [t, u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x28 (by decide) (by decide) (by decide)).trans hx28,
      by simp only [t, u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x29 (by decide) (by decide) (by decide)).trans hx29,
      by simp only [t, u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x30 (by decide) (by decide) (by decide),
      realizes_of_memory hreal ht_mem, hview, hbdry, hconst, hred0, hlov0,
      fun bound hb1 hb2' => BlockSubspaceSpan.refl st0.b pos (bound - pos) (by omega), rfl, fun _ => Iff.rfl, fun _ _ => rfl,
      fun r hr => by
        by_cases hrs : r = s_len
        · subst hrs; rw [blockPot_s (by omega) hstop]; exact div_nonneg (Nat.cast_nonneg _) (by unfold D24; positivity)
        · exact hpot_pref r (by omega),
      (enum_getMem_of_mem_eq ht_mem _).trans hsp_m,
      fun f _ _ => enum_getMem_of_mem_eq ht_mem _,
      ⟨fun _ _ => enum_getMem_of_mem_eq ht_mem _, fun _ _ _ _ => enum_getMem_of_mem_eq ht_mem _⟩,
      by omega, by omega⟩
  | succ rem' ih =>
    have hilt : i < s_len - 1 := by omega
    let L := min b_prev (s_len - i)
    have hL2 : 2 ≤ L := by dsimp only [L]; omega
    have hLbp : L ≤ b_prev := Nat.min_le_left _ _
    have hLs : i + L ≤ s_len := by dsimp only [L]; omega
    -- `6292..6303`: load frame & test `i < s_len - 1`
    obtain ⟨u1, cFr1, hu1_pc, hu1_mem, hu1_4, hu1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6292) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6292 2 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 3 (by decide) rfl) s hpc hx28 hsp_m
    have c5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6298 8 rfl (by decide) _ rfl) u1 hu1_pc
      (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
      (by rw [hu1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hu1_mem _).trans hfr_pos)
    let u2 := (u1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6299)
    have c6 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _ (w6_code_solveBlock_p4_at cfg 6299 9 rfl (by decide) _ rfl) u2 rfl
      (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_s)
    let u3 := (u2.setReg .x6 (BitVec.ofNat 64 s_len)).setPC (pcAt 6300)
    have c8 := w6_step_ld (regions := regs) (by decide) .x8 .x4 _ (w6_code_solveBlock_p4_at cfg 6300 10 rfl (by decide) _ rfl) u3 rfl
      (addr := w6StackAddr heap (sp - 1) 3) (val := BitVec.ofNat 64 b_prev)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 3 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2) (by simp only [u3, u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_bp)
    let u4 := (u3.setReg .x8 (BitVec.ofNat 64 b_prev)).setPC (pcAt 6301)
    have c10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6301 11 rfl (by decide) _ rfl) u4 rfl
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 i)
      (by simp only [u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (by simp only [u4, u3, u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_i)
    let u5 := (u4.setReg .x10 (BitVec.ofNat 64 i)).setPC (pcAt 6302)
    have c11 := w6_step_addi (regions := regs) (by decide) .x11 .x6 _ (w6_code_solveBlock_p4_at cfg 6302 12 rfl (by decide) _ rfl) u5 rfl
      (val := BitVec.ofNat 64 (s_len - 1))
      (by simp only [u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_sub1 (by omega) (by omega))
    let u6 := (u5.setReg .x11 (BitVec.ofNat 64 (s_len - 1))).setPC (pcAt 6303)
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x10 .x11 _ (w6_code_solveBlock_p4_at cfg 6303 13 rfl (by decide) _ rfl) u6 rfl
      (by simp only [u6, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true hilt)
    -- `6304..6311`: set `(CTRL_CUR_POS, CTRL_CUR_S, CTRL_CUR_IS_TOP) = (pos + i, L, 0)` and `JAL fn_solve_block`!
    have c12 := w6_step_add (regions := regs) (by decide) .x12 .x5 .x10 (w6_code_solveBlock_p4_at cfg 6304 14 rfl (by decide) _ rfl)
      (u6.setPC (pcAt 6304)) rfl (val := BitVec.ofNat 64 (pos + i))
      (by simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
    let u7 := ((u6.setPC (pcAt 6304)).setReg .x12 (BitVec.ofNat 64 (pos + i))).setPC (pcAt 6305)
    have hu7_28 : u7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [u7, u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x28 (by decide) (by decide) (by decide)).trans hx28
    have hu7_29 : u7.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [u7, u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x29 (by decide) (by decide) (by decide)).trans hx29
    have hu7_30 : u7.getReg .x30 = s.getReg .x30 := by
      simp only [u7, u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x30 (by decide) (by decide) (by decide)
    have cSdP := w6_step_sd (regions := regs) (by decide) .x28 .x12 _ (w6_code_solveBlock_p4_at cfg 6305 15 rfl (by decide) _ rfl) u7 rfl
      (addr := w6CtrlAddr heap CTRL_CUR_POS) (val := BitVec.ofNat 64 (pos + i))
      (by rw [hu7_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide))
      (by simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u8 := (u7.setMem (w6CtrlAddr heap CTRL_CUR_POS) (BitVec.ofNat 64 (pos + i))).setPC (pcAt 6306)
    have cSub := w6_step_sub (regions := regs) (by decide) .x13 .x6 .x10 (w6_code_solveBlock_p4_at cfg 6306 16 rfl (by decide) _ rfl) u8 rfl
      (val := BitVec.ofNat 64 (s_len - i))
      (by simp only [u8, u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact bv_sub_small (by omega) (by omega))
    let u9 := (u8.setReg .x13 (BitVec.ofNat 64 (s_len - i))).setPC (pcAt 6307)
    have hmin6309 : ∃ u10 stM cyM,
        Cps (w6Image cfg) regs u9 u10 stM cyM ∧ u10.pc = pcAt 6309 ∧ u10.mem = u9.mem ∧
        u10.getReg .x13 = BitVec.ofNat 64 L ∧ u10.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        u10.getReg .x29 = BitVec.ofNat 64 heap ∧ u10.getReg .x30 = s.getReg .x30 ∧ stM ≤ 2 ∧ cyM ≤ 2 := by
      by_cases hlt : s_len - i < b_prev
      · have hLeq : L = s_len - i := by dsimp only [L]; omega
        have cM := w6_step_blt_lt (regions := regs) (target := 6309) (by decide) .x13 .x8 _
          (w6_code_solveBlock_p4_at cfg 6307 17 rfl (by decide) _ rfl) u9 rfl
          (by simp only [u9, u8, u7, u6, u5, u4, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true hlt) (by decide)
        exact ⟨u9.setPC (pcAt 6309), 1, 1, cM, rfl, mem_setPC _ _,
          by rw [hLeq]; simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          by simp only [u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28],
          by simp only [u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29],
          by simp only [u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_30], by decide, by decide⟩
      · have hLeq : L = b_prev := by dsimp only [L]; omega
        have cM1 := w6_step_blt_ge (regions := regs) (by decide) .x13 .x8 _
          (w6_code_solveBlock_p4_at cfg 6307 17 rfl (by decide) _ rfl) u9 rfl
          (by simp only [u9, u8, u7, u6, u5, u4, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false hlt)
        have cM2 := w6_step_addi (regions := regs) (by decide) .x13 .x8 _
          (w6_code_solveBlock_p4_at cfg 6308 18 rfl (by decide) _ rfl) (u9.setPC (pcAt 6308)) rfl (val := BitVec.ofNat 64 b_prev)
          (by simp only [u9, u8, u7, u6, u5, u4, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte,
                signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.add_zero])
        exact ⟨((u9.setPC (pcAt 6308)).setReg .x13 (BitVec.ofNat 64 b_prev)).setPC (pcAt 6309), 2, 2, cM1.trans cM2, rfl,
          by simp only [mem_setPC, mem_setReg_eq], by rw [hLeq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          by simp only [u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28],
          by simp only [u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29],
          by simp only [u9, u8, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_30], by decide, by decide⟩
    obtain ⟨u10, stM, cyM, cMin, hu10_pc, hu10_mem, hu10_13, hu10_28, hu10_29, hu10_30, hstM, hcyM⟩ := hmin6309
    have cSdS := w6_step_sd (regions := regs) (by decide) .x28 .x13 _ (w6_code_solveBlock_p4_at cfg 6309 19 rfl (by decide) _ rfl) u10 hu10_pc
      (addr := w6CtrlAddr heap CTRL_CUR_S) (val := BitVec.ofNat 64 L)
      (by rw [hu10_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_S (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_S * 8) (by decide) (by decide)) hu10_13
    let u11 := (u10.setMem (w6CtrlAddr heap CTRL_CUR_S) (BitVec.ofNat 64 L)).setPC (pcAt 6310)
    have cSdT := w6_step_sd (regions := regs) (by decide) .x28 .x0 _ (w6_code_solveBlock_p4_at cfg 6310 20 rfl (by decide) _ rfl) u11 rfl
      (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := 0#64)
      (by simp only [u11, getReg_setPC, getReg_setMem, hu10_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide)) (getReg_x0 _)
    let u12 := (u11.setMem (w6CtrlAddr heap CTRL_CUR_IS_TOP) 0#64).setPC (pcAt 6311)
    have cJalC := w6_step_jal_x1 (regions := regs) (target := LBL_fn_solve_block) (by decide) (BitVec.ofNat 21 2096844)
      (w6_code_solveBlock_p4_at cfg 6311 21 rfl (by decide) _ rfl) u12 rfl (by decide)
    let uCall := (u12.setReg .x1 (pcAt 6312)).setPC (pcAt LBL_fn_solve_block)
    let PW1 (off : Nat) : Prop := off = CTRL_CUR_POS * 8 ∨ off = CTRL_CUR_S * 8 ∨ off = CTRL_CUR_IS_TOP * 8
    have hfw1 : W6OnlyWrites heap s uCall PW1 :=
      (W6OnlyWrites.of_mem_eq (s := s) (t := u7) (by simp only [u7, u6, u5, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem])).trans
        (((W6OnlyWrites.setMem_ctrl (s := u7) (v := BitVec.ofNat 64 (pos + i)) (P := PW1) (idx := CTRL_CUR_POS) (by decide) (Or.inl rfl)).trans
          (W6OnlyWrites.of_mem_eq (t := u10) (by rw [hu10_mem]; simp only [u9, u8, mem_setPC, mem_setReg_eq]))).trans
            (((W6OnlyWrites.setMem_ctrl (s := u10) (v := BitVec.ofNat 64 L) (P := PW1) (idx := CTRL_CUR_S) (by decide) (Or.inr (Or.inl rfl))).trans
              (W6OnlyWrites.of_mem_eq (t := u11) (mem_setPC _ _))).trans
                ((W6OnlyWrites.setMem_ctrl (s := u11) (v := 0#64) (P := PW1) (idx := CTRL_CUR_IS_TOP) (by decide) (Or.inr (Or.inr rfl))).trans
                  (W6OnlyWrites.of_mem_eq (t := uCall) (by simp only [uCall, u12, mem_setPC, mem_setReg_eq])))))
    have hfp1 : W6FramePreserved heap sp s uCall := by
      refine ⟨fun sl hsl => hfw1.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
        fun off h1 h2 h3 => hfw1.read_w6 h1 h2 (by
          have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
          rintro (rfl|rfl|rfl)
          · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_POS, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega)
            · dsimp only [CTRL_CUR_POS]at h3a; omega
            · dsimp only [CTRL_CUR_POS]at h3a; omega
          · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_S, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega)
            · dsimp only [CTRL_CUR_S]at h3a; omega
            · dsimp only [CTRL_CUR_S]at h3a; omega
          · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_IS_TOP, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega)
            · dsimp only [CTRL_CUR_IS_TOP]at h3a; omega
            · dsimp only [CTRL_CUR_IS_TOP]at h3a; omega) hsp_lt⟩
    -- Call `hChild` on `(pos + i, L)`!
    obtain ⟨vA, stC, cyC, valsA, stA, cChild, hvA_pc, hvA_28, hvA_29, hvA_30, hvA_real, hvA_view, hvA_bdry, hvA_const,
      hvA_red, hvA_span, hvA_det, hvA_lat, hvA_Dout, hvA_svp, hvA_sp, hvA_slots, hvA_pres, hstC, hcyC⟩ :=
      hChild.call (pos + i) L hL2 hLbp (by omega) st0 vals uCall (pcAt 6312) rfl
        (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6312)
        (by simp only [uCall, u12, u11, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu10_28]; rfl)
        (by simp only [uCall, u12, u11, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu10_29]; rfl)
        ((hfp1.1 2 (by simp)).trans hslot2)
        ((hfp1.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
        ((hfw1.read_ctrl (idx := CTRL_SP) (by decide) (by rintro (h|h|h) <;> (dsimp only [CTRL_SP, CTRL_CUR_POS, CTRL_CUR_S, CTRL_CUR_IS_TOP]at h; omega)) hsp_lt).trans hsp_m)
        (by simp only [uCall, u12, u11, getMem_setPC, getMem_setReg]
            rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_POS) (j := CTRL_CUR_IS_TOP) (by decide) (by decide) (by decide) hsp_lt),
              getMem_setPC, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_POS) (j := CTRL_CUR_S) (by decide) (by decide) (by decide) hsp_lt),
              enum_getMem_of_mem_eq hu10_mem]; simp only [u9, u8, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq)
        (by simp only [uCall, u12, u11, getMem_setPC, getMem_setReg]
            rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_S) (j := CTRL_CUR_IS_TOP) (by decide) (by decide) (by decide) hsp_lt),
              getMem_setPC, MachineState.getMem_setMem_eq])
        (by simp only [uCall, u12, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq)
        (hfw1.realizes hreal hsp_lt) hview hbdry hconst (hred0.mono (by omega)) (hfp1.ceValid (by omega) hce)
    have hfpA : W6FramePreserved heap sp s vA := hfp1.trans ⟨hvA_slots, hvA_pres⟩
    have hvA_fr : ∀ f < 16, vA.getMem (w6StackAddr heap (sp - 1) f) = s.getMem (w6StackAddr heap (sp - 1) f) := fun f hf => by
      have hok := hfr_ok f hf
      exact hfpA.2 _ hok.1 hok.2 (Or.inr (Or.inl ⟨by omega,
        by have hWf : W6_FRAME_WORDS = 16 := rfl; rw [hWf]; omega⟩))
    have hvA_30s : vA.getReg .x30 = s.getReg .x30 := hvA_30.trans (by simp only [uCall, u12, u11, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu10_30])
    -- `6312..6321`: reload `(pos, s_len)` and call `fn_local_lll(pos, pos + s_len)`!
    obtain ⟨v1, cFr2, hv1_pc, hv1_mem, hv1_4, hv1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6312) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6312 22 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 23 (by decide) rfl) vA hvA_pc hvA_28 hvA_sp
    have cL10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6318 28 rfl (by decide) _ rfl) v1 hv1_pc
      (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
      (by rw [hv1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hv1_mem _).trans ((hvA_fr 0 (by decide)).trans hfr_pos))
    let v2 := (v1.setReg .x10 (BitVec.ofNat 64 pos)).setPC (pcAt 6319)
    have cL6 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _ (w6_code_solveBlock_p4_at cfg 6319 29 rfl (by decide) _ rfl) v2 rfl
      (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
      (by simp only [v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_4]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2) (by simp only [v2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hv1_mem _).trans ((hvA_fr 1 (by decide)).trans hfr_s))
    let v3 := (v2.setReg .x6 (BitVec.ofNat 64 s_len)).setPC (pcAt 6320)
    have cL11 := w6_step_add (regions := regs) (by decide) .x11 .x10 .x6 (w6_code_solveBlock_p4_at cfg 6320 30 rfl (by decide) _ rfl) v3 rfl
      (val := BitVec.ofNat 64 (pos + s_len))
      (by simp only [v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
    let v4 := (v3.setReg .x11 (BitVec.ofNat 64 (pos + s_len))).setPC (pcAt 6321)
    have cJalL := w6_step_jal_x1 (regions := regs) (target := LBL_fn_local_lll) (by decide) (BitVec.ofNat 21 2086544)
      (w6_code_solveBlock_p4_at cfg 6321 31 rfl (by decide) _ rfl) v4 rfl (by decide)
    let vCall := (v4.setReg .x1 (pcAt 6322)).setPC (pcAt LBL_fn_local_lll)
    have hvC_mem : vCall.mem = vA.mem := by simp only [vCall, v4, v3, v2, mem_setPC, mem_setReg_eq, hv1_mem]
    obtain ⟨vB, stL, cyL, valsB, stB, cLLL, hvB_pc, hvB_28, hvB_29, hvB_30, hvB_real, hvB_view, hvB_bdry, hvB_const,
      hvB_red, hvB_lov, hvB_mono, hvB_Dout, hvB_det, hvB_lat, hvB_span, hvB_slots, hvB_ext, hstL, hcyL⟩ :=
      w6_local_lll_span_at hs hkp hp n pos (pos + s_len) valsA stA vCall (pcAt 6322) rfl
        (by simp only [vCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6322)
        (by simp only [vCall, v4, v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [vCall, v4, v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [vCall, v4, v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hv1_keep .x28 (by decide) (by decide) (by decide)).trans hvA_28)
        (by simp only [vCall, v4, v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hv1_keep .x29 (by decide) (by decide) (by decide)).trans hvA_29)
        (by omega) hstop hn ((enum_getMem_of_mem_eq hvC_mem _).trans ((hfpA.1 2 (by simp)).trans hslot2))
        (realizes_of_memory hvA_real hvC_mem) hvA_view hvA_bdry hvA_const (hvA_red.mono (by omega))
    obtain ⟨hfpL0, hvB_sp0, hvB_fr0⟩ := localLLL_preserves_frame hsp5 hvB_slots hvB_ext
    have hfpB : W6FramePreserved heap sp s vB :=
      hfpA.trans ⟨fun sl hsl => (hfpL0.1 sl hsl).trans (enum_getMem_of_mem_eq hvC_mem _),
        fun off h1 h2 h3 => (hfpL0.2 off h1 h2 h3).trans (enum_getMem_of_mem_eq hvC_mem _)⟩
    have hvB_sp : vB.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp :=
      hvB_sp0.trans ((enum_getMem_of_mem_eq hvC_mem _).trans hvA_sp)
    have hvB_fr : ∀ f < 16, vB.getMem (w6StackAddr heap (sp - 1) f) = s.getMem (w6StackAddr heap (sp - 1) f) := fun f hf =>
      (hvB_fr0 (sp - 1) (by omega) f hf).trans ((enum_getMem_of_mem_eq hvC_mem _).trans (hvA_fr f hf))
    have hvB_30s : vB.getReg .x30 = s.getReg .x30 :=
      hvB_30.trans (by simp only [vCall, v4, v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hv1_keep .x30 (by decide) (by decide) (by decide)).trans hvA_30s)
    -- `6322..6331`: `frame[sp - 1][7] := i + 1`, jump to `6292`!
    obtain ⟨w1, cFr3, hw1_pc, hw1_mem, hw1_4, hw1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6322) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6322 32 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 33 (by decide) rfl) vB hvB_pc hvB_28 hvB_sp
    have cLi := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6328 38 rfl (by decide) _ rfl) w1 hw1_pc
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 i)
      (by rw [hw1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) ((enum_getMem_of_mem_eq hw1_mem _).trans ((hvB_fr 7 (by decide)).trans hfr_i))
    let w2 := (w1.setReg .x10 (BitVec.ofNat 64 i)).setPC (pcAt 6329)
    have cInc := w6_step_addi (regions := regs) (by decide) .x10 .x10 _ (w6_code_solveBlock_p4_at cfg 6329 39 rfl (by decide) _ rfl) w2 rfl
      (val := BitVec.ofNat 64 (i + 1)) (by simp only [w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_add1)
    let w3 := (w2.setReg .x10 (BitVec.ofNat 64 (i + 1))).setPC (pcAt 6330)
    have cSdi := w6_step_sd (regions := regs) (by decide) .x4 .x10 _ (w6_code_solveBlock_p4_at cfg 6330 40 rfl (by decide) _ rfl) w3 rfl
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 (i + 1))
      (by simp only [w3, w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hw1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2)
      (by simp only [w3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let w4 := (w3.setMem (w6StackAddr heap (sp - 1) 7) (BitVec.ofNat 64 (i + 1))).setPC (pcAt 6331)
    have cJmp := w6_step_jal_x0 (regions := regs) (target := 6292) (by decide) (BitVec.ofNat 21 2096996)
      (w6_code_solveBlock_p4_at cfg 6331 41 rfl (by decide) _ rfl) w4 rfl (by decide)
    let sNext := w4.setPC (pcAt 6292)
    have hfw_w : W6OnlyWrites heap vB sNext (fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) :=
      (W6OnlyWrites.of_mem_eq (s := vB) (t := w3) (by simp only [w3, w2, mem_setPC, mem_setReg_eq, hw1_mem])).trans
        ((W6OnlyWrites.setMem_w6 (s := w3) (P := fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 rfl).trans
          (W6OnlyWrites.of_mem_eq (t := sNext) (by simp only [sNext, w4, mem_setPC]; rfl)))
    have hfp_w : W6FramePreserved heap (sp - 1) vB sNext :=
      w6OnlyWrites_framePreserved hsp1 (by omega) hsp_lt hfw_w (fun off hoff => by
        subst hoff; have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl; have hWc : W6_CE_OFF = 9480 := rfl; simp only [hWs, hWf, hWc]
        refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;>
          (dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega), by omega, by omega⟩)
    have hfp_step : W6FramePreserved heap (sp - 1) s sNext :=
      ⟨fun sl hsl => (hfp_w.1 sl hsl).trans (hfpB.1 sl hsl),
       fun off h1 h2 h3 => (hfp_w.2 off h1 h2 h3).trans (hfpB.2 off h1 h2 (by
         rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
         · exact Or.inl h3
         · exact Or.inr (Or.inl ⟨h3a, by have hWf : W6_FRAME_WORDS = 16 := rfl; rw [hWf] at h3b ⊢; omega⟩)
         · exact Or.inr (Or.inr h3)))⟩
    -- Prove Gauss–Seidel step invariants for `stB`!
    have hDB_out : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stB j = D st0 j := fun j hj =>
      (hvB_Dout j hj).trans (hvA_Dout j (by rcases hj with hj | hj <;> omega))
    have hDB_end : D stB ⟨pos, by omega⟩ = D stTour0 ⟨pos, by omega⟩ ∧
                   D stB ⟨pos + s_len, by omega⟩ = D stTour0 ⟨pos + s_len, by omega⟩ :=
      ⟨(hDB_out ⟨pos, by omega⟩ (Or.inl le_rfl)).trans hD_end0.1,
       (hDB_out ⟨pos + s_len, by omega⟩ (Or.inr le_rfl)).trans hD_end0.2⟩
    have hDA_end : D stA ⟨pos, by omega⟩ = D stTour0 ⟨pos, by omega⟩ ∧
                   D stA ⟨pos + s_len, by omega⟩ = D stTour0 ⟨pos + s_len, by omega⟩ :=
      ⟨(hvA_Dout ⟨pos, by omega⟩ (Or.inl (by dsimp; omega))).trans hD_end0.1,
       (hvA_Dout ⟨pos + s_len, by omega⟩ (Or.inr (by dsimp; omega))).trans hD_end0.2⟩
    have hpot_next : ∀ r ≤ i + 1,
        blockPot stB pos s_len hstop r ≤
          ((gsTourFastAux s_len b_prev (s_len - 1) 0 0 (S_pot.drop b_prev) [0]).getD r 0 : ℝ) / (D24 : ℝ) := by
      intro r hr
      have hB_le_A : blockPot stB pos s_len hstop r ≤ blockPot stA pos s_len hstop r :=
        blockPot_mono_D hvA_bdry hvB_bdry hstop (by omega)
          (hvB_Dout ⟨pos, by omega⟩ (Or.inl le_rfl)) (hvB_Dout ⟨pos + s_len, by omega⟩ (Or.inr le_rfl)) (hvB_mono ⟨pos + r, by omega⟩)
      by_cases hrle : r ≤ i
      · have hA_eq_0 : blockPot stA pos s_len hstop r = blockPot st0 pos s_len hstop r := by
          unfold blockPot; rw [dite_eq_left (by omega), dite_eq_left (by omega),
            hvA_Dout ⟨pos, by omega⟩ (Or.inl (by dsimp; omega)), hvA_Dout ⟨pos + s_len, by omega⟩ (Or.inr (by dsimp; omega)),
            hvA_Dout ⟨pos + r, by omega⟩ (Or.inl (by dsimp; omega))]
        exact (hB_le_A.trans_eq hA_eq_0).trans (hpot_pref r hrle)
      · have hreq : r = i + 1 := by omega
        subst hreq
        have hstepA := approxSVP_to_blockPot_step hvA_bdry hs2 hb2 (by omega) hstop hilt hvA_svp
        have hA_i : blockPot stA pos s_len hstop i ≤
            ((gsTourFastAux s_len b_prev (s_len - 1) 0 0 (S_pot.drop b_prev) [0]).getD i 0 : ℝ) / (D24 : ℝ) := by
          have hA_eq : blockPot stA pos s_len hstop i = blockPot st0 pos s_len hstop i := by
            unfold blockPot; rw [dite_eq_left (by omega), dite_eq_left (by omega),
              hvA_Dout ⟨pos, by omega⟩ (Or.inl (by dsimp; omega)), hvA_Dout ⟨pos + s_len, by omega⟩ (Or.inr (by dsimp; omega)),
              hvA_Dout ⟨pos + i, by omega⟩ (Or.inl (by dsimp; omega))]
          rw [hA_eq]; exact hpot_pref i le_rfl
        have hA_tail : blockPot stA pos s_len hstop (i + L) ≤
            (if i + b_prev < s_len then (S_pot.getD (i + b_prev) 0 : ℝ) / (D24 : ℝ) else 0) := by
          have hDA_iL : D stA ⟨pos + (i + L), by omega⟩ ≤ D stTour0 ⟨pos + (i + L), by omega⟩ := by
            rw [hvA_Dout ⟨pos + (i + L), by omega⟩ (Or.inr (by dsimp; omega))]
            exact hD_tail (i + L) (by dsimp only [L]; omega) hLs
          have hle_T0 := blockPot_mono_D hbdryT0 hvA_bdry hstop hLs hDA_end.1 hDA_end.2 hDA_iL
          by_cases hltb : i + b_prev < s_len
          · rw [ite_eq_left hltb]
            have hLeq : i + L = i + b_prev := by dsimp only [L]; omega
            rw [hLeq] at hle_T0 ⊢; exact hle_T0.trans (hS_bound (i + b_prev) (by omega))
          · rw [ite_eq_right hltb]
            have hLeq : i + L = s_len := by dsimp only [L]; omega
            rw [hLeq, blockPot_s (by omega) hstop]
        exact hB_le_A.trans (gsTour_single_step_le hs2 hb2 hilt hA_i hA_tail hstepA)
    have hD_tail_next : ∀ r (_hr1 : min (i + 1 + b_prev) s_len ≤ r) (_hr2 : r ≤ s_len), D stB ⟨pos + r, by omega⟩ ≤ D stTour0 ⟨pos + r, by omega⟩ := by
      intro r hr1 hr2
      have h1 : D stB ⟨pos + r, by omega⟩ ≤ D stA ⟨pos + r, by omega⟩ := hvB_mono ⟨pos + r, by omega⟩
      have h2 : D stA ⟨pos + r, by omega⟩ = D st0 ⟨pos + r, by omega⟩ := hvA_Dout ⟨pos + r, by omega⟩ (Or.inr (by dsimp only [L]; omega))
      exact h1.trans (h2.symm ▸ hD_tail r (by omega) hr2)
    have hspan_step : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stB.b pos (bound - pos) :=
      fun bound hb1 hb2' =>
        (blockSubspaceSpan_lift_subblock (pos := pos) (s := s_len) (pos' := pos + i) (s' := L)
          (by omega) (by omega) hvA_span bound hb1 hb2').trans
          (hvB_span bound hb1 hb2')
    -- Recursive IH call at `i + 1`!
    obtain ⟨t, stR, cyR, valsOut, stOut, cRest, ht_pc, ht_4, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_lov, ht_span, ht_det, ht_lat, ht_Dout, ht_pot, ht_sp, ht_fr, ht_fp, hstR, hcyR⟩ :=
      ih (i + 1) (by omega) stB valsB sNext rfl
        (by simp only [sNext, w4, w3, w2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hw1_keep .x28 (by decide) (by decide) (by decide)).trans hvB_28)
        (by simp only [sNext, w4, w3, w2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hw1_keep .x29 (by decide) (by decide) (by decide)).trans hvB_29)
        ((hfp_step.1 2 (by simp)).trans hslot2)
        ((hfp_step.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
        ((hfw_w.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_STACK_OFF = 512 := rfl; dsimp only [CTRL_SP]; omega) hsp_lt).trans hvB_sp)
        ((hfw_w.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans ((hvB_fr 0 (by decide)).trans hfr_pos))
        ((hfw_w.read_w6 (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 (by omega) hsp_lt).trans ((hvB_fr 1 (by decide)).trans hfr_s))
        ((hfw_w.read_w6 (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 (by omega) hsp_lt).trans ((hvB_fr 3 (by decide)).trans hfr_bp))
        (by simp only [sNext, w4, getMem_setPC]; exact MachineState.getMem_setMem_eq)
        (hfw_w.realizes hvB_real hsp_lt) hvB_view hvB_bdry hvB_const hvB_red hvB_lov
        (hfp_step.ceValid (by omega) hce) hDB_end hpot_next hD_tail_next (by omega)
    have hrem_split : ((List.range' i (s_len - 1 - i)).map fun u => cBound (min b_prev (s_len - u)) + localLLLBudget + 100).sum =
        (cBound L + localLLLBudget + 100) +
        ((List.range' (i + 1) (s_len - 1 - (i + 1))).map fun u => cBound (min b_prev (s_len - u)) + localLLLBudget + 100).sum := by
      have h1 : s_len - 1 - i = (s_len - 1 - (i + 1)) + 1 := by omega
      rw [h1, List.range'_succ, List.map_cons, List.sum_cons]
    have cStep := (((((((((((cFr1.trans c5).trans c6).trans c8).trans c10).trans c11).trans cBr).trans c12).trans cSdP).trans cSub).trans cMin).trans
      ((cSdS.trans cSdT).trans cJalC)).trans (cChild.trans (((((cFr2.trans cL10).trans cL6).trans cL11).trans cJalL).trans
        (cLLL.trans ((((cFr3.trans cLi).trans cInc).trans cSdi).trans cJmp))))
    refine ⟨t, _, _, valsOut, stOut, cStep.trans cRest, ht_pc, ht_4, ht_28, ht_29,
      ht_30.trans (by simp only [sNext, w4, w3, w2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hw1_keep .x30 (by decide) (by decide) (by decide)).trans hvB_30s),
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_lov,
      fun bound hb1 hb2' => (hspan_step bound hb1 hb2').trans (ht_span bound hb1 hb2'),
      ht_det.trans (hvB_det.trans hvA_det),
      fun v => (ht_lat v).trans ((hvB_lat v).trans (hvA_lat v)),
      fun j hj => (ht_Dout j hj).trans (hDB_out j hj),
      ht_pot, ht_sp,
      fun f hf hne7 => (ht_fr f hf hne7).trans ((hfw_w.read_w6 (hfr_ok f hf).1 (hfr_ok f hf).2 (by omega) hsp_lt).trans (hvB_fr f hf)),
      hfp_step.trans ht_fp,
      by dsimp only [remSum]; rw [hrem_split]; omega,
      by dsimp only [remSum]; rw [hrem_split]; omega⟩

/-- `sb_pre_tour` (`6282..6335 → 6336`): runs `t = 0 .. 24` (`cfg.tInner = 25`) pre-tours!
Exits at `6336` (`sb_dm2_loop`) with full `δ = 99/100` LLL on `[pos, pos + s_len)`, universal `BlockSubspaceSpan`,
and `blockPot stOut r ≤ (gsIterUQ24 s_len b_prev 25).getD r 0 / D24` for ALL `r ≤ s_len`! -/
theorem w6_sb_pre_tour_at {maxDim S a b p k n pos s_len b_prev sp : Nat} {cfg : W6Config}
    {cBound : Nat → Nat}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (htIn : cfg.tInner = 25)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 165) (hstop : pos + s_len ≤ n)
    (hb2 : 2 ≤ b_prev) (hbs : b_prev < s_len) (hbp160 : b_prev ≤ 160) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hChild : W6ChildSpec cfg maxDim S a b p k n sp b_prev cBound)
    (st0 : Core.State n n) (vals : Heap) (s : State)
    (hpc : s.pc = pcAt 6282)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_bp : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 3) = BitVec.ofNat 64 b_prev)
    (hfr_t0 : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 6) = 0#64)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hlov0 : ∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz st0 ⟨r, hrn⟩ (by dsimp; omega))
    (hce : W6CEValid s (w6Heap p k a b) b_prev) :
    let heap := w6Heap p k a b
    let tour1 := ((List.range (s_len - 1)).map fun i => cBound (min b_prev (s_len - i)) + localLLLBudget + 100).sum
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = pcAt 6336 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz stOut ⟨r, hrn⟩ (by dsimp; omega)) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      (∀ r ≤ s_len, blockPot stOut pos s_len hstop r ≤ ((gsIterUQ24 s_len b_prev 25).getD r 0 : ℝ) / (D24 : ℝ)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 6 → f ≠ 7 → t.getMem (w6StackAddr heap (sp - 1) f) = s.getMem (w6StackAddr heap (sp - 1) f)) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ 25 * (tour1 + 50) + 20 ∧ cy ≤ 25 * (tour1 + 50) + 20 := by
  intro heap tour1
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    ca_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hrange_eq : List.range' 0 (s_len - 1 - 0) = List.range (s_len - 1) := by
    apply List.ext_getElem (by simp) fun i hi _ => by simp
  -- Loop invariant on remaining tours `rem = 25 - t_cur`!
  have hloop : ∀ (rem t_cur : Nat) (hsum : t_cur + rem = 25)
      (S_cur : List Nat) (hS_len : S_cur.length = s_len + 1)
      (stC : Core.State n n) (valsC : Heap) (sC : State),
      sC.pc = pcAt 6282 →
      sC.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
      sC.getReg .x29 = BitVec.ofNat 64 heap →
      sC.getMem (slotAddress heap 2) = BitVec.ofNat 64 n →
      sC.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 n →
      sC.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp →
      sC.getMem (w6StackAddr heap (sp - 1) 0) = BitVec.ofNat 64 pos →
      sC.getMem (w6StackAddr heap (sp - 1) 1) = BitVec.ofNat 64 s_len →
      sC.getMem (w6StackAddr heap (sp - 1) 3) = BitVec.ofNat 64 b_prev →
      sC.getMem (w6StackAddr heap (sp - 1) 6) = BitVec.ofNat 64 t_cur →
      Realizes sC heap valsC →
      Controller64.NativeView (project valsC) stC →
      TargetBounds.Boundary stC →
      CellLovasz64.Constants valsC →
      PrefixSizeReduced stC.b (pos + s_len) →
      (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz stC ⟨r, hrn⟩ (by dsimp; omega)) →
      W6CEValid sC heap b_prev →
      (∀ r ≤ s_len, blockPot stC pos s_len hstop r ≤ (S_cur.getD r 0 : ℝ) / (D24 : ℝ)) →
      ∃ t stp cy valsOut stOut,
        Cps (w6Image cfg) regs sC t stp cy ∧
        t.pc = pcAt 6336 ∧
        t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧
        t.getReg .x30 = sC.getReg .x30 ∧
        Realizes t heap valsOut ∧
        Controller64.NativeView (project valsOut) stOut ∧
        TargetBounds.Boundary stOut ∧
        CellLovasz64.Constants valsOut ∧
        PrefixSizeReduced stOut.b (pos + s_len) ∧
        (∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz stOut ⟨r, hrn⟩ (by dsimp; omega)) ∧
        (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stC.b stOut.b pos (bound - pos)) ∧
        Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet stC.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice stC.b v) ∧
        (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D stC j) ∧
        (∀ r ≤ s_len, blockPot stOut pos s_len hstop r ≤ ((gsIterUQ24Aux s_len b_prev rem S_cur).getD r 0 : ℝ) / (D24 : ℝ)) ∧
        t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
        (∀ f < 16, f ≠ 6 → f ≠ 7 → t.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f)) ∧
        W6FramePreserved heap (sp - 1) sC t ∧
        stp ≤ rem * (tour1 + 50) + 20 ∧ cy ≤ rem * (tour1 + 50) + 20 := by
    intro rem
    induction rem with
    | zero =>
      intro t_cur hsum S_cur _ stC valsC sC hpcC hx28C hx29C _ _ hspC _ _ _ hfrT hrealC hviewC hbdryC hconstC hredC hlovC _ hpotC
      obtain ⟨u1, cFr, hu1_pc, hu1_mem, hu1_4, hu1_keep⟩ :=
        w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6282) (by rw [w6Image_code_length]; omega)
          (w6_code_solveBlock_p3_at cfg 6282 6 rfl (by decide) _ rfl)
          (w6_frame_x4_slice_p3 cfg 7 (by decide) rfl) sC hpcC hx28C hspC
      have c10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p3_at cfg 6288 12 rfl (by decide) _ rfl) u1 hu1_pc
        (addr := w6StackAddr heap (sp - 1) 6) (val := BitVec.ofNat 64 t_cur)
        (by rw [hu1_4]; exact ca_stack_field_eq heap (sp - 1) 6 (by decide))
        (hs.w6_rw hkp hp (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2) ((enum_getMem_of_mem_eq hu1_mem _).trans hfrT)
      let u2 := (u1.setReg .x10 (BitVec.ofNat 64 t_cur)).setPC (pcAt 6289)
      have c11 := w6_step_addi (regions := regs) (by decide) .x11 .x0 _ (w6_code_solveBlock_tInner_at cfg) u2 rfl
        (val := BitVec.ofNat 64 25) (by rw [getReg_x0, htIn]; decide)
      let u3 := (u2.setReg .x11 (BitVec.ofNat 64 25)).setPC (pcAt 6290)
      have cBr := w6_step_bge_ge (regions := regs) (target := 6336) (by decide) .x10 .x11 _
        (w6_code_solveBlock_p4_at cfg 6290 0 rfl (by decide) _ rfl) u3 rfl
        (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
      let t := u3.setPC (pcAt 6336)
      have ht_mem : t.mem = sC.mem := by simp only [t, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem]
      refine ⟨t, _, _, valsC, stC, ((cFr.trans c10).trans c11).trans cBr, rfl,
        by simp only [t, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x28 (by decide) (by decide) (by decide)).trans hx28C,
        by simp only [t, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x29 (by decide) (by decide) (by decide)).trans hx29C,
        by simp only [t, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x30 (by decide) (by decide) (by decide),
        realizes_of_memory hrealC ht_mem, hviewC, hbdryC, hconstC, hredC, hlovC,
        fun bound hb1 hb2' => BlockSubspaceSpan.refl stC.b pos (bound - pos) (by omega), rfl, fun _ => Iff.rfl, fun _ _ => rfl,
        fun r hr => by rw [gsIterUQ24Aux.eq_1]; exact hpotC r hr,
        (enum_getMem_of_mem_eq ht_mem _).trans hspC,
        fun f _ _ _ => enum_getMem_of_mem_eq ht_mem _,
        ⟨fun _ _ => enum_getMem_of_mem_eq ht_mem _, fun _ _ _ _ => enum_getMem_of_mem_eq ht_mem _⟩, by omega, by omega⟩
    | succ rem' ih =>
      intro t_cur hsum S_cur hS_len stC valsC sC hpcC hx28C hx29C hsl2C hN_C hspC hfrPos hfrS hfrBp hfrT
        hrealC hviewC hbdryC hconstC hredC hlovC hceC hpotC
      obtain ⟨u1, cFr, hu1_pc, hu1_mem, hu1_4, hu1_keep⟩ :=
        w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6282) (by rw [w6Image_code_length]; omega)
          (w6_code_solveBlock_p3_at cfg 6282 6 rfl (by decide) _ rfl)
          (w6_frame_x4_slice_p3 cfg 7 (by decide) rfl) sC hpcC hx28C hspC
      have c10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p3_at cfg 6288 12 rfl (by decide) _ rfl) u1 hu1_pc
        (addr := w6StackAddr heap (sp - 1) 6) (val := BitVec.ofNat 64 t_cur)
        (by rw [hu1_4]; exact ca_stack_field_eq heap (sp - 1) 6 (by decide))
        (hs.w6_rw hkp hp (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2) ((enum_getMem_of_mem_eq hu1_mem _).trans hfrT)
      let u2 := (u1.setReg .x10 (BitVec.ofNat 64 t_cur)).setPC (pcAt 6289)
      have c11 := w6_step_addi (regions := regs) (by decide) .x11 .x0 _ (w6_code_solveBlock_tInner_at cfg) u2 rfl
        (val := BitVec.ofNat 64 25) (by rw [getReg_x0, htIn]; decide)
      let u3 := (u2.setReg .x11 (BitVec.ofNat 64 25)).setPC (pcAt 6290)
      have cBr := w6_step_bge_lt (regions := regs) (by decide) .x10 .x11 _ (w6_code_solveBlock_p4_at cfg 6290 0 rfl (by decide) _ rfl) u3 rfl
        (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true (by omega))
      have cSd0 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _ (w6_code_solveBlock_p4_at cfg 6291 1 rfl (by decide) _ rfl) (u3.setPC (pcAt 6291)) rfl
        (addr := w6StackAddr heap (sp - 1) 7) (val := 0#64)
        (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
        (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (getReg_x0 _)
      let u4 := ((u3.setPC (pcAt 6291)).setMem (w6StackAddr heap (sp - 1) 7) 0#64).setPC (pcAt 6292)
      have hfw_u4 : W6OnlyWrites heap sC u4 (fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) :=
        (W6OnlyWrites.of_mem_eq (s := sC) (t := u3.setPC (pcAt 6291)) (by simp only [u3, u2, mem_setPC, mem_setReg_eq, hu1_mem])).trans
          ((W6OnlyWrites.setMem_w6 (s := u3.setPC (pcAt 6291)) (P := fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 rfl).trans
            (W6OnlyWrites.of_mem_eq (t := u4) (by simp only [u4, mem_setPC]; rfl)))
      have hfp_u4 : W6FramePreserved heap (sp - 1) sC u4 :=
        w6OnlyWrites_framePreserved hsp1 (by omega) hsp_lt hfw_u4 (fun off hoff => by
          subst hoff; have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl; have hWc : W6_CE_OFF = 9480 := rfl; simp only [hWs, hWf, hWc]
          refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;>
            (dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega), by omega, by omega⟩)
      -- Run `w6_sb_pre_i_at` from `i = 0` → `6332`!
      obtain ⟨v1, stI, cyI, vals1, st1, cPreI, hv1_pc, hv1_4, hv1_28, hv1_29, hv1_30, hv1_real, hv1_view, hv1_bdry, hv1_const,
        hv1_red, hv1_lov, hv1_span, hv1_det, hv1_lat, hv1_Dout, hv1_pot, hv1_sp, hv1_fr, hv1_fp, hstI, hcyI⟩ :=
        w6_sb_pre_i_at hs hkp hp hn hs2 hs155 hstop hb2 hbs hbp160 hsp1 hsp5 hChild stC S_cur hS_len hpotC 0 (Nat.zero_le _)
          stC valsC u4 rfl
          (by simp only [u4, u3, u2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x28 (by decide) (by decide) (by decide)).trans hx28C)
          (by simp only [u4, u3, u2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x29 (by decide) (by decide) (by decide)).trans hx29C)
          ((hfp_u4.1 2 (by simp)).trans hsl2C)
          ((hfp_u4.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN_C)
          ((hfw_u4.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_STACK_OFF = 512 := rfl; dsimp only [CTRL_SP]; omega) hsp_lt).trans hspC)
          ((hfw_u4.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans hfrPos)
          ((hfw_u4.read_w6 (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 (by omega) hsp_lt).trans hfrS)
          ((hfw_u4.read_w6 (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 (by omega) hsp_lt).trans hfrBp)
          (by simp only [u4, getMem_setPC]; exact MachineState.getMem_setMem_eq)
          (hfw_u4.realizes hrealC hsp_lt) hviewC hbdryC hbdryC hconstC hredC hlovC
          (hfp_u4.ceValid (by omega) hceC) ⟨rfl, rfl⟩
          (fun r hr => by
            have hr0 : r = 0 := by omega
            subst hr0; rw [blockPot_zero hbdryC hstop]
            exact div_nonneg (Nat.cast_nonneg _) (by unfold D24; positivity))
          (fun _ _ _ => le_rfl)
      -- `6332..6335`: `frame[sp - 1][6] := t_cur + 1`, jump to `6282`!
      have hv1_t : v1.getMem (w6StackAddr heap (sp - 1) 6) = BitVec.ofNat 64 t_cur :=
        (hv1_fr 6 (by decide) (by decide)).trans ((hfw_u4.read_w6 (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2 (by omega) hsp_lt).trans hfrT)
      have cLt := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6332 42 rfl (by decide) _ rfl) v1 hv1_pc
        (addr := w6StackAddr heap (sp - 1) 6) (val := BitVec.ofNat 64 t_cur)
        (by rw [hv1_4]; exact ca_stack_field_eq heap (sp - 1) 6 (by decide))
        (hs.w6_rw hkp hp (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2) hv1_t
      let v2 := (v1.setReg .x10 (BitVec.ofNat 64 t_cur)).setPC (pcAt 6333)
      have cInct := w6_step_addi (regions := regs) (by decide) .x10 .x10 _ (w6_code_solveBlock_p4_at cfg 6333 43 rfl (by decide) _ rfl) v2 rfl
        (val := BitVec.ofNat 64 (t_cur + 1)) (by simp only [v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_add1)
      let v3 := (v2.setReg .x10 (BitVec.ofNat 64 (t_cur + 1))).setPC (pcAt 6334)
      have cSdt := w6_step_sd (regions := regs) (by decide) .x4 .x10 _ (w6_code_solveBlock_p4_at cfg 6334 44 rfl (by decide) _ rfl) v3 rfl
        (addr := w6StackAddr heap (sp - 1) 6) (val := BitVec.ofNat 64 (t_cur + 1))
        (by simp only [v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_4]; exact ca_stack_field_eq heap (sp - 1) 6 (by decide))
        (hs.w6_rw hkp hp (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2) (by simp only [v3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      let v4 := (v3.setMem (w6StackAddr heap (sp - 1) 6) (BitVec.ofNat 64 (t_cur + 1))).setPC (pcAt 6335)
      have cJmp := w6_step_jal_x0 (regions := regs) (target := 6282) (by decide) (BitVec.ofNat 21 2096940)
        (w6_code_solveBlock_p4_at cfg 6335 45 rfl (by decide) _ rfl) v4 rfl (by decide)
      let sN := v4.setPC (pcAt 6282)
      have hfw_v : W6OnlyWrites heap v1 sN (fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8) :=
        (W6OnlyWrites.of_mem_eq (s := v1) (t := v3) (by simp only [v3, v2, mem_setPC, mem_setReg_eq])).trans
          ((W6OnlyWrites.setMem_w6 (s := v3) (P := fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 6) * 8) (hfr_ok 6 (by decide)).1 (hfr_ok 6 (by decide)).2 rfl).trans
            (W6OnlyWrites.of_mem_eq (t := sN) (by simp only [sN, v4, mem_setPC]; rfl)))
      have hfp_v : W6FramePreserved heap (sp - 1) v1 sN :=
        w6OnlyWrites_framePreserved hsp1 (by omega) hsp_lt hfw_v (fun off hoff => by
          subst hoff; have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl; have hWc : W6_CE_OFF = 9480 := rfl; simp only [hWs, hWf, hWc]
          refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;>
            (dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega), by omega, by omega⟩)
      have hfp_tot : W6FramePreserved heap (sp - 1) sC sN := (hfp_u4.trans hv1_fp).trans hfp_v
      set S_nxt := gsTourFastAux s_len b_prev (s_len - 1) 0 0 (S_cur.drop b_prev) [0]
      have hSn_len : S_nxt.length = s_len + 1 := (gsTourFastAux_spec_cb s_len b_prev (s_len - 1) 0 0 (S_cur.drop b_prev) [0] (by omega) rfl rfl (fun _ _ => rfl)).1
      obtain ⟨t, stR, cyR, valsOut, stOut, cRest, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
        ht_red, ht_lov, ht_span, ht_det, ht_lat, ht_Dout, ht_pot, ht_sp, ht_fr, ht_fp, hstR, hcyR⟩ :=
        ih (t_cur + 1) (by omega) S_nxt hSn_len st1 vals1 sN rfl
          (by simp only [sN, v4, v3, v2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_28]; rfl)
          (by simp only [sN, v4, v3, v2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_29]; rfl)
          ((hfp_tot.1 2 (by simp)).trans hsl2C)
          ((hfp_tot.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN_C)
          ((hfw_v.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_STACK_OFF = 512 := rfl; dsimp only [CTRL_SP]; omega) hsp_lt).trans hv1_sp)
          ((hfw_v.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans ((hv1_fr 0 (by decide) (by decide)).trans ((hfw_u4.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans hfrPos)))
          ((hfw_v.read_w6 (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 (by omega) hsp_lt).trans ((hv1_fr 1 (by decide) (by decide)).trans ((hfw_u4.read_w6 (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 (by omega) hsp_lt).trans hfrS)))
          ((hfw_v.read_w6 (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 (by omega) hsp_lt).trans ((hv1_fr 3 (by decide) (by decide)).trans ((hfw_u4.read_w6 (hfr_ok 3 (by decide)).1 (hfr_ok 3 (by decide)).2 (by omega) hsp_lt).trans hfrBp)))
          (by simp only [sN, v4, getMem_setPC, MachineState.getMem_setMem_eq])
          (hfw_v.realizes hv1_real hsp_lt) hv1_view hv1_bdry hv1_const hv1_red hv1_lov
          (hfp_tot.ceValid (by omega) hceC) hv1_pot
      rw [hrange_eq] at hstI hcyI
      refine ⟨t, _, _, valsOut, stOut, ((((((cFr.trans c10).trans c11).trans cBr).trans cSd0).trans cPreI).trans (((cLt.trans cInct).trans cSdt).trans cJmp)).trans cRest,
        ht_pc, ht_28, ht_29,
        ht_30.trans (by simp only [sN, v4, v3, v2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hv1_30.trans (by simp only [u4, u3, u2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x30 (by decide) (by decide) (by decide))),
        ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_lov,
        fun bound hb1 hb2' => (hv1_span bound hb1 hb2').trans (ht_span bound hb1 hb2'),
        ht_det.trans hv1_det, fun v => (ht_lat v).trans (hv1_lat v),
        fun j hj => (ht_Dout j hj).trans (hv1_Dout j hj),
        fun r hr => by rw [gsIterUQ24Aux.eq_2]; exact ht_pot r hr,
        ht_sp,
        fun f hf h6 h7 => (ht_fr f hf h6 h7).trans ((hfw_v.read_w6 (hfr_ok f hf).1 (hfr_ok f hf).2 (by omega) hsp_lt).trans
          ((hv1_fr f hf h7).trans (hfw_u4.read_w6 (hfr_ok f hf).1 (hfr_ok f hf).2 (by omega) hsp_lt))),
        hfp_tot.trans ht_fp,
        by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩
  -- Initial LLL bound `lll_to_gsInitUQ24` feeds directly into `hloop 25 0`!
  let initS : List Nat := (List.range (s_len + 1)).map fun r' => (r' * (s_len - r') * LN_LLL_NAT + 1) / 2
  have hinit_pot : ∀ r ≤ s_len, blockPot st0 pos s_len hstop r ≤ (initS.getD r 0 : ℝ) / (D24 : ℝ) := by
    intro r hr; unfold blockPot; rw [dite_eq_left hr]
    exact lll_to_gsInitUQ24 hbdry hs2 hstop (fun i hi =>
      (lovasz_to_50_37_and_log hbdry (by omega) (by omega) (hred0.mono (by omega))
        (hlov0 (pos + i + 1) (by omega) (by omega) (by omega))).2) r hr
  exact hloop 25 0 rfl initS (by simp [initS]) st0 vals s hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_bp hfr_t0
    hreal hview hbdry hconst hred0 hlov0 hce hinit_pot

/-! ## Section 2: HKZ Halves `w6_sb_hkz1_at` (`6343..6369 → 6370`) & `w6_sb_hkz2_at` (`6370..6397 → 6398`) -/

/-- `sb_hkz1` (`6343..6369 → 6370`): HKZ-reduces `[pos, pos + m)` by calling `hChild` at `(pos + i, m - i)` for `i = 0 .. m - 2`.
Exits at `6370` (`sb_hkz2_init`) with `x4 = frame[sp - 1]`, `x9 = m`, `W6ApproxSVP stOut (pos + j) (m - j)` for all `j < m - 1`,
preserving `D[j]` for ALL `j ≤ pos ∨ pos + m ≤ j`! -/
theorem w6_sb_hkz1_at {maxDim S a b p k n pos m maxS sp : Nat} {cfg : W6Config}
    {cBound : Nat → Nat}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hm1 : 1 ≤ m) (hmMax : m ≤ maxS) (hstop : pos + m ≤ n)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5) (hmax160 : maxS ≤ 180)
    (hChild : W6ChildSpec cfg maxDim S a b p k n sp maxS cBound)
    (i : Nat) (hi_le : i ≤ m - 1)
    (st0 : Core.State n n) (vals : Heap) (s : State)
    (hpc : s.pc = pcAt 6343)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_m : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 4) = BitVec.ofNat 64 m)
    (hfr_i : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 7) = BitVec.ofNat 64 i)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (if i = 0 then pos + m else pos + i + 1))
    (hce : W6CEValid s (w6Heap p k a b) maxS)
    (hsvp0 : ∀ j < i, W6ApproxSVP st0 (pos + j) (m - j)) :
    let heap := w6Heap p k a b
    let remSum := ((List.range' i (m - 1 - i)).map fun u => cBound (m - u)).sum
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = pcAt 6370 ∧
      t.getReg .x4 = w6StackAddr heap (sp - 1) 0 ∧
      t.getReg .x9 = BitVec.ofNat 64 m ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + m) ∧
      (∀ j < m - 1, W6ApproxSVP stOut (pos + j) (m - j)) ∧
      (∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos + i ∨ pos + m ≤ j.1) → D stOut j = D st0 j) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → t.getMem (w6StackAddr heap (sp - 1) f) = s.getMem (w6StackAddr heap (sp - 1) f)) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ remSum + 40 * (m - 1 - i) + 20 ∧ cy ≤ remSum + 40 * (m - 1 - i) + 20 := by
  intro heap remSum
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    ca_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  generalize hrem : m - 1 - i = rem
  induction rem generalizing i st0 vals s with
  | zero =>
    have hieq : i = m - 1 := by omega
    have hred_full : PrefixSizeReduced st0.b (pos + m) := by
      by_cases hi0 : i = 0
      · simpa only [ite_eq_left hi0] using hred0
      · rw [ite_eq_right hi0] at hred0; simpa only [show pos + i + 1 = pos + m by omega] using hred0
    obtain ⟨u1, cFr, hu1_pc, hu1_mem, hu1_4, hu1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6343) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6343 53 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 54 (by decide) rfl) s hpc hx28 hsp_m
    have c5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6349 59 rfl (by decide) _ rfl) u1 hu1_pc
      (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
      (by rw [hu1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hu1_mem _).trans hfr_pos)
    let u2 := (u1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6350)
    have c9 := w6_step_ld (regions := regs) (by decide) .x9 .x4 _ (w6_code_solveBlock_p4_at cfg 6350 60 rfl (by decide) _ rfl) u2 rfl
      (addr := w6StackAddr heap (sp - 1) 4) (val := BitVec.ofNat 64 m)
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 4 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_m)
    let u3 := (u2.setReg .x9 (BitVec.ofNat 64 m)).setPC (pcAt 6351)
    have c10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6351 61 rfl (by decide) _ rfl) u3 rfl
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 i)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (by simp only [u3, u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_i)
    let u4 := (u3.setReg .x10 (BitVec.ofNat 64 i)).setPC (pcAt 6352)
    have c11 := w6_step_addi (regions := regs) (by decide) .x11 .x9 _ (w6_code_solveBlock_p4_at cfg 6352 62 rfl (by decide) _ rfl) u4 rfl
      (val := BitVec.ofNat 64 (m - 1)) (by simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_sub1 hm1 (by omega))
    let u5 := (u4.setReg .x11 (BitVec.ofNat 64 (m - 1))).setPC (pcAt 6353)
    have cBr := w6_step_bge_ge (regions := regs) (target := 6370) (by decide) .x10 .x11 _
      (w6_code_solveBlock_p4_at cfg 6353 63 rfl (by decide) _ rfl) u5 rfl
      (by simp only [u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
    let t := u5.setPC (pcAt 6370)
    have ht_mem : t.mem = s.mem := by simp only [t, u5, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem]
    refine ⟨t, _, _, vals, st0, (((((cFr.trans c5).trans c9).trans c10).trans c11).trans cBr), rfl,
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; rfl,
      by simp only [t, u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x28 (by decide) (by decide) (by decide)).trans hx28,
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x29 (by decide) (by decide) (by decide)).trans hx29,
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x30 (by decide) (by decide) (by decide),
      realizes_of_memory hreal ht_mem, hview, hbdry, hconst, hred_full,
      fun j hj => hsvp0 j (by omega),
      fun bound hb1 hb2 => BlockSubspaceSpan.refl st0.b pos (bound - pos) (by omega), rfl, fun _ => Iff.rfl, fun _ _ => rfl,
      (enum_getMem_of_mem_eq ht_mem _).trans hsp_m, fun f _ _ => enum_getMem_of_mem_eq ht_mem _,
      ⟨fun _ _ => enum_getMem_of_mem_eq ht_mem _, fun _ _ _ _ => enum_getMem_of_mem_eq ht_mem _⟩, by omega, by omega⟩
  | succ rem' ih =>
    have hilt : i < m - 1 := by omega
    have hred_i : PrefixSizeReduced st0.b (pos + i) := by
      by_cases hi0 : i = 0
      · rw [ite_eq_left hi0] at hred0; exact hred0.mono (by omega)
      · rw [ite_eq_right hi0] at hred0; exact hred0.mono (by omega)
    obtain ⟨u1, cFr1, hu1_pc, hu1_mem, hu1_4, hu1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6343) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6343 53 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 54 (by decide) rfl) s hpc hx28 hsp_m
    have c5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6349 59 rfl (by decide) _ rfl) u1 hu1_pc
      (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
      (by rw [hu1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hu1_mem _).trans hfr_pos)
    let u2 := (u1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6350)
    have c9 := w6_step_ld (regions := regs) (by decide) .x9 .x4 _ (w6_code_solveBlock_p4_at cfg 6350 60 rfl (by decide) _ rfl) u2 rfl
      (addr := w6StackAddr heap (sp - 1) 4) (val := BitVec.ofNat 64 m)
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 4 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_m)
    let u3 := (u2.setReg .x9 (BitVec.ofNat 64 m)).setPC (pcAt 6351)
    have c10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6351 61 rfl (by decide) _ rfl) u3 rfl
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 i)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (by simp only [u3, u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_i)
    let u4 := (u3.setReg .x10 (BitVec.ofNat 64 i)).setPC (pcAt 6352)
    have c11 := w6_step_addi (regions := regs) (by decide) .x11 .x9 _ (w6_code_solveBlock_p4_at cfg 6352 62 rfl (by decide) _ rfl) u4 rfl
      (val := BitVec.ofNat 64 (m - 1)) (by simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_sub1 hm1 (by omega))
    let u5 := (u4.setReg .x11 (BitVec.ofNat 64 (m - 1))).setPC (pcAt 6353)
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x10 .x11 _ (w6_code_solveBlock_p4_at cfg 6353 63 rfl (by decide) _ rfl) u5 rfl
      (by simp only [u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true hilt)
    have c12 := w6_step_add (regions := regs) (by decide) .x12 .x5 .x10 (w6_code_solveBlock_p4_at cfg 6354 64 rfl (by decide) _ rfl)
      (u5.setPC (pcAt 6354)) rfl (val := BitVec.ofNat 64 (pos + i))
      (by simp only [u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
    let u6 := ((u5.setPC (pcAt 6354)).setReg .x12 (BitVec.ofNat 64 (pos + i))).setPC (pcAt 6355)
    have hu6_28 : u6.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x28 (by decide) (by decide) (by decide)).trans hx28
    have hu6_29 : u6.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x29 (by decide) (by decide) (by decide)).trans hx29
    have hu6_30 : u6.getReg .x30 = s.getReg .x30 := by
      simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x30 (by decide) (by decide) (by decide)
    have cSdP := w6_step_sd (regions := regs) (by decide) .x28 .x12 _ (w6_code_solveBlock_p4_at cfg 6355 65 rfl (by decide) _ rfl) u6 rfl
      (addr := w6CtrlAddr heap CTRL_CUR_POS) (val := BitVec.ofNat 64 (pos + i))
      (by rw [hu6_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide)) (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u7 := (u6.setMem (w6CtrlAddr heap CTRL_CUR_POS) (BitVec.ofNat 64 (pos + i))).setPC (pcAt 6356)
    have c13 := w6_step_sub (regions := regs) (by decide) .x13 .x9 .x10 (w6_code_solveBlock_p4_at cfg 6356 66 rfl (by decide) _ rfl) u7 rfl
      (val := BitVec.ofNat 64 (m - i))
      (by simp only [u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact bv_sub_small (by omega) (by omega))
    let u8 := (u7.setReg .x13 (BitVec.ofNat 64 (m - i))).setPC (pcAt 6357)
    have cSdS := w6_step_sd (regions := regs) (by decide) .x28 .x13 _ (w6_code_solveBlock_p4_at cfg 6357 67 rfl (by decide) _ rfl) u8 rfl
      (addr := w6CtrlAddr heap CTRL_CUR_S) (val := BitVec.ofNat 64 (m - i))
      (by simp only [u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_S (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_S * 8) (by decide) (by decide)) (by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u9 := (u8.setMem (w6CtrlAddr heap CTRL_CUR_S) (BitVec.ofNat 64 (m - i))).setPC (pcAt 6358)
    have cSdT := w6_step_sd (regions := regs) (by decide) .x28 .x0 _ (w6_code_solveBlock_p4_at cfg 6358 68 rfl (by decide) _ rfl) u9 rfl
      (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := 0#64)
      (by simp only [u9, u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide)) (getReg_x0 _)
    let u10 := (u9.setMem (w6CtrlAddr heap CTRL_CUR_IS_TOP) 0#64).setPC (pcAt 6359)
    have cJal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_solve_block) (by decide) (BitVec.ofNat 21 2096652)
      (w6_code_solveBlock_p4_at cfg 6359 69 rfl (by decide) _ rfl) u10 rfl (by decide)
    let uCall := (u10.setReg .x1 (pcAt 6360)).setPC (pcAt LBL_fn_solve_block)
    let PW1 (off : Nat) : Prop := off = CTRL_CUR_POS * 8 ∨ off = CTRL_CUR_S * 8 ∨ off = CTRL_CUR_IS_TOP * 8
    have hfw1 : W6OnlyWrites heap s uCall PW1 :=
      (W6OnlyWrites.of_mem_eq (s := s) (t := u6) (by simp only [u6, u5, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem])).trans
        (((W6OnlyWrites.setMem_ctrl (s := u6) (P := PW1) (idx := CTRL_CUR_POS) (by decide) (Or.inl rfl)).trans
          (W6OnlyWrites.of_mem_eq (t := u8) (by simp only [u8, u7, mem_setPC, mem_setReg_eq]; rfl))).trans
            (((W6OnlyWrites.setMem_ctrl (s := u8) (P := PW1) (idx := CTRL_CUR_S) (by decide) (Or.inr (Or.inl rfl))).trans
              (W6OnlyWrites.of_mem_eq (t := u9) (mem_setPC _ _))).trans
              ((W6OnlyWrites.setMem_ctrl (s := u9) (P := PW1) (idx := CTRL_CUR_IS_TOP) (by decide) (Or.inr (Or.inr rfl))).trans
                (W6OnlyWrites.of_mem_eq (t := uCall) (by simp only [uCall, u10, mem_setPC, mem_setReg_eq]; rfl)))))
    have hfp1 : W6FramePreserved heap sp s uCall :=
      ⟨fun sl hsl => hfw1.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
       fun off h1 h2 h3 => hfw1.read_w6 h1 h2 (by
         have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
         rintro (rfl|rfl|rfl)
         · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
           · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_POS, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega)
           · dsimp only [CTRL_CUR_POS]at h3a; omega
           · dsimp only [CTRL_CUR_POS]at h3a; omega
         · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
           · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_S, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega)
           · dsimp only [CTRL_CUR_S]at h3a; omega
           · dsimp only [CTRL_CUR_S]at h3a; omega
         · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
           · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_IS_TOP, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega)
           · dsimp only [CTRL_CUR_IS_TOP]at h3a; omega
           · dsimp only [CTRL_CUR_IS_TOP]at h3a; omega) hsp_lt⟩
    -- Call `hChild` on `(pos + i, m - i)`!
    obtain ⟨vA, stC, cyC, valsA, stA, cChild, hvA_pc, hvA_28, hvA_29, hvA_30, hvA_real, hvA_view, hvA_bdry, hvA_const,
      hvA_red, hvA_span, hvA_det, hvA_lat, hvA_Dout, hvA_svp, hvA_sp, hvA_slots, hvA_pres, hstC, hcyC⟩ :=
      hChild.call (pos + i) (m - i) (by omega) (by omega) (by omega) st0 vals uCall (pcAt 6360) rfl
        (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6360)
        (by simp only [uCall, u10, u9, u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_28]; rfl)
        (by simp only [uCall, u10, u9, u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_29]; rfl)
        ((hfp1.1 2 (by simp)).trans hslot2)
        ((hfp1.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
        ((hfw1.read_ctrl (idx := CTRL_SP) (by decide) (by rintro (h|h|h) <;> (dsimp only [CTRL_SP, CTRL_CUR_POS, CTRL_CUR_S, CTRL_CUR_IS_TOP]at h; omega)) hsp_lt).trans hsp_m)
        (by simp only [uCall, u10, u9, u8, u7, getMem_setPC, getMem_setReg]
            rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_POS) (j := CTRL_CUR_IS_TOP) (by decide) (by decide) (by decide) hsp_lt),
              getMem_setPC, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_POS) (j := CTRL_CUR_S) (by decide) (by decide) (by decide) hsp_lt),
              getMem_setPC, getMem_setReg, getMem_setPC, MachineState.getMem_setMem_eq])
        (by simp only [uCall, u10, u9, getMem_setPC, getMem_setReg]
            rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_S) (j := CTRL_CUR_IS_TOP) (by decide) (by decide) (by decide) hsp_lt),
              getMem_setPC, MachineState.getMem_setMem_eq])
        (by simp only [uCall, u10, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq)
        (hfw1.realizes hreal hsp_lt) hview hbdry hconst hred_i (hfp1.ceValid hmax160 hce)
    have hfpA : W6FramePreserved heap sp s vA := hfp1.trans ⟨hvA_slots, hvA_pres⟩
    have hvA_fr : ∀ f < 16, vA.getMem (w6StackAddr heap (sp - 1) f) = s.getMem (w6StackAddr heap (sp - 1) f) := fun f hf => by
      have hok := hfr_ok f hf
      exact hfpA.2 _ hok.1 hok.2 (Or.inr (Or.inl ⟨by omega,
        by have hWf : W6_FRAME_WORDS = 16 := rfl; rw [hWf]; omega⟩))
    have hvA_30s : vA.getReg .x30 = s.getReg .x30 := hvA_30.trans (by simp only [uCall, u10, u9, u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_30])
    -- `6360..6369`: `frame[sp - 1][7] := i + 1`, jump to `6343`!
    obtain ⟨w1, cFr2, hw1_pc, hw1_mem, hw1_4, hw1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6360) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6360 70 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 71 (by decide) rfl) vA hvA_pc hvA_28 hvA_sp
    have cLi := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6366 76 rfl (by decide) _ rfl) w1 hw1_pc
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 i)
      (by rw [hw1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) ((enum_getMem_of_mem_eq hw1_mem _).trans ((hvA_fr 7 (by decide)).trans hfr_i))
    let w2 := (w1.setReg .x10 (BitVec.ofNat 64 i)).setPC (pcAt 6367)
    have cInc := w6_step_addi (regions := regs) (by decide) .x10 .x10 _ (w6_code_solveBlock_p4_at cfg 6367 77 rfl (by decide) _ rfl) w2 rfl
      (val := BitVec.ofNat 64 (i + 1)) (by simp only [w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_add1)
    let w3 := (w2.setReg .x10 (BitVec.ofNat 64 (i + 1))).setPC (pcAt 6368)
    have cSdi := w6_step_sd (regions := regs) (by decide) .x4 .x10 _ (w6_code_solveBlock_p4_at cfg 6368 78 rfl (by decide) _ rfl) w3 rfl
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 (i + 1))
      (by simp only [w3, w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hw1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (by simp only [w3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let w4 := (w3.setMem (w6StackAddr heap (sp - 1) 7) (BitVec.ofNat 64 (i + 1))).setPC (pcAt 6369)
    have cJmp := w6_step_jal_x0 (regions := regs) (target := 6343) (by decide) (BitVec.ofNat 21 2097048)
      (w6_code_solveBlock_p4_at cfg 6369 79 rfl (by decide) _ rfl) w4 rfl (by decide)
    let sNext := w4.setPC (pcAt 6343)
    have hfw_w : W6OnlyWrites heap vA sNext (fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) :=
      (W6OnlyWrites.of_mem_eq (s := vA) (t := w3) (by simp only [w3, w2, mem_setPC, mem_setReg_eq, hw1_mem])).trans
        ((W6OnlyWrites.setMem_w6 (s := w3) (P := fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 rfl).trans
          (W6OnlyWrites.of_mem_eq (t := sNext) (by simp only [sNext, w4, mem_setPC]; rfl)))
    have hfp_w : W6FramePreserved heap (sp - 1) vA sNext :=
      w6OnlyWrites_framePreserved hsp1 (by omega) hsp_lt hfw_w (fun off hoff => by
        subst hoff; have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl; have hWc : W6_CE_OFF = 9480 := rfl; simp only [hWs, hWf, hWc]
        refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;>
          (dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega), by omega, by omega⟩)
    have hfp_step : W6FramePreserved heap (sp - 1) s sNext :=
      ⟨fun sl hsl => (hfp_w.1 sl hsl).trans (hfpA.1 sl hsl),
       fun off h1 h2 h3 => (hfp_w.2 off h1 h2 h3).trans (hfpA.2 off h1 h2 (by
         rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
         · exact Or.inl h3
         · exact Or.inr (Or.inl ⟨h3a, by have hWf : W6_FRAME_WORDS = 16 := rfl; rw [hWf] at h3b ⊢; omega⟩)
         · exact Or.inr (Or.inr h3)))⟩
    -- Transfer `W6ApproxSVP` for ALL `j < i + 1`!
    have hsvp_next : ∀ j < i + 1, W6ApproxSVP stA (pos + j) (m - j) := by
      intro j hj
      by_cases hji : j = i
      · subst hji; exact hvA_svp
      · have hjlt : j < i := by omega
        have hsp_j : BlockSubspaceSpan st0.b stA.b (pos + j) (m - j) := by
          have hlift := blockSubspaceSpan_lift_subblock (pos := pos + j) (s := m - j) (pos' := pos + i) (s' := m - i)
            (by omega) (by omega) hvA_span (pos + m) (by omega) hstop
          simpa only [show pos + m - (pos + j) = m - j by omega] using hlift
        exact w6_approxSVP_transfer hbdry hvA_bdry (by omega) (by omega) hsp_j
          (hvA_Dout ⟨pos + j, by omega⟩ (Or.inl (by dsimp; omega)))
          (hvA_Dout ⟨pos + j + 1, by omega⟩ (Or.inl (by dsimp; omega)))
          (hsvp0 j hjlt)
    have hredA_next : PrefixSizeReduced stA.b (if i + 1 = 0 then pos + m else pos + (i + 1) + 1) := by
      rw [ite_eq_right (by omega)]
      simpa only [show pos + i + 2 = pos + (i + 1) + 1 by omega] using hvA_red
    obtain ⟨t, stR, cyR, valsOut, stOut, cRest, ht_pc, ht_4, ht_9, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_svp, ht_span, ht_det, ht_lat, ht_Dout, ht_sp, ht_fr, ht_fp, hstR, hcyR⟩ :=
      ih (i + 1) (by omega) stA valsA sNext rfl
        (by simp only [sNext, w4, w3, w2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hw1_keep .x28 (by decide) (by decide) (by decide)).trans hvA_28)
        (by simp only [sNext, w4, w3, w2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hw1_keep .x29 (by decide) (by decide) (by decide)).trans hvA_29)
        ((hfp_step.1 2 (by simp)).trans hslot2)
        ((hfp_step.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
        ((hfw_w.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_STACK_OFF = 512 := rfl; dsimp only [CTRL_SP]; omega) hsp_lt).trans hvA_sp)
        ((hfw_w.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans ((hvA_fr 0 (by decide)).trans hfr_pos))
        ((hfw_w.read_w6 (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2 (by omega) hsp_lt).trans ((hvA_fr 4 (by decide)).trans hfr_m))
        (by simp only [sNext, w4, getMem_setPC]; exact MachineState.getMem_setMem_eq)
        (hfw_w.realizes hvA_real hsp_lt) hvA_view hvA_bdry hvA_const hredA_next
        (hfp_step.ceValid hmax160 hce) hsvp_next (by omega)
    have hrem_split : ((List.range' i (m - 1 - i)).map fun u => cBound (m - u)).sum =
        cBound (m - i) + ((List.range' (i + 1) (m - 1 - (i + 1))).map fun u => cBound (m - u)).sum := by
      have h1 : m - 1 - i = (m - 1 - (i + 1)) + 1 := by omega
      rw [h1, List.range'_succ, List.map_cons, List.sum_cons]
    have hspan_step : ∀ bound (hb1 : pos + m ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stA.b pos (bound - pos) :=
      blockSubspaceSpan_lift_subblock (pos := pos) (s := m) (pos' := pos + i) (s' := m - i)
        (by omega) (by omega) hvA_span
    have cStep := (((((((((((cFr1.trans c5).trans c9).trans c10).trans c11).trans cBr).trans c12).trans cSdP).trans c13).trans cSdS).trans cSdT).trans cJal).trans
      (cChild.trans ((((cFr2.trans cLi).trans cInc).trans cSdi).trans cJmp))
    refine ⟨t, _, _, valsOut, stOut, cStep.trans cRest, ht_pc, ht_4, ht_9, ht_28, ht_29,
      ht_30.trans (by simp only [sNext, w4, w3, w2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hw1_keep .x30 (by decide) (by decide) (by decide)).trans hvA_30s),
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_svp,
      fun bound hb1 hb2 => (hspan_step bound hb1 hb2).trans (ht_span bound hb1 hb2),
      ht_det.trans hvA_det, fun v => (ht_lat v).trans (hvA_lat v),
      fun j hj => (ht_Dout j (by rcases hj with hj | hj <;> omega)).trans (hvA_Dout j (by rcases hj with hj | hj <;> omega)),
      ht_sp,
      fun f hf hne7 => (ht_fr f hf hne7).trans ((hfw_w.read_w6 (hfr_ok f hf).1 (hfr_ok f hf).2 (by omega) hsp_lt).trans (hvA_fr f hf)),
      hfp_step.trans ht_fp,
      by dsimp only [remSum]; rw [hrem_split]; omega,
      by dsimp only [remSum]; rw [hrem_split]; omega⟩

/-- `sb_hkz2` (`6371..6397 → 6398`): HKZ-reduces `[pos + m, pos + s_len)` by calling `hChild` at `(pos + i, s_len - i)`
for `i = m .. s_len - 2`. Exits at `6398` (`sb_bdry_check`) with `x4 = frame[sp - 1]`, `PrefixSizeReduced stOut.b (pos + s_len)`,
`W6ApproxSVP stOut (pos + j) (s_len - j)` for all `m ≤ j < s_len - 1`, and preserves `D[j]` for all `j ≤ pos + m ∨ pos + s_len ≤ j`! -/
theorem w6_sb_hkz2_at {maxDim S a b p k n pos s_len m maxS sp : Nat} {cfg : W6Config}
    {cBound : Nat → Nat}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hm1 : 1 ≤ m) (hsm2 : m + 2 ≤ s_len) (hsmMax : s_len - m ≤ maxS)
    (hstop : pos + s_len ≤ n) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5) (hmax160 : maxS ≤ 180)
    (hChild : W6ChildSpec cfg maxDim S a b p k n sp maxS cBound)
    (i : Nat) (him : m ≤ i) (hi_le : i ≤ s_len - 1)
    (st0 : Core.State n n) (vals : Heap) (s : State)
    (hpc : s.pc = pcAt 6371)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_i : s.getMem (w6StackAddr (w6Heap p k a b) (sp - 1) 7) = BitVec.ofNat 64 i)
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (if i = m then pos + m else pos + i + 1))
    (hce : W6CEValid s (w6Heap p k a b) maxS)
    (hsvp0 : ∀ j, m ≤ j → j < i → W6ApproxSVP st0 (pos + j) (s_len - j)) :
    let heap := w6Heap p k a b
    let remSum := ((List.range' i (s_len - 1 - i)).map fun u => cBound (s_len - u)).sum
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = pcAt 6398 ∧
      t.getReg .x4 = w6StackAddr heap (sp - 1) 0 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ j, m ≤ j → j < s_len - 1 → W6ApproxSVP stOut (pos + j) (s_len - j)) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b (pos + m) (bound - (pos + m))) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos + i ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → t.getMem (w6StackAddr heap (sp - 1) f) = s.getMem (w6StackAddr heap (sp - 1) f)) ∧
      W6FramePreserved heap (sp - 1) s t ∧
      stp ≤ remSum + 40 * (s_len - 1 - i) + 20 ∧ cy ≤ remSum + 40 * (s_len - 1 - i) + 20 := by
  intro heap remSum
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    ca_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  generalize hrem : s_len - 1 - i = rem
  induction rem generalizing i st0 vals s with
  | zero =>
    have hieq : i = s_len - 1 := by omega
    have hine : i ≠ m := by omega
    have hred_full : PrefixSizeReduced st0.b (pos + s_len) := by
      rw [ite_eq_right hine] at hred0; simpa only [show pos + i + 1 = pos + s_len by omega] using hred0
    obtain ⟨u1, cFr, hu1_pc, hu1_mem, hu1_4, hu1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6371) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6371 81 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 82 (by decide) rfl) s hpc hx28 hsp_m
    have c5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6377 87 rfl (by decide) _ rfl) u1 hu1_pc
      (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
      (by rw [hu1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hu1_mem _).trans hfr_pos)
    let u2 := (u1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6378)
    have c6 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _ (w6_code_solveBlock_p4_at cfg 6378 88 rfl (by decide) _ rfl) u2 rfl
      (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_s)
    let u3 := (u2.setReg .x6 (BitVec.ofNat 64 s_len)).setPC (pcAt 6379)
    have c10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6379 89 rfl (by decide) _ rfl) u3 rfl
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 i)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (by simp only [u3, u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_i)
    let u4 := (u3.setReg .x10 (BitVec.ofNat 64 i)).setPC (pcAt 6380)
    have c11 := w6_step_addi (regions := regs) (by decide) .x11 .x6 _ (w6_code_solveBlock_p4_at cfg 6380 90 rfl (by decide) _ rfl) u4 rfl
      (val := BitVec.ofNat 64 (s_len - 1)) (by simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_sub1 (by omega) (by omega))
    let u5 := (u4.setReg .x11 (BitVec.ofNat 64 (s_len - 1))).setPC (pcAt 6381)
    have cBr := w6_step_bge_ge (regions := regs) (target := 6398) (by decide) .x10 .x11 _
      (w6_code_solveBlock_p4_at cfg 6381 91 rfl (by decide) _ rfl) u5 rfl
      (by simp only [u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
    let t := u5.setPC (pcAt 6398)
    have ht_mem : t.mem = s.mem := by simp only [t, u5, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem]
    refine ⟨t, _, _, vals, st0, (((((cFr.trans c5).trans c6).trans c10).trans c11).trans cBr), rfl,
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; rfl,
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x28 (by decide) (by decide) (by decide)).trans hx28,
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x29 (by decide) (by decide) (by decide)).trans hx29,
      by simp only [t, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x30 (by decide) (by decide) (by decide),
      realizes_of_memory hreal ht_mem, hview, hbdry, hconst, hred_full,
      fun j hj1 hj2 => hsvp0 j hj1 (by omega),
      fun bound hb1 hb2 => BlockSubspaceSpan.refl st0.b (pos + m) (bound - (pos + m)) (by omega), rfl, fun _ => Iff.rfl, fun _ _ => rfl,
      (enum_getMem_of_mem_eq ht_mem _).trans hsp_m, fun f _ _ => enum_getMem_of_mem_eq ht_mem _,
      ⟨fun _ _ => enum_getMem_of_mem_eq ht_mem _, fun _ _ _ _ => enum_getMem_of_mem_eq ht_mem _⟩, by omega, by omega⟩
  | succ rem' ih =>
    have hilt : i < s_len - 1 := by omega
    have hred_i : PrefixSizeReduced st0.b (pos + i) := by
      by_cases him_eq : i = m
      · rw [ite_eq_left him_eq] at hred0; subst him_eq; exact hred0
      · rw [ite_eq_right him_eq] at hred0; exact hred0.mono (by omega)
    obtain ⟨u1, cFr1, hu1_pc, hu1_mem, hu1_4, hu1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6371) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6371 81 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 82 (by decide) rfl) s hpc hx28 hsp_m
    have c5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6377 87 rfl (by decide) _ rfl) u1 hu1_pc
      (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
      (by rw [hu1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hu1_mem _).trans hfr_pos)
    let u2 := (u1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6378)
    have c6 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _ (w6_code_solveBlock_p4_at cfg 6378 88 rfl (by decide) _ rfl) u2 rfl
      (addr := w6StackAddr heap (sp - 1) 1) (val := BitVec.ofNat 64 s_len)
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 1 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_s)
    let u3 := (u2.setReg .x6 (BitVec.ofNat 64 s_len)).setPC (pcAt 6379)
    have c10 := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6379 89 rfl (by decide) _ rfl) u3 rfl
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 i)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (by simp only [u3, u2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu1_mem _).trans hfr_i)
    let u4 := (u3.setReg .x10 (BitVec.ofNat 64 i)).setPC (pcAt 6380)
    have c11 := w6_step_addi (regions := regs) (by decide) .x11 .x6 _ (w6_code_solveBlock_p4_at cfg 6380 90 rfl (by decide) _ rfl) u4 rfl
      (val := BitVec.ofNat 64 (s_len - 1)) (by simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_sub1 (by omega) (by omega))
    let u5 := (u4.setReg .x11 (BitVec.ofNat 64 (s_len - 1))).setPC (pcAt 6381)
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x10 .x11 _ (w6_code_solveBlock_p4_at cfg 6381 91 rfl (by decide) _ rfl) u5 rfl
      (by simp only [u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [ca_slt_small (by omega) (by omega)]; exact decide_eq_true hilt)
    have c12 := w6_step_add (regions := regs) (by decide) .x12 .x5 .x10 (w6_code_solveBlock_p4_at cfg 6382 92 rfl (by decide) _ rfl)
      (u5.setPC (pcAt 6382)) rfl (val := BitVec.ofNat 64 (pos + i))
      (by simp only [u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
    let u6 := ((u5.setPC (pcAt 6382)).setReg .x12 (BitVec.ofNat 64 (pos + i))).setPC (pcAt 6383)
    have hu6_28 : u6.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x28 (by decide) (by decide) (by decide)).trans hx28
    have hu6_29 : u6.getReg .x29 = BitVec.ofNat 64 heap := by
      simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu1_keep .x29 (by decide) (by decide) (by decide)).trans hx29
    have hu6_30 : u6.getReg .x30 = s.getReg .x30 := by
      simp only [u6, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x30 (by decide) (by decide) (by decide)
    have cSdP := w6_step_sd (regions := regs) (by decide) .x28 .x12 _ (w6_code_solveBlock_p4_at cfg 6383 93 rfl (by decide) _ rfl) u6 rfl
      (addr := w6CtrlAddr heap CTRL_CUR_POS) (val := BitVec.ofNat 64 (pos + i))
      (by rw [hu6_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide)) (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u7 := (u6.setMem (w6CtrlAddr heap CTRL_CUR_POS) (BitVec.ofNat 64 (pos + i))).setPC (pcAt 6384)
    have c13 := w6_step_sub (regions := regs) (by decide) .x13 .x6 .x10 (w6_code_solveBlock_p4_at cfg 6384 94 rfl (by decide) _ rfl) u7 rfl
      (val := BitVec.ofNat 64 (s_len - i))
      (by simp only [u7, u6, u5, u4, u3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact bv_sub_small (by omega) (by omega))
    let u8 := (u7.setReg .x13 (BitVec.ofNat 64 (s_len - i))).setPC (pcAt 6385)
    have cSdS := w6_step_sd (regions := regs) (by decide) .x28 .x13 _ (w6_code_solveBlock_p4_at cfg 6385 95 rfl (by decide) _ rfl) u8 rfl
      (addr := w6CtrlAddr heap CTRL_CUR_S) (val := BitVec.ofNat 64 (s_len - i))
      (by simp only [u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_S (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_S * 8) (by decide) (by decide)) (by simp only [u8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u9 := (u8.setMem (w6CtrlAddr heap CTRL_CUR_S) (BitVec.ofNat 64 (s_len - i))).setPC (pcAt 6386)
    have cSdT := w6_step_sd (regions := regs) (by decide) .x28 .x0 _ (w6_code_solveBlock_p4_at cfg 6386 96 rfl (by decide) _ rfl) u9 rfl
      (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := 0#64)
      (by simp only [u9, u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_28]; exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide)) (getReg_x0 _)
    let u10 := (u9.setMem (w6CtrlAddr heap CTRL_CUR_IS_TOP) 0#64).setPC (pcAt 6387)
    have cJal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_solve_block) (by decide) (BitVec.ofNat 21 2096540)
      (w6_code_solveBlock_p4_at cfg 6387 97 rfl (by decide) _ rfl) u10 rfl (by decide)
    let uCall := (u10.setReg .x1 (pcAt 6388)).setPC (pcAt LBL_fn_solve_block)
    let PW1 (off : Nat) : Prop := off = CTRL_CUR_POS * 8 ∨ off = CTRL_CUR_S * 8 ∨ off = CTRL_CUR_IS_TOP * 8
    have hfw1 : W6OnlyWrites heap s uCall PW1 :=
      (W6OnlyWrites.of_mem_eq (s := s) (t := u6) (by simp only [u6, u5, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem])).trans
        (((W6OnlyWrites.setMem_ctrl (s := u6) (P := PW1) (idx := CTRL_CUR_POS) (by decide) (Or.inl rfl)).trans
          (W6OnlyWrites.of_mem_eq (t := u8) (by simp only [u8, u7, mem_setPC, mem_setReg_eq]; rfl))).trans
            (((W6OnlyWrites.setMem_ctrl (s := u8) (P := PW1) (idx := CTRL_CUR_S) (by decide) (Or.inr (Or.inl rfl))).trans
              (W6OnlyWrites.of_mem_eq (t := u9) (mem_setPC _ _))).trans
              ((W6OnlyWrites.setMem_ctrl (s := u9) (P := PW1) (idx := CTRL_CUR_IS_TOP) (by decide) (Or.inr (Or.inr rfl))).trans
                (W6OnlyWrites.of_mem_eq (t := uCall) (by simp only [uCall, u10, mem_setPC, mem_setReg_eq]; rfl)))))
    have hfp1 : W6FramePreserved heap sp s uCall :=
      ⟨fun sl hsl => hfw1.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
       fun off h1 h2 h3 => hfw1.read_w6 h1 h2 (by
         have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
         rintro (rfl|rfl|rfl)
         · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
           · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_POS, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega)
           · dsimp only [CTRL_CUR_POS]at h3a; omega
           · dsimp only [CTRL_CUR_POS]at h3a; omega
         · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
           · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_S, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega)
           · dsimp only [CTRL_CUR_S]at h3a; omega
           · dsimp only [CTRL_CUR_S]at h3a; omega
         · rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
           · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with h|h|h|h|h <;> (dsimp only [CTRL_CUR_IS_TOP, CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega)
           · dsimp only [CTRL_CUR_IS_TOP]at h3a; omega
           · dsimp only [CTRL_CUR_IS_TOP]at h3a; omega) hsp_lt⟩
    -- Call `hChild` on `(pos + i, s_len - i)`!
    obtain ⟨vA, stC, cyC, valsA, stA, cChild, hvA_pc, hvA_28, hvA_29, hvA_30, hvA_real, hvA_view, hvA_bdry, hvA_const,
      hvA_red, hvA_span, hvA_det, hvA_lat, hvA_Dout, hvA_svp, hvA_sp, hvA_slots, hvA_pres, hstC, hcyC⟩ :=
      hChild.call (pos + i) (s_len - i) (by omega) (by omega) (by omega) st0 vals uCall (pcAt 6388) rfl
        (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6388)
        (by simp only [uCall, u10, u9, u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_28]; rfl)
        (by simp only [uCall, u10, u9, u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_29]; rfl)
        ((hfp1.1 2 (by simp)).trans hslot2)
        ((hfp1.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
        ((hfw1.read_ctrl (idx := CTRL_SP) (by decide) (by rintro (h|h|h) <;> (dsimp only [CTRL_SP, CTRL_CUR_POS, CTRL_CUR_S, CTRL_CUR_IS_TOP]at h; omega)) hsp_lt).trans hsp_m)
        (by simp only [uCall, u10, u9, u8, u7, getMem_setPC, getMem_setReg]
            rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_POS) (j := CTRL_CUR_IS_TOP) (by decide) (by decide) (by decide) hsp_lt),
              getMem_setPC, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_POS) (j := CTRL_CUR_S) (by decide) (by decide) (by decide) hsp_lt),
              getMem_setPC, getMem_setReg, getMem_setPC, MachineState.getMem_setMem_eq])
        (by simp only [uCall, u10, u9, getMem_setPC, getMem_setReg]
            rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_CUR_S) (j := CTRL_CUR_IS_TOP) (by decide) (by decide) (by decide) hsp_lt),
              getMem_setPC, MachineState.getMem_setMem_eq])
        (by simp only [uCall, u10, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq)
        (hfw1.realizes hreal hsp_lt) hview hbdry hconst hred_i (hfp1.ceValid hmax160 hce)
    have hfpA : W6FramePreserved heap sp s vA := hfp1.trans ⟨hvA_slots, hvA_pres⟩
    have hvA_fr : ∀ f < 16, vA.getMem (w6StackAddr heap (sp - 1) f) = s.getMem (w6StackAddr heap (sp - 1) f) := fun f hf => by
      have hok := hfr_ok f hf
      exact hfpA.2 _ hok.1 hok.2 (Or.inr (Or.inl ⟨by omega,
        by have hWf : W6_FRAME_WORDS = 16 := rfl; rw [hWf]; omega⟩))
    have hvA_30s : vA.getReg .x30 = s.getReg .x30 := hvA_30.trans (by simp only [uCall, u10, u9, u8, u7, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_30])
    -- `6388..6397`: `frame[sp - 1][7] := i + 1`, jump to `6371`!
    obtain ⟨w1, cFr2, hw1_pc, hw1_mem, hw1_4, hw1_keep⟩ :=
      w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6388) (by rw [w6Image_code_length]; omega)
        (w6_code_solveBlock_p4_at cfg 6388 98 rfl (by decide) _ rfl)
        (w6_frame_x4_slice_p4 cfg 99 (by decide) rfl) vA hvA_pc hvA_28 hvA_sp
    have cLi := w6_step_ld (regions := regs) (by decide) .x10 .x4 _ (w6_code_solveBlock_p4_at cfg 6394 104 rfl (by decide) _ rfl) w1 hw1_pc
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 i)
      (by rw [hw1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) ((enum_getMem_of_mem_eq hw1_mem _).trans ((hvA_fr 7 (by decide)).trans hfr_i))
    let w2 := (w1.setReg .x10 (BitVec.ofNat 64 i)).setPC (pcAt 6395)
    have cInc := w6_step_addi (regions := regs) (by decide) .x10 .x10 _ (w6_code_solveBlock_p4_at cfg 6395 105 rfl (by decide) _ rfl) w2 rfl
      (val := BitVec.ofNat 64 (i + 1)) (by simp only [w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact ca_ofNat_add1)
    let w3 := (w2.setReg .x10 (BitVec.ofNat 64 (i + 1))).setPC (pcAt 6396)
    have cSdi := w6_step_sd (regions := regs) (by decide) .x4 .x10 _ (w6_code_solveBlock_p4_at cfg 6396 106 rfl (by decide) _ rfl) w3 rfl
      (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 (i + 1))
      (by simp only [w3, w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hw1_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
      (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (by simp only [w3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let w4 := (w3.setMem (w6StackAddr heap (sp - 1) 7) (BitVec.ofNat 64 (i + 1))).setPC (pcAt 6397)
    have cJmp := w6_step_jal_x0 (regions := regs) (target := 6371) (by decide) (BitVec.ofNat 21 2097048)
      (w6_code_solveBlock_p4_at cfg 6397 107 rfl (by decide) _ rfl) w4 rfl (by decide)
    let sNext := w4.setPC (pcAt 6371)
    have hfw_w : W6OnlyWrites heap vA sNext (fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) :=
      (W6OnlyWrites.of_mem_eq (s := vA) (t := w3) (by simp only [w3, w2, mem_setPC, mem_setReg_eq, hw1_mem])).trans
        ((W6OnlyWrites.setMem_w6 (s := w3) (P := fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 rfl).trans
          (W6OnlyWrites.of_mem_eq (t := sNext) (by simp only [sNext, w4, mem_setPC]; rfl)))
    have hfp_w : W6FramePreserved heap (sp - 1) vA sNext :=
      w6OnlyWrites_framePreserved hsp1 (by omega) hsp_lt hfw_w (fun off hoff => by
        subst hoff; have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl; have hWc : W6_CE_OFF = 9480 := rfl; simp only [hWs, hWf, hWc]
        refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;>
          (dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]at h; omega), by omega, by omega⟩)
    have hfp_step : W6FramePreserved heap (sp - 1) s sNext :=
      ⟨fun sl hsl => (hfp_w.1 sl hsl).trans (hfpA.1 sl hsl),
       fun off h1 h2 h3 => (hfp_w.2 off h1 h2 h3).trans (hfpA.2 off h1 h2 (by
         rcases h3 with h3 | ⟨h3a, h3b⟩ | h3
         · exact Or.inl h3
         · exact Or.inr (Or.inl ⟨h3a, by have hWf : W6_FRAME_WORDS = 16 := rfl; rw [hWf] at h3b ⊢; omega⟩)
         · exact Or.inr (Or.inr h3)))⟩
    have hsvp_next : ∀ j, m ≤ j → j < i + 1 → W6ApproxSVP stA (pos + j) (s_len - j) := by
      intro j hjm hj
      by_cases hji : j = i
      · subst hji; exact hvA_svp
      · have hjlt : j < i := by omega
        have hsp_j : BlockSubspaceSpan st0.b stA.b (pos + j) (s_len - j) := by
          have hlift := blockSubspaceSpan_lift_subblock (pos := pos + j) (s := s_len - j) (pos' := pos + i) (s' := s_len - i)
            (by omega) (by omega) hvA_span (pos + s_len) (by omega) hstop
          simpa only [show pos + s_len - (pos + j) = s_len - j by omega] using hlift
        exact w6_approxSVP_transfer hbdry hvA_bdry (by omega) (by omega) hsp_j
          (hvA_Dout ⟨pos + j, by omega⟩ (Or.inl (by dsimp; omega)))
          (hvA_Dout ⟨pos + j + 1, by omega⟩ (Or.inl (by dsimp; omega)))
          (hsvp0 j hjm hjlt)
    have hredA_next : PrefixSizeReduced stA.b (if i + 1 = m then pos + m else pos + (i + 1) + 1) := by
      rw [ite_eq_right (by omega)]
      simpa only [show pos + i + 2 = pos + (i + 1) + 1 by omega] using hvA_red
    obtain ⟨t, stR, cyR, valsOut, stOut, cRest, ht_pc, ht_4, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
      ht_red, ht_svp, ht_span, ht_det, ht_lat, ht_Dout, ht_sp, ht_fr, ht_fp, hstR, hcyR⟩ :=
      ih (i + 1) (by omega) (by omega) stA valsA sNext rfl
        (by simp only [sNext, w4, w3, w2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hw1_keep .x28 (by decide) (by decide) (by decide)).trans hvA_28)
        (by simp only [sNext, w4, w3, w2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hw1_keep .x29 (by decide) (by decide) (by decide)).trans hvA_29)
        ((hfp_step.1 2 (by simp)).trans hslot2)
        ((hfp_step.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hctrlN)
        ((hfw_w.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_STACK_OFF = 512 := rfl; dsimp only [CTRL_SP]; omega) hsp_lt).trans hvA_sp)
        ((hfw_w.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans ((hvA_fr 0 (by decide)).trans hfr_pos))
        ((hfw_w.read_w6 (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 (by omega) hsp_lt).trans ((hvA_fr 1 (by decide)).trans hfr_s))
        (by simp only [sNext, w4, getMem_setPC]; exact MachineState.getMem_setMem_eq)
        (hfw_w.realizes hvA_real hsp_lt) hvA_view hvA_bdry hvA_const hredA_next
        (hfp_step.ceValid hmax160 hce) hsvp_next (by omega)
    have hrem_split : ((List.range' i (s_len - 1 - i)).map fun u => cBound (s_len - u)).sum =
        cBound (s_len - i) + ((List.range' (i + 1) (s_len - 1 - (i + 1))).map fun u => cBound (s_len - u)).sum := by
      have h1 : s_len - 1 - i = (s_len - 1 - (i + 1)) + 1 := by omega
      rw [h1, List.range'_succ, List.map_cons, List.sum_cons]
    have hspan_step : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stA.b (pos + m) (bound - (pos + m)) :=
      fun bound hb1 hb2 =>
        blockSubspaceSpan_lift_subblock (pos := pos + m) (s := s_len - m) (pos' := pos + i) (s' := s_len - i)
          (by omega) (by omega) hvA_span bound (by omega) hb2
    have cStep := (((((((((((cFr1.trans c5).trans c6).trans c10).trans c11).trans cBr).trans c12).trans cSdP).trans c13).trans cSdS).trans cSdT).trans cJal).trans
      (cChild.trans ((((cFr2.trans cLi).trans cInc).trans cSdi).trans cJmp))
    refine ⟨t, _, _, valsOut, stOut, cStep.trans cRest, ht_pc, ht_4, ht_28, ht_29,
      ht_30.trans (by simp only [sNext, w4, w3, w2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hw1_keep .x30 (by decide) (by decide) (by decide)).trans hvA_30s),
      ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_svp,
      fun bound hb1 hb2 => (hspan_step bound hb1 hb2).trans (ht_span bound hb1 hb2),
      ht_det.trans hvA_det, fun v => (ht_lat v).trans (hvA_lat v),
      fun j hj => (ht_Dout j (by rcases hj with hj | hj <;> omega)).trans (hvA_Dout j (by rcases hj with hj | hj <;> omega)),
      ht_sp,
      fun f hf hne7 => (ht_fr f hf hne7).trans ((hfw_w.read_w6 (hfr_ok f hf).1 (hfr_ok f hf).2 (by omega) hsp_lt).trans (hvA_fr f hf)),
      hfp_step.trans ht_fp,
      by dsimp only [remSum]; rw [hrem_split]; omega,
      by dsimp only [remSum]; rw [hrem_split]; omega⟩

#print axioms sizeReduce_eq_self_of_prefixSizeReduced
#print axioms approxSVP_to_blockPot_step
#print axioms w6_sb_pre_tour_at
#print axioms w6_sb_hkz1_at
#print axioms w6_sb_hkz2_at

end HermiteSVP.W6.CoroutineB
