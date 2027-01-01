import Submission.W6.W6ExecPrepBase
import Submission.W6.W6ExecLocalSpan
import Submission.W6.W6EuclidMath
import Submission.W6.W6BlockMath

/-!
# Lightweight Shared Interface Leaf (`W6ChildSpec`)

Factors the pure definitions (`W6ApproxSVP`, `W6ChildSpec`, `W6FramePreserved`, `blockPot`) and
the three pure-math/Cell lemmas (`eu_init_constants`, `eu_prefixSizeReduced_of_pref_row`,
`eu_sizeReduce_prefix`) out of `W6CoroutineB1`, `W6CoroutineB2`, and `W6ExecEuclid` into a tiny
leaf depending ONLY on `W6ExecPrepBase`, `W6ExecLocalSpan`, `W6EuclidMath`, and `W6BlockMath`.

This decouples `W6EntryPre` and `W14DualExecNested → Math → SvpA → SvpB → Hkz` from the heavy
`W6ExecEnum*` / `W6ExecEuclid*` / `W6Coroutine*` branches, cutting ~600s off the cold build
critical path with zero proof or statement changes.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.CoroutineA

open HermiteSVP.Lll LLLBounds

noncomputable abbrev caBSq {n : Nat} (st0 : Core.State n n) (pos : Nat) : Nat → ℝ :=
  fun j => if hj : pos + j + 1 ≤ n then
    ((D st0 ⟨pos + j + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + j, by omega⟩ : Int) : ℝ) else 1

noncomputable abbrev caMu {n : Nat} (st0 : Core.State n n) (pos : Nat) : Nat → Nat → ℝ :=
  fun j i => if hj : pos + j < n then if hi : pos + i < n then
    ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st0.b) ⟨pos + j, hj⟩ ⟨pos + i, hi⟩ : Rat) : ℝ) else 0 else 0

end HermiteSVP.W6.CoroutineA

namespace HermiteSVP.W6.CoroutineB

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecLocal HermiteSVP.W6.ExecLocalSpan
open HermiteSVP.W6.ExecPrep HermiteSVP.W6.BlockMath

/-- Convenience shorthand for the `(1 + 1/16384)`-approximate SVP property at `(pos, s)`. -/
def W6ApproxSVP {n : Nat} (st : Core.State n n) (pos s : Nat) : Prop :=
  ∀ (hstop : pos + s ≤ n) (v : Fin s → Int) (hnz : ∃ r : Fin s, v r ≠ 0),
    ((D st ⟨pos + 1, by obtain ⟨r, _⟩ := hnz; have := r.isLt; omega⟩ : Int) : ℝ) /
      ((D st ⟨pos, by omega⟩ : Int) : ℝ) ≤
      (1 + (1 : ℝ) / 16384) * (projectedNormSq st.b pos (pos + s) (fun u => v ⟨u.1, by omega⟩) : ℝ)


/-- Abstract recursive specification for `fn_solve_block` (`LBL_fn_solve_block = 6234`) with `isTop = false`,
stack depth `sp`, and block sizes `2 ≤ s_c ≤ maxS`! -/
structure W6ChildSpec (cfg : W6Config) (maxDim S a b p k n sp maxS : Nat) (cBound : Nat → Nat) : Prop where
  call : ∀ (pos_c s_c : Nat) (hs2 : 2 ≤ s_c) (hsMax : s_c ≤ maxS) (hstop : pos_c + s_c ≤ n)
      (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word),
      s.pc = pcAt LBL_fn_solve_block →
      s.getReg .x1 = retPC → retPC &&& ~~~1#64 = retPC →
      s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) →
      s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) →
      s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n →
      s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n →
      s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp →
      s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos_c →
      s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_S) = BitVec.ofNat 64 s_c →
      s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_IS_TOP) = 0#64 →
      Realizes s (w6Heap cfg p k a b) vals →
      Controller64.NativeView (project vals) st0 →
      TargetBounds.Boundary st0 →
      CellLovasz64.Constants vals →
      PrefixSizeReduced st0.b pos_c →
      W6CEValid s (w6Heap cfg p k a b) maxS →
      ∃ t stp cy valsOut stOut,
        let heap := w6Heap cfg p k a b
        Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
        t.pc = retPC ∧
        t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        t.getReg .x29 = BitVec.ofNat 64 heap ∧
        t.getReg .x30 = s.getReg .x30 ∧
        Realizes t heap valsOut ∧
        Controller64.NativeView (project valsOut) stOut ∧
        TargetBounds.Boundary stOut ∧
        CellLovasz64.Constants valsOut ∧
        PrefixSizeReduced stOut.b (pos_c + 2) ∧
        (∀ bound (hb1 : pos_c + s_c ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos_c (bound - pos_c)) ∧
        Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
        (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
        (∀ j : Fin (n + 1), (j.1 ≤ pos_c ∨ pos_c + s_c ≤ j.1) → D stOut j = D st0 j) ∧
        W6ApproxSVP stOut pos_c s_c ∧
        t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
        (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
        (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
          (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
           (208 ≤ off ∧ off < W6_STACK_OFF + sp * W6_FRAME_WORDS * 8) ∨
           (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
          t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
        stp ≤ cBound s_c ∧ cy ≤ cBound s_c

/-- Helper: frame preservation predicate for everything outside frame `sp` (`< sp` frames, outer ctrl, CE table). -/
def W6FramePreserved (heap sp : Nat) (s t : State) : Prop :=
  (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
  (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
    (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
     (208 ≤ off ∧ off < W6_STACK_OFF + sp * W6_FRAME_WORDS * 8) ∨
     (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
    t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off))

theorem W6FramePreserved.trans {heap sp : Nat} {s u t : State}
    (h1 : W6FramePreserved heap sp s u) (h2 : W6FramePreserved heap sp u t) :
    W6FramePreserved heap sp s t :=
  ⟨fun sl hsl => (h2.1 sl hsl).trans (h1.1 sl hsl), fun off ha hb hc => (h2.2 off ha hb hc).trans (h1.2 off ha hb hc)⟩

/-- Helper: `W6FramePreserved` preserves `W6CEValid`! -/
theorem W6FramePreserved.ceValid {heap sp beta : Nat} {s t : State}
    (h : W6FramePreserved heap sp s t) (hbeta : beta ≤ 180) (hce : W6CEValid s heap beta) :
    W6CEValid t heap beta := by
  intro r hr1 hr2
  have h1 : W6_CE_OFF + r * 8 + 8 ≤ W6_EXTRA_BYTES := by have := w6_extra_bytes_val; have : W6_CE_OFF = 9480 := rfl; omega
  have h2 : (W6_CE_OFF + r * 8) % 8 = 0 := by have : W6_CE_OFF = 9480 := rfl; omega
  have h3 : W6_CE_OFF ≤ W6_CE_OFF + r * 8 ∧ W6_CE_OFF + r * 8 < W6_B_OFF := by
    have : W6_CE_OFF = 9480 := rfl; have : W6_B_OFF = 10928 := rfl; omega
  exact (h.2 _ h1 h2 (Or.inr (Or.inr h3))).trans (hce r hr1 hr2)

/-- Helper: `W6FramePreserved` preserves W14 control words `w6Ctrl[26..63]` (`[208, 512)`). -/
theorem W6FramePreserved.w14Ctrl {heap sp idx : Nat} {s t : State}
    (h : W6FramePreserved heap sp s t) (hlo : 26 ≤ idx) (hhi : idx < 64) :
    t.getMem (w6CtrlAddr heap idx) = s.getMem (w6CtrlAddr heap idx) := by
  rw [w6CtrlAddr_eq]
  exact h.2 (idx * 8) (by have := w6_extra_bytes_val; omega) (by omega)
    (Or.inr (Or.inl ⟨by omega, by have : W6_STACK_OFF = 512 := rfl; omega⟩))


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


end HermiteSVP.W6.CoroutineB

namespace HermiteSVP.W6.ExecEuclid

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds LLLGeometry
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell HermiteSVP.W6.ExecLocal

/-- `Initializer64.plan n` never modifies `.constant` cells, so `CellLovasz64.Constants` is preserved. -/
theorem eu_init_constants {n : Nat} (values : Heap) (hconst : CellLovasz64.Constants values) :
    CellLovasz64.Constants (executeCalls ((Initializer64.plan n).map liftCall) values) := by
  have hpres : ∀ (calls : List Initializer64.Call) (v : Heap) (idx : Nat),
      executeCalls (calls.map liftCall) v ⟨.constant, idx⟩ = v ⟨.constant, idx⟩ := by
    intro calls; induction calls with
    | nil => intro _ _; rfl
    | cons call rest ih =>
      intro v idx
      change executeCalls (rest.map liftCall) (executeCall v (liftCall call)) ⟨.constant, idx⟩ = v ⟨.constant, idx⟩
      rw [ih _ idx]
      have hne : (⟨.constant, idx⟩ : Cell) ≠ (liftCall call).target := by
        rw [lift_target]; cases call.target <;> intro h <;> cases congrArg Cell.kind h
      unfold executeCall CellHeap64.assign
      rw [if_neg hne]
  exact ⟨(hpres _ _ 3).trans hconst.1, (hpres _ _ 2).trans hconst.2⟩

theorem eu_prefixSizeReduced_of_pref_row {n pos lim : Nat} {b0 bFinal : Hex.Matrix Int n n}
    (hind0 : b0.independent) (hindF : bFinal.independent)
    (hlim : pos ≤ lim) (hred0 : PrefixSizeReduced b0 lim) (hpref : ∀ r : Fin n, r.1 < pos → bFinal.row r = b0.row r) :
    PrefixSizeReduced bFinal pos := by
  have hgs_eq : ∀ k (hkn : k < n), k < pos →
      Submission.W6.EuclidMath.gsVec bFinal ⟨k, hkn⟩ = Submission.W6.EuclidMath.gsVec b0 ⟨k, hkn⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkn hkpos
      have hmu_lt : ∀ j (hj : j < k),
          Submission.W6.EuclidMath.gsMu bFinal ⟨k, hkn⟩ ⟨j, by omega⟩ =
          Submission.W6.EuclidMath.gsMu b0 ⟨k, hkn⟩ ⟨j, by omega⟩ := fun j hj => by
        rw [← Submission.W6.EuclidMath.gsCoord_castRow hindF ⟨k, hkn⟩ ⟨j, by omega⟩,
          ← Submission.W6.EuclidMath.gsCoord_castRow hind0 ⟨k, hkn⟩ ⟨j, by omega⟩]
        unfold Submission.W6.EuclidMath.gsCoord Submission.W6.EuclidMath.castRow Submission.W6.EuclidMath.gsNormSq
        rw [hpref ⟨k, hkn⟩ hkpos, ih j hj (by omega) (by omega)]
      apply _root_.Vector.ext; intro col hcol
      let cFin : Fin n := ⟨col, hcol⟩
      have hF := Submission.W6.EuclidMath.castRow_eq_sum_gsVec bFinal ⟨k, hkn⟩ cFin
      have h0 := Submission.W6.EuclidMath.castRow_eq_sum_gsVec b0 ⟨k, hkn⟩ cFin
      have hcast : (Submission.W6.EuclidMath.castRow bFinal ⟨k, hkn⟩)[cFin] =
          (Submission.W6.EuclidMath.castRow b0 ⟨k, hkn⟩)[cFin] := by
        unfold Submission.W6.EuclidMath.castRow; rw [hpref ⟨k, hkn⟩ hkpos]
      have hsplit : ∀ (M : Hex.Matrix Int n n),
          (∑ j : Fin n, Submission.W6.EuclidMath.gsMu M ⟨k, hkn⟩ j * (Submission.W6.EuclidMath.gsVec M j)[cFin]) =
          (Submission.W6.EuclidMath.gsVec M ⟨k, hkn⟩)[cFin] +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k),
            Submission.W6.EuclidMath.gsMu M ⟨k, hkn⟩ j * (Submission.W6.EuclidMath.gsVec M j)[cFin] := fun M => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨k, hkn⟩)]
        have hdiag : Submission.W6.EuclidMath.gsMu M ⟨k, hkn⟩ ⟨k, hkn⟩ = 1 :=
          Hex.GramSchmidt.Int.coeffs_diag M k hkn
        rw [hdiag, one_mul]; congr 1
        refine (Finset.sum_subset (fun j hj => Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by have := (Finset.mem_filter.mp hj).2; dsimp; omega), Finset.mem_univ j⟩)
          (fun j hj1 hj2 => by
            have hne : j.1 ≠ k := fun h => (Finset.mem_erase.mp hj1).1 (Fin.ext h)
            have hge : ¬ j.1 < k := fun h => hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
            have hup : Submission.W6.EuclidMath.gsMu M ⟨k, hkn⟩ j = 0 :=
              Hex.GramSchmidt.Int.coeffs_upper M k j.1 hkn j.isLt (by omega)
            rw [hup, zero_mul])).symm
      rw [hsplit bFinal] at hF; rw [hsplit b0] at h0
      have hsum_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k),
            Submission.W6.EuclidMath.gsMu bFinal ⟨k, hkn⟩ j * (Submission.W6.EuclidMath.gsVec bFinal j)[cFin]) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k),
            Submission.W6.EuclidMath.gsMu b0 ⟨k, hkn⟩ j * (Submission.W6.EuclidMath.gsVec b0 j)[cFin]) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
        rw [hmu_lt j.1 hjk, ih j.1 hjk j.isLt (by omega)]
      change (Submission.W6.EuclidMath.gsVec bFinal ⟨k, hkn⟩)[cFin] =
        (Submission.W6.EuclidMath.gsVec b0 ⟨k, hkn⟩)[cFin]
      linarith only [hF, h0, hcast, hsum_eq]
  intro i j hi hin hji
  have hmu : Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bFinal) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ =
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ := by
    change Submission.W6.EuclidMath.gsMu bFinal ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ =
      Submission.W6.EuclidMath.gsMu b0 ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩
    rw [← Submission.W6.EuclidMath.gsCoord_castRow hindF ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩,
      ← Submission.W6.EuclidMath.gsCoord_castRow hind0 ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩]
    unfold Submission.W6.EuclidMath.gsCoord Submission.W6.EuclidMath.castRow Submission.W6.EuclidMath.gsNormSq
    rw [hpref ⟨i, hin⟩ hi, hgs_eq j (Nat.lt_trans hji hin) (by omega)]
  change 4 * Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bFinal) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ *
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bFinal) ⟨i, hin⟩ ⟨j, Nat.lt_trans hji hin⟩ ≤ 1
  rw [hmu]
  exact hred0 i j (by omega) hin hji

theorem eu_sizeReduce_prefix {n : Nat} (st : Core.State n n) (hbdry : TargetBounds.Boundary st)
    (row : Fin n) (hpre : PrefixSizeReduced st.b row.val) :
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


end HermiteSVP.W6.ExecEuclid
