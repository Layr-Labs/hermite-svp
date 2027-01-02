import Submission.W6.W6ExecCell
import Submission.W6.W6AluFast

/-!
# Wave-6 `fn_call_hexlll`, `fn_local_lll`, and `fn_test_lovasz34` Execution (`W6ExecLocal`)

Proves exact execution, mathematical invariants, W6 extra memory preservation, and cycle bounds for:
1. `w6_call_hexlll_at` (`LBL_fn_call_hexlll = 3663`): full global `HexLLL` (`988 → 2989`) from ANY
   `TargetBounds.Boundary st0` (no `EntryBound 2^{544}` needed!), restoring global
   `Hex.isLLLReduced st1.b (99/100) (1/2)` with monotonically non-increasing `D st1 j ≤ D st0 j`!
2. `w6_local_lll_at` (`LBL_fn_local_lll = 3669`): local LLL on `[lo..hi)` from ANY
   `TargetBounds.Boundary st0` + `PrefixSizeReduced st0.b lo`, achieving `PrefixSizeReduced st1.b hi`,
   local `δ = 99/100` Lovász on `(lo, hi)`, unchanged `D j` outside `(lo, hi)`, and monotone `D j ≤ D0 j`!
3. `w6_test_lovasz34_at` (`LBL_fn_test_lovasz34 = 3698`): exact arbitrary-precision `δ = 3/4`
   Lovász test (`4 * (D_{row+1} * D_{row-1} + ν_{row,row-1}^2) < 3 * D_{row}^2`) using 9
   `CellInvoke64` calls + exact canonical negative-zero-safe `CellNegative64` sign check!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecLocal

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell

/-! ## Section 1: Pure Math Helpers for `PrefixSizeReduced`, `Lovasz`, and `D` Monotonicity -/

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
        simp only [show ¬ row.val - 1 = row.val by omega, show row.val - 1 = row.val - 1 from rfl,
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

private theorem lovasz_to_rat {n : Nat} (st : Core.State n n) (hbdry : TargetBounds.Boundary st)
    (row : Fin n) (hpos : 0 < row.val) (hlov : LLLBounds.Lovasz st row hpos) :
    let km1 : Fin n := ⟨row.val - 1, by omega⟩
    let μ := Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs st.b) row km1
    (99 / 100 : Rat) * Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis st.b) km1 ≤
      Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis st.b) row +
        μ * μ * Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis st.b) km1 := by
  have h1 := HexLLLTheory.lovasz_check_iff_isLLLReduced_pair st row.val row.isLt hpos
    hbdry.valid hbdry.independent (δ := (99 : Rat) / 100) (by norm_num) (by norm_num)
  have hden : ((99 : Rat) / 100).den = 100 := by norm_num
  have hnum : ((99 : Rat) / 100).num = 99 := by norm_num
  have hcond : Int.ofNat ((99 : Rat) / 100).den *
      (Int.ofNat (st.d.get ⟨row.val + 1, Nat.succ_lt_succ row.isLt⟩) *
        Int.ofNat (st.d.get ⟨row.val - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le row.val 1) row.isLt)⟩) +
        ((st.ν.getRow ⟨row.val, row.isLt⟩).get ⟨row.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le row.val 1) row.isLt⟩) ^ 2) ≥
      ((99 : Rat) / 100).num * (Int.ofNat (st.d.get ⟨row.val, Nat.lt_succ_of_lt row.isLt⟩) ^ 2) := by
    rw [hden, hnum]
    exact hlov
  exact h1.mp hcond

/-! ## Section 2: `w6_call_hexlll_at` (`LBL_fn_call_hexlll = 3663`) from ANY `TargetBounds.Boundary` -/

private structure HexLLLInvData {n : Nat} (st0 : Core.State n n) (values : Heap) (k passes swaps : Nat) where
  st : Core.State n n
  view : Controller64.NativeView (project values) st
  boundary : TargetBounds.Boundary st
  reduced : Hex.prefixLLLReduced st.b k (99 / 100)
  const : CellLovasz64.Constants values
  pos_le : 1 ≤ k ∧ k ≤ n
  passes_le : passes ≤ 2 * swaps + k - 1
  pot_prog : (100 : Int) ^ swaps * LLLBounds.loopPotential st ≤
             (99 : Int) ^ swaps * LLLBounds.loopPotential st0
  det_mono : ∀ j : Fin (n + 1), D st j ≤ D st0 j
  full_det : Hex.GramSchmidt.Int.gramDet st.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl
  lattice : ∀ v, Hex.Matrix.memLattice st.b v ↔ Hex.Matrix.memLattice st0.b v

private def HexLLLInv {n : Nat} (st0 : Core.State n n) (values : Heap) (k passes swaps : Nat) : Prop :=
  Nonempty (HexLLLInvData st0 values k passes swaps)

/-- Complete execution spec for `fn_call_hexlll` (`LBL_fn_call_hexlll = 3663`) starting from ANY
`TargetBounds.Boundary st0` (NO `EntryBound` needed!). -/
theorem w6_call_hexlll_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n : Nat) (values : Heap) (st0 : Core.State n n) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_call_hexlll)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hn1 : 1 ≤ n) (hsmall : n ≤ 1024)
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hview : Controller64.NativeView (project values) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants values) :
    ∃ (t : State) (steps cycles : Nat) (values1 : Heap) (st1 : Core.State n n),
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 n ∧
      Realizes t (w6Heap cfg p k a b) values1 ∧
      Controller64.NativeView (project values1) st1 ∧
      TargetBounds.Boundary st1 ∧
      Hex.isLLLReduced st1.b (99 / 100) (1 / 2) ∧
      CellLovasz64.Constants values1 ∧
      (∀ j : Fin (n + 1), D st1 j ≤ D st0 j) ∧
      Hex.GramSchmidt.Int.gramDet st1.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice st1.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress (w6Heap cfg p k a b) slot) = s.getMem (slotAddress (w6Heap cfg p k a b) slot)) ∧
      W6ExtraPreservedExcept (w6Heap cfg p k a b) s t [CTRL_MODE, CTRL_RET_PC, CTRL_PHASE] ∧
      steps ≤ 12 * CellOuter64.nativeBudget + 16 ∧
      cycles ≤ 12 * CellOuter64.nativeBudget + 16 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let tregs := some (w6TightRegs cfg p k a b)
  have hf := hs.layout_facts hkp hp
  -- 6-instr wrapper entry (`3663..3668` → `988`)
  have c0 := w6_step_sd (regions := regs) (by decide) .x28 .x1 _ (w6_code_wrappers_at cfg 3663 22 rfl (by decide) _ rfl)
    s hpc (addr := w6CtrlAddr heap CTRL_RET_PC) (val := retPC) (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_RET_PC (by decide))
    (hs.w6_rw hkp hp (off := CTRL_RET_PC * 8) (by decide) (by decide)) hx1
  let s1 := s.setMem (w6CtrlAddr heap CTRL_RET_PC) retPC
  have c1 := w6_step_sd (regions := regs) (by decide) .x28 .x0 _ (w6_code_wrappers_at cfg 3664 23 rfl (by decide) _ rfl)
    (s1.setPC (pcAt 3664)) rfl (addr := w6CtrlAddr heap CTRL_MODE) (val := 0#64)
    (by rw [getReg_setPC, getReg_setMem, hx28]; exact w6_ctrl_addr_eq heap CTRL_MODE (by decide))
    (hs.w6_rw hkp hp (off := CTRL_MODE * 8) (by decide) (by decide)) rfl
  let s2 := s1.setMem (w6CtrlAddr heap CTRL_MODE) 0#64
  have c2 := w6_step_addi (regions := regs) (by decide) .x2 .x0 _ (w6_code_wrappers_at cfg 3665 24 rfl (by decide) _ rfl)
    (s2.setPC (pcAt 3665)) rfl (val := 1#64) (by rw [getReg_x0]; decide)
  have c3 := w6_step_sd (regions := regs) (by decide) .x28 .x2 _ (w6_code_wrappers_at cfg 3666 25 rfl (by decide) _ rfl)
    ((s2.setReg .x2 1#64).setPC (pcAt 3666)) rfl (addr := w6CtrlAddr heap CTRL_PHASE) (val := 1#64)
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setMem, hx28]; exact w6_ctrl_addr_eq heap CTRL_PHASE (by decide))
    (hs.w6_rw hkp hp (off := CTRL_PHASE * 8) (by decide) (by decide)) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  let s4 := (s2.setReg .x2 1#64).setMem (w6CtrlAddr heap CTRL_PHASE) 1#64
  have hctrlN4 : s4.getMem (w6CtrlAddr heap CTRL_N) = BitVec.ofNat 64 n := by
    simp only [s4, s2, s1]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_N) (j := CTRL_PHASE) (by decide) (by decide) (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_N) (j := CTRL_MODE) (by decide) (by decide) (by decide) hf.2.2.2.1),
      getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_N) (j := CTRL_RET_PC) (by decide) (by decide) (by decide) hf.2.2.2.1)]
    exact hctrlN
  have c4 := w6_step_ld (regions := regs) (by decide) .x30 .x28 _ (w6_code_wrappers_at cfg 3667 26 rfl (by decide) _ rfl)
    (s4.setPC (pcAt 3667)) rfl (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
    (by rw [getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide), getReg_setMem, getReg_setMem, hx28]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
    (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by rw [getMem_setPC]; exact hctrlN4)
  let s5 := s4.setReg .x30 (BitVec.ofNat 64 n)
  have c5 := w6_step_jal_x0 (regions := regs) (target := 988) (by decide) (BitVec.ofNat 21 2086432)
    (w6_code_wrappers_at cfg 3668 27 rfl (by decide) _ rfl) (s5.setPC (pcAt 3668)) rfl (by decide)
  let sEnt := s5.setPC (pcAt 988)
  have cPre : Cps (w6Image cfg) regs s sEnt 6 6 := by
    have p1 := cps_chain c0 c1 rfl
    have p2 := cps_chain p1 c2 (by rw [setPC_setMem_comm, setPC_overwrite])
    have p3 := cps_chain p2 c3 (by rw [setPC_setReg_comm, setPC_overwrite])
    have p4 := cps_chain p3 c4 (by rw [setPC_setMem_comm, setPC_overwrite])
    exact cps_finish (cps_chain p4 c5 (by rw [setPC_setReg_comm, setPC_overwrite])) (by rw [setPC_overwrite]) rfl rfl
  -- Build callbacks for `HexLLLInv st0`
  have hcb : CellOuter64.Callbacks tregs heap n CapacityBudget.phaseCap CapacityBudget.swapCap (HexLLLInv st0) := by
    constructor
    · intro vals row pass sw stM hinv hpos hinside _ live nbrs hrl hpcM
      obtain ⟨inv⟩ := hinv
      let rFin : Fin n := ⟨row, hinside⟩
      have hps := CellPhaseSafety64.phase_safe_realized vals inv.st rFin hsmall inv.view inv.boundary inv.reduced stM heap hrl
      have hpv := CellReductionRow64.phase_native vals inv.st rFin hsmall inv.view
      have hpb := inv.boundary.phase hsmall rFin
      have hpc3 := CellPersistent64.phase_constants vals n row inv.const
      have hct : CellSafety64.Digits (CellReductionRow64.phase vals n row CellLovasz64.constantThree) 1 := by
        rw [hpc3.1]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
      have hcf : CellSafety64.Digits (CellReductionRow64.phase vals n row CellLovasz64.constantFifty) 1 := by
        rw [hpc3.2]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
      have hls := CellLovaszSafety64.native_safe (CellReductionRow64.phase vals n row)
        (inv.st.sizeReduce row) rFin hpos hsmall hpv hpb hct hcf
      obtain ⟨tM, stp, cyc, res, sB, cB⟩ := CellPhase64Executable.run_at tregs heap n row vals stM hpcM live.base
        hsmall hinside live.index nbrs.next nbrs.previous live.size hrl hf.2.2.2.2 (hs.tight_ports hkp hp) hps hls
      have caps := CapacityBudget.phase_bounds n row hsmall (by unfold CapacityBudget.cutoff; omega)
      exact ⟨tM, stp, cyc, res, sB.trans caps.1, cB.trans caps.2⟩
    · intro vals row pass sw stM hinv hpos hinside _ live nbrs hrl hpcM hneg
      obtain ⟨inv⟩ := hinv
      let rFin : Fin n := ⟨row, hinside⟩
      have hpv := CellReductionRow64.phase_native vals inv.st rFin hsmall inv.view
      have hpb := inv.boundary.phase hsmall rFin
      have hpc3 := CellPersistent64.phase_constants vals n row inv.const
      have hmv := CellLovasz64.native_view (CellReductionRow64.phase vals n row) row (inv.st.sizeReduce row) hpv
      have hgd := (CellLovasz64.negative_iff_swap (CellReductionRow64.phase vals n row) row hpc3).mp hneg
      rw [hpv.lovasz_classical _ _ rFin hpos] at hgd
      have hst : 100 * (D (inv.st.sizeReduce row) rFin.succ * D (inv.st.sizeReduce row) (Hex.GramSchmidt.prevRow rFin hpos).castSucc +
          Nu (inv.st.sizeReduce row) rFin (Hex.GramSchmidt.prevRow rFin hpos) ^ 2) <
          99 * (D (inv.st.sizeReduce row) rFin.castSucc) ^ 2 := lt_of_not_ge (decide_eq_false_iff_not.mp hgd)
      have hss := CellSwapSafety64.swap_safe (CellOuter64.measured vals n row) (inv.st.sizeReduce row) rFin hpos hsmall hmv hpb hst
      obtain ⟨tM, stp, cyc, res, sB, cB⟩ := CellSwap64Execution.run_at tregs heap n row (CellOuter64.measured vals n row)
        stM hpcM live.base hsmall hpos hinside live.index nbrs.next nbrs.previous live.size hrl hf.2.2.2.2 (hs.tight_ports hkp hp) hss
      have caps := CapacityBudget.swap_bounds n row hsmall hpos hinside
      exact ⟨tM, stp, cyc, res, sB.trans caps.1, cB.trans caps.2⟩
    · intro vals row pass sw hinv hpos hinside _
      obtain ⟨inv⟩ := hinv
      let rFin : Fin n := ⟨row, hinside⟩
      let red := CellReductionRow64.phase vals n row
      have hpv := CellReductionRow64.phase_native vals inv.st rFin hsmall inv.view
      have hpb := inv.boundary.phase hsmall rFin
      have hpc3 := CellPersistent64.phase_constants vals n row inv.const
      have hmv := CellLovasz64.native_view red row (inv.st.sizeReduce row) hpv
      have hmc3 := CellPersistent64.lovasz_constants red row hpc3
      have hpot_sr : LLLBounds.loopPotential (inv.st.sizeReduce row) = LLLBounds.loopPotential inv.st :=
        LLLBounds.phase_potential inv.st row
      by_cases hneg : CellOuter64.negative (CellOuter64.measured vals n row)
      · simp only [CellOuter64.nextHeap, CellOuter64.nextIndex, CellOuter64.swapBit, ite_eq_left hneg]
        have hgd := (CellLovasz64.negative_iff_swap red row hpc3).mp hneg
        rw [hpv.lovasz_classical _ _ rFin hpos] at hgd
        have hnotlov : ¬ LLLBounds.Lovasz (inv.st.sizeReduce row) rFin hpos := decide_eq_false_iff_not.mp hgd
        have hst : 100 * (D (inv.st.sizeReduce row) rFin.succ * D (inv.st.sizeReduce row) (Hex.GramSchmidt.prevRow rFin hpos).castSucc +
            Nu (inv.st.sizeReduce row) rFin (Hex.GramSchmidt.prevRow rFin hpos) ^ 2) <
            99 * (D (inv.st.sizeReduce row) rFin.castSucc) ^ 2 := lt_of_not_ge hnotlov
        have hcon := TargetIterationBounds.swap_contraction hpb rFin hpos hnotlov
        refine ⟨⟨(inv.st.sizeReduce row).swapStep row, CellSwap64.native _ _ rFin hpos hsmall hmv,
          hpb.swap rFin hpos hst,
          Hex.Internal.LLLState.swapStep_prefixLLLReduced (inv.st.sizeReduce row) row (99 / 100)
            (Hex.Internal.LLLState.sizeReduce_prefixLLLReduced inv.st row (99 / 100) inv.reduced),
          CellPersistent64.swap_constants _ n row hmc3, ⟨by omega, by omega⟩,
          by have := inv.passes_le; have := inv.pos_le; omega, ?_, ?_, ?_, ?_⟩⟩
        · calc (100 : Int) ^ (sw + 1) * LLLBounds.loopPotential ((inv.st.sizeReduce row).swapStep row)
              = (100 : Int) ^ sw * (100 * LLLBounds.loopPotential ((inv.st.sizeReduce row).swapStep row)) := by ring
            _ ≤ (100 : Int) ^ sw * (99 * LLLBounds.loopPotential (inv.st.sizeReduce row)) :=
                mul_le_mul_of_nonneg_left hcon.le (by positivity)
            _ = 99 * ((100 : Int) ^ sw * LLLBounds.loopPotential inv.st) := by rw [hpot_sr]; ring
            _ ≤ 99 * ((99 : Int) ^ sw * LLLBounds.loopPotential st0) :=
                mul_le_mul_of_nonneg_left inv.pot_prog (by norm_num)
            _ = _ := by ring
        · intro j
          by_cases hj : j.val = row
          · have hjeq : j = rFin.castSucc := Fin.ext hj
            rw [hjeq]
            have hdrop := swapStep_D_lt_of_fail (inv.st.sizeReduce row) hpb rFin hpos hst
            have h1 : D ((inv.st.sizeReduce row).swapStep row) rFin.castSucc ≤ D (inv.st.sizeReduce row) rFin.castSucc := by
              have hd0 : (0 : Int) < D (inv.st.sizeReduce row) rFin.castSucc := (hpb.determinant rFin.castSucc).1
              change 100 * D ((inv.st.sizeReduce row).swapStep row) rFin.castSucc < 99 * D (inv.st.sizeReduce row) rFin.castSucc at hdrop
              omega
            exact h1.trans (by rw [sizeReduce_D_eq]; exact inv.det_mono _)
          · rw [swapStep_D_eq_of_ne (inv.st.sizeReduce row) rFin hpos j hj, sizeReduce_D_eq]
            exact inv.det_mono j
        · exact (TargetHermite.swap_fullDet _ row).trans ((TargetHermite.phase_fullDet _ row inv.boundary.valid).trans inv.full_det)
        · intro v; exact (Hex.Internal.LLLState.swapStep_memLattice_iff _ row v).trans
            ((Hex.Internal.LLLState.sizeReduce_memLattice_iff _ row v).trans (inv.lattice v))
      · simp only [CellOuter64.nextHeap, CellOuter64.nextIndex, CellOuter64.swapBit, ite_eq_right hneg, Nat.add_zero]
        have hlov : LLLBounds.Lovasz (inv.st.sizeReduce row) rFin hpos := by
          by_contra hnf
          have hgd := (CellLovasz64.negative_iff_swap red row hpc3).mpr (by rw [hpv.lovasz_classical _ _ rFin hpos, decide_eq_false_iff_not]; exact hnf)
          exact hneg hgd
        have hred' : Hex.prefixLLLReduced (inv.st.sizeReduce row).b (row + 1) (99 / 100) :=
          Hex.prefixLLLReduced.advance hinside
            (Hex.Internal.LLLState.sizeReduce_prefixLLLReduced inv.st row (99 / 100) inv.reduced)
            (fun j hj => Hex.Internal.LLLState.sizeReduce_size_reduced inv.st row hinside inv.boundary.valid inv.boundary.independent j hj)
            (fun _ => lovasz_to_rat (inv.st.sizeReduce row) hpb rFin hpos hlov)
        refine ⟨⟨inv.st.sizeReduce row, hmv, hpb, hred', hmc3, ⟨by omega, by omega⟩, by have := inv.passes_le; omega,
          by rw [hpot_sr]; exact inv.pot_prog, fun j => by rw [sizeReduce_D_eq]; exact inv.det_mono j,
          (TargetHermite.phase_fullDet _ row inv.boundary.valid).trans inv.full_det,
          fun v => (Hex.Internal.LLLState.sizeReduce_memLattice_iff _ row v).trans (inv.lattice v)⟩⟩
  have hterm : ∀ vals row pass sw, HexLLLInv st0 vals row pass sw → pass < 80514847742 := by
    intro vals row pass sw hinv
    obtain ⟨inv⟩ := hinv
    have hsw := TargetIterationBounds.swap_count_bound sw (LLLBounds.loopPotential inv.st)
      (LLLBounds.loopPotential st0) (TargetIterationBounds.potential_positive inv.boundary)
      (TargetIterationBounds.potential_bound hbdry hsmall) inv.pot_prog
    have := inv.passes_le; have := inv.pos_le.2; omega
  have hinitInv : HexLLLInv st0 values 1 0 0 :=
    ⟨⟨st0, hview, hbdry, Hex.prefixLLLReduced_one st0.b (99 / 100), hconst, ⟨le_rfl, hn1⟩, by omega,
      le_rfl, fun _ => le_rfl, rfl, fun _ => Iff.rfl⟩⟩
  have hsEnt_29 : sEnt.getReg .x29 = BitVec.ofNat 64 heap := by
    simp only [sEnt, s5, s4, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_setMem]; exact hx29
  have hsEnt_30 : sEnt.getReg .x30 = BitVec.ofNat 64 n := by
    simp only [sEnt, s5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hsEnt_slot_kept : ∀ slot ∈ ([0, 1, 2] : List Nat), sEnt.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot) := by
    intro slot hmem
    have hsl : slot < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    simp only [sEnt, s5, s4, s2, s1, getMem_setPC, getMem_setReg]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_PHASE) (by decide) hsl hf.2.2.2.1).symm, getMem_setReg,
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_MODE) (by decide) hsl hf.2.2.2.1).symm,
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RET_PC) (by decide) hsl hf.2.2.2.1).symm]
  have hsEnt_real : Realizes sEnt heap values := by
    have r1 := realizes_setMem_w6Ctrl hreal (idx := CTRL_RET_PC) (v := retPC) (by decide) hf.2.2.2.1
    have r2 := realizes_setMem_w6Ctrl r1 (idx := CTRL_MODE) (v := 0#64) (by decide) hf.2.2.2.1
    have r3 := realizes_setMem_w6Ctrl (realizes_of_memory r2 (mem_setReg_eq s2 .x2 1#64)) (idx := CTRL_PHASE) (v := 1#64) (by decide) hf.2.2.2.1
    exact realizes_of_memory r3 (by simp only [sEnt, s5, mem_setPC, mem_setReg_eq]; rfl)
  obtain ⟨u, uS, uC, used, switched, uExec, uRes, uPC, uDone, uCtrls⟩ := CellOuter64.complete_at hcb hterm
    values sEnt hinitInv hn1 hsmall rfl hsEnt_29 hsEnt_30 ((hsEnt_slot_kept 2 (by simp)).trans hslot2)
    hsEnt_real hf.2.2.2.2 (hs.tight_ports hkp hp)
  have hsEnt_mode : sEnt.getMem (w6CtrlAddr heap CTRL_MODE) = 0#64 := by
    simp only [sEnt, s5, s4, s2, getMem_setPC, getMem_setReg]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_MODE) (j := CTRL_PHASE) (by decide) (by decide) (by decide) hf.2.2.2.1),
      getMem_setReg]; exact MachineState.getMem_setMem_eq
  obtain ⟨uS', uC', cHex, hHexS, hHexC, hHexFrame⟩ :=
    w6_transport_hexlll hs hkp hp rfl hsEnt_29 hsEnt_mode uExec uPC
  have hu29 : u.getReg .x29 = BitVec.ofNat 64 heap := uRes.live.base
  have hu30 : u.getReg .x30 = BitVec.ofNat 64 n := uRes.live.dimension
  have hu_phase : u.getMem (w6CtrlAddr heap CTRL_PHASE) = 1#64 := by
    rw [w6CtrlAddr_eq]
    have hfr := hHexFrame (w6Addr heap (CTRL_PHASE * 8)) (w6Addr_outside_tightRegs (off := CTRL_PHASE * 8) (by decide) (by decide) hf.2.2.2.1)
    rw [hfr, ← w6CtrlAddr_eq]
    simp only [sEnt, s5, s4, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq
  have hu_ret : u.getMem (w6CtrlAddr heap CTRL_RET_PC) = retPC := by
    rw [w6CtrlAddr_eq]
    have hfr := hHexFrame (w6Addr heap (CTRL_RET_PC * 8)) (w6Addr_outside_tightRegs (off := CTRL_RET_PC * 8) (by decide) (by decide) hf.2.2.2.1)
    rw [hfr, ← w6CtrlAddr_eq]
    simp only [sEnt, s5, s4, s2, s1, getMem_setPC, getMem_setReg]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_RET_PC) (j := CTRL_PHASE) (by decide) (by decide) (by decide) hf.2.2.2.1),
      getMem_setReg, getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_RET_PC) (j := CTRL_MODE) (by decide) (by decide) (by decide) hf.2.2.2.1)]
    exact MachineState.getMem_setMem_eq
  have cRet := w6_hook_2989_ret hs hkp hp u uPC hu29 hu_phase (by decide) hu_ret hret_even
  have hfinInv0 := uRes.invariant
  rw [uDone, Nat.zero_add, Nat.zero_add] at hfinInv0
  obtain ⟨hfinInv⟩ := hfinInv0
  have hsw_le : switched ≤ 40257423359 := by
    have := TargetIterationBounds.swap_count_bound switched (LLLBounds.loopPotential hfinInv.st)
      (LLLBounds.loopPotential st0) (TargetIterationBounds.potential_positive hfinInv.boundary)
      (TargetIterationBounds.potential_bound hbdry hsmall) hfinInv.pot_prog; omega
  have hus_le : used ≤ 80514847741 := by have := hfinInv.passes_le; omega
  have hstep_b : 10 + uS ≤ CellOuter64.nativeBudget := by
    have hb := uRes.step_bound
    have h1 := Nat.mul_le_mul_right (CapacityBudget.phaseCap + 44) hus_le
    have h2 := Nat.mul_le_mul_right CapacityBudget.swapCap hsw_le
    unfold CellOuter64.nativeBudget; omega
  have hcyc_b : 10 + uC ≤ CellOuter64.nativeBudget := by
    have hb := uRes.cycle_bound
    have h1 := Nat.mul_le_mul_right (CapacityBudget.phaseCap + 44) hus_le
    have h2 := Nat.mul_le_mul_right CapacityBudget.swapCap hsw_le
    unfold CellOuter64.nativeBudget; omega
  refine ⟨_, _, _, _, hfinInv.st, (cPre.trans cHex).trans cRet, rfl,
    by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), getReg_setReg_self _ _ (by decide)],
    by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide)]; exact hu29,
    by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide)]; exact hu30,
    realizes_of_memory uRes.realizes (by simp only [mem_setPC, mem_setReg_eq]),
    hfinInv.view, hfinInv.boundary, Hex.prefixLLLReduced_to_isLLLReduced _ _ hfinInv.reduced,
    hfinInv.const, hfinInv.det_mono, hfinInv.full_det, hfinInv.lattice, ?_, ?_, by omega, by omega⟩
  · intro slot hmem
    simpa only [getMem_setPC, getMem_setReg] using (uCtrls slot hmem).trans (hsEnt_slot_kept slot hmem)
  · intro off hoff hal hnc
    have hfr := hHexFrame (w6Addr heap off) (w6Addr_outside_tightRegs hoff hal hf.2.2.2.1)
    simpa only [getMem_setPC, getMem_setReg] using hfr.trans (by
        simp only [sEnt, s5, s4, s2, s1, getMem_setPC, getMem_setReg]
        rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_PHASE < 64) (hnc CTRL_PHASE (by simp)) hf.2.2.2.1),
          getMem_setReg,
          getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_MODE < 64) (hnc CTRL_MODE (by simp)) hf.2.2.2.1),
          getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_RET_PC < 64) (hnc CTRL_RET_PC (by simp)) hf.2.2.2.1)])

/-! ## Section 3: `w6_local_lll_at` (`LBL_fn_local_lll = 3669`) -/

private structure LocalLLLInvData {n : Nat} (st0 : Core.State n n) (lo hi : Nat)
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

private def LocalLLLInv {n : Nat} (st0 : Core.State n n) (lo hi : Nat)
    (values : Heap) (row swaps : Nat) : Prop :=
  Nonempty (LocalLLLInvData st0 lo hi values row swaps)

/-- Budget per `fn_local_lll` call (well under `2^{88}` cycles!). -/
def localLLLBudget : Nat :=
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
theorem w6_local_lll_at {maxDim S a b p k : Nat} {cfg : W6Config}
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
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress (w6Heap cfg p k a b) slot) = s.getMem (slotAddress (w6Heap cfg p k a b) slot)) ∧
      W6ExtraPreservedExcept (w6Heap cfg p k a b) s t [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE] ∧
      steps ≤ localLLLBudget ∧
      cycles ≤ localLLLBudget := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  let changed : List Nat := [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_TMP2, CTRL_RA_SAVE]
  -- Helper: loop induction from `3677` (`lll_loop`) with measure `M = 2 * (40257423360 - swaps) + (hi - row)`!
  have hloop : ∀ (M : Nat) (row swaps : Nat) (vals : Heap) (u : State),
      2 * (40257423360 - swaps) + (hi - row) ≤ M →
      LocalLLLInv st0 lo hi vals row swaps →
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
          inv.full_det, inv.lattice, fun _ _ => by simp only [u2, getMem_setPC, getMem_setReg], fun _ _ _ _ => by simp only [u2, getMem_setPC, getMem_setReg],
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
            (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), if_pos hneg, getReg_x0]; decide) (by decide)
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
            have p2 := cps_chain p1 cLdK (by simp only [u5, if_pos hneg, setPC_overwrite])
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
          have hnextInv : LocalLLLInv st0 lo hi (CellSwap64.state measured n row) nextRow (swaps + 1) := by
            have hrb := inv.row_bounds
            refine ⟨⟨(inv.st.sizeReduce row).swapStep row, CellSwap64.native _ _ rFin hrow_pos hsmall hmv,
              hpb.swap rFin hrow_pos hst, CellPersistent64.swap_constants _ n row hmc3, ⟨by dsimp only [nextRow]; omega, by dsimp only [nextRow]; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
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
            obtain ⟨t, tS, tC, vals1, st1, cRest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, htSB, htCB⟩ :=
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
              h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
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
            obtain ⟨t, tS, tC, vals1, st1, cRest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, htSB, htCB⟩ :=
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
              h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩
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
            (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), if_neg hneg]; rfl)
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
            have p2 := cps_chain p1 cLd (by simp only [u5, if_neg hneg, setPC_overwrite])
            have p3 := cps_chain p2 cInc (by rw [setPC_setReg_comm, setPC_overwrite])
            have p4 := cps_chain p3 cSd (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
            exact cps_finish (cps_chain p4 cJmp (by rw [setPC_setMem_comm, setPC_overwrite])) (by rw [setPC_overwrite]) rfl rfl
          have hnextInv : LocalLLLInv st0 lo hi measured (row + 1) swaps := by
            have hrb := inv.row_bounds
            refine ⟨⟨inv.st.sizeReduce row, hmv, hpb, hmc3, ⟨by omega, by omega⟩, hsr_red, ?_,
              by rw [hpot_sr]; exact inv.pot_prog, fun j => by rw [sizeReduce_D_eq]; exact inv.det_mono j,
              fun j hj => by rw [sizeReduce_D_eq]; exact inv.det_out j hj,
              (TargetHermite.phase_fullDet _ row inv.boundary.valid).trans inv.full_det,
              fun v => (Hex.Internal.LLLState.sizeReduce_memLattice_iff _ row v).trans (inv.lattice v)⟩⟩
            intro r hr1 hr2 hrn
            rcases Nat.lt_or_ge r row with hlt | hge
            · exact sizeReduce_lovasz_of_ne inv.st row ⟨r, hrn⟩ (by dsimp only; omega) (by dsimp only; omega) inv.boundary (inv.local_lov r hr1 hlt hrn)
            · have hreq : r = row := by omega
              subst hreq; exact hlov
          obtain ⟨t, tS, tC, vals1, st1, cRest, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, htSB, htCB⟩ :=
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
            h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩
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
      LocalLLLInv st0 lo hi valsMid (lo + 1) 0 ∧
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
          fun _ h1 h2 _ => by omega, le_rfl, fun _ => le_rfl, fun _ _ => rfl, rfl, fun _ => Iff.rfl⟩⟩,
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
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : lo < 2 ^ 64)] at this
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
          fun v => Hex.Internal.LLLState.sizeReduce_memLattice_iff st0 lo v⟩⟩,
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
  obtain ⟨t, lS, lC, vals1, st1, cLoop, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hlSB, hlCB⟩ :=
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
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, ?_, ?_⟩
  · intro slot hm
    have hsl : slot < 64 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    refine (h15 slot hm).trans ?_
    simp only [spLoop, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP2) (by decide) hsl hf.2.2.2.1).symm, getMem_setReg]
    exact hpm_slots slot hm
  · intro off hoff hal hnc
    refine (h16 off hoff hal hnc).trans ?_
    simp only [spLoop, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_TMP2 < 64) (hnc CTRL_TMP2 (by simp only [changed, List.mem_cons, or_true, true_or])) hf.2.2.2.1), getMem_setReg]
    exact hpm_ext off hoff hal hnc
  · unfold localLLLBudget; omega
  · unfold localLLLBudget; omega

/-! ## Section 4: `w6_test_lovasz34_at` (`LBL_fn_test_lovasz34 = 3698`) -/

private theorem wide0_const_val :
    (((BitVec.ofNat 20 17676).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3712)) <<< 12 =
      BitVec.ofNat 64 ((CellReduction64.wide 0).offset + 16) := by decide
private theorem wide1_const_val :
    ((((BitVec.ofNat 20 17685).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2048)) <<< 12) +
      signExtend12 (BitVec.ofNat 12 16) = BitVec.ofNat 64 ((CellReduction64.wide 1).offset + 16) := by decide
private theorem wide2_const_val :
    ((((BitVec.ofNat 20 17693).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 384)) <<< 12) +
      signExtend12 (BitVec.ofNat 12 32) = BitVec.ofNat 64 ((CellReduction64.wide 2).offset + 16) := by decide
private theorem wide3_const_val :
    ((((BitVec.ofNat 20 17702).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2816)) <<< 12) +
      signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 ((CellReduction64.wide 3).offset + 16) := by decide
private theorem detStride_const_val :
    ((BitVec.ofNat 20 69).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2584) =
      BitVec.ofNat 64 Kind.determinant.stride := by decide
private theorem detBase_const_val :
    (((BitVec.ofNat 20 17606).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3328)) <<< 12 =
      BitVec.ofNat 64 (Kind.determinant.base + 16) := by decide
private theorem nuBase_const_val :
    ((BitVec.ofNat 20 148608).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 672) =
      BitVec.ofNat 64 (Kind.nu.base + 16) := by decide

private theorem w6_code_slice_localLLL (cfg : W6Config) (off len : Nat) (hlen : off + len ≤ blkLocalLLL.length)
    (ops : List Instr) (hops : ops = (blkLocalLLL.drop off).take len) :
    ∀ j (hj : j < ops.length), ((w6Image cfg).code[3669 + off + j]?).bind decodeInstruction = some (.base ops[j]) :=
  AluFast.w6_code_slice_of_block cfg 3669 off len blkLocalLLL (w6_code_localLLL_at cfg) hlen ops hops.symm

private def sl_31_9 : List Instr := [
  .ADDI .x2 .x10 (BitVec.ofNat 12 1),
  .LUI .x3 (BitVec.ofNat 20 69),
  .ADDI .x3 .x3 (BitVec.ofNat 12 2584),
  .MUL .x2 .x2 .x3,
  .LUI .x4 (BitVec.ofNat 20 17606),
  .ADDI .x4 .x4 (BitVec.ofNat 12 3328),
  .SLLI .x4 .x4 (BitVec.ofNat 6 12),
  .ADD .x18 .x29 .x4,
  .ADD .x18 .x18 .x2]
private theorem sl_31_9_eq : sl_31_9 = (blkLocalLLL.drop 31).take 9 := by decide

private def sl_40_4 : List Instr := [
  .ADDI .x2 .x10 (BitVec.ofNat 12 4095),
  .MUL .x2 .x2 .x3,
  .ADD .x19 .x29 .x4,
  .ADD .x19 .x19 .x2]
private theorem sl_40_4_eq : sl_40_4 = (blkLocalLLL.drop 40).take 4 := by decide

private def sl_55_10 : List Instr := [
  .SLLI .x2 .x10 (BitVec.ofNat 6 10),
  .ADD .x2 .x2 .x10,
  .ADDI .x2 .x2 (BitVec.ofNat 12 4095),
  .LUI .x3 (BitVec.ofNat 20 69),
  .ADDI .x3 .x3 (BitVec.ofNat 12 2584),
  .MUL .x2 .x2 .x3,
  .LUI .x4 (BitVec.ofNat 20 148608),
  .ADDI .x4 .x4 (BitVec.ofNat 12 672),
  .ADD .x18 .x29 .x4,
  .ADD .x18 .x18 .x2]
private theorem sl_55_10_eq : sl_55_10 = (blkLocalLLL.drop 55).take 10 := by decide

private def sl_115_8 : List Instr := [
  .LUI .x3 (BitVec.ofNat 20 69),
  .ADDI .x3 .x3 (BitVec.ofNat 12 2584),
  .MUL .x2 .x10 .x3,
  .LUI .x4 (BitVec.ofNat 20 17606),
  .ADDI .x4 .x4 (BitVec.ofNat 12 3328),
  .SLLI .x4 .x4 (BitVec.ofNat 6 12),
  .ADD .x18 .x29 .x4,
  .ADD .x18 .x18 .x2]
private theorem sl_115_8_eq : sl_115_8 = (blkLocalLLL.drop 115).take 8 := by decide

private theorem w6_load_wide0 {whole : Image} {regions : Option MemoryRegions} {idx heap : Nat} {rd : Reg}
    (hrd0 : rd ≠ .x0) (hrd5 : rd ≠ .x5) (hrd29 : rd ≠ .x29) (hb : idx + 4 < 2 ^ 40)
    (h0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.LUI .x5 (BitVec.ofNat 20 17676))))
    (h1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (BitVec.ofNat 12 3712))))
    (h2 : (whole.code[idx + 2]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (BitVec.ofNat 6 12))))
    (h3 : (whole.code[idx + 3]?).bind decodeInstruction = some (.base (.ADD rd .x29 .x5)))
    (s : State) (hpc : s.pc = pcAt idx) (hx29 : s.getReg .x29 = BitVec.ofNat 64 heap) :
    Cps whole regions s (((s.setReg .x5 (BitVec.ofNat 64 ((CellReduction64.wide 0).offset + 16))).setReg rd
      ((CellReduction64.wide 0).pointer heap)).setPC (pcAt (idx + 4))) 4 4 := by
  let v0 : Word := ((BitVec.ofNat 20 17676).zeroExtend 32 <<< 12).signExtend 64
  let v1 : Word := v0 + signExtend12 (BitVec.ofNat 12 3712)
  let v2 : Word := BitVec.ofNat 64 ((CellReduction64.wide 0).offset + 16)
  have c0 := w6_step_lui (regions := regions) (by omega) .x5 _ h0 s hpc (val := v0) rfl
  have c1 := w6_step_addi (regions := regions) (by omega) .x5 .x5 _ h1 ((s.setReg .x5 v0).setPC (pcAt (idx + 1))) rfl
    (val := v1) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  have c2 := w6_step_slli (regions := regions) (by omega) .x5 .x5 _ h2 ((s.setReg .x5 v1).setPC (pcAt (idx + 2))) rfl
    (val := v2) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact wide0_const_val)
  have hptr : BitVec.ofNat 64 heap + v2 = (CellReduction64.wide 0).pointer heap := by
    unfold v2 Cell.pointer; rw [← BitVec.ofNat_add, Nat.add_assoc]
  have c3 := w6_step_add (regions := regions) (by omega) rd .x29 .x5 h3 ((s.setReg .x5 v2).setPC (pcAt (idx + 3))) rfl
    (val := (CellReduction64.wide 0).pointer heap) (by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29]; exact hptr)
  have p1 := cps_chain c0 c1 rfl
  have p2 := cps_chain p1 c2 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
  exact cps_finish (cps_chain p2 c3 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]))
    (by rw [setPC_setReg_comm, setPC_overwrite]) rfl rfl

private theorem w6_load_widek {whole : Image} {regions : Option MemoryRegions} {idx heap : Nat} {rd : Reg}
    (widx : Nat) (hi20 : BitVec 20) (lo12 adj12 : BitVec 12)
    (hval : ((((hi20.zeroExtend 32 <<< 12).signExtend 64 + signExtend12 lo12) <<< 12) + signExtend12 adj12) =
      BitVec.ofNat 64 ((CellReduction64.wide widx).offset + 16))
    (hrd0 : rd ≠ .x0) (hrd5 : rd ≠ .x5) (hrd29 : rd ≠ .x29) (hb : idx + 5 < 2 ^ 40)
    (h0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.LUI .x5 hi20)))
    (h1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 lo12)))
    (h2 : (whole.code[idx + 2]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (BitVec.ofNat 6 12))))
    (h3 : (whole.code[idx + 3]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 adj12)))
    (h4 : (whole.code[idx + 4]?).bind decodeInstruction = some (.base (.ADD rd .x29 .x5)))
    (s : State) (hpc : s.pc = pcAt idx) (hx29 : s.getReg .x29 = BitVec.ofNat 64 heap) :
    Cps whole regions s (((s.setReg .x5 (BitVec.ofNat 64 ((CellReduction64.wide widx).offset + 16))).setReg rd
      ((CellReduction64.wide widx).pointer heap)).setPC (pcAt (idx + 5))) 5 5 := by
  let v0 : Word := (hi20.zeroExtend 32 <<< 12).signExtend 64
  let v1 : Word := v0 + signExtend12 lo12
  let v2 : Word := v1 <<< 12
  let v3 : Word := BitVec.ofNat 64 ((CellReduction64.wide widx).offset + 16)
  have c0 := w6_step_lui (regions := regions) (by omega) .x5 _ h0 s hpc (val := v0) rfl
  have c1 := w6_step_addi (regions := regions) (by omega) .x5 .x5 _ h1 ((s.setReg .x5 v0).setPC (pcAt (idx + 1))) rfl
    (val := v1) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])
  have c2 := w6_step_slli (regions := regions) (by omega) .x5 .x5 _ h2 ((s.setReg .x5 v1).setPC (pcAt (idx + 2))) rfl
    (val := v2) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; rfl)
  have c3 := w6_step_addi (regions := regions) (by omega) .x5 .x5 _ h3 ((s.setReg .x5 v2).setPC (pcAt (idx + 3))) rfl
    (val := v3) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact hval)
  have hptr : BitVec.ofNat 64 heap + v3 = (CellReduction64.wide widx).pointer heap := by
    unfold v3 Cell.pointer; rw [← BitVec.ofNat_add, Nat.add_assoc]
  have c4 := w6_step_add (regions := regions) (by omega) rd .x29 .x5 h4 ((s.setReg .x5 v3).setPC (pcAt (idx + 4))) rfl
    (val := (CellReduction64.wide widx).pointer heap) (by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29]; exact hptr)
  have p1 := cps_chain c0 c1 rfl
  have p2 := cps_chain p1 c2 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
  have p3 := cps_chain p2 c3 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
  exact cps_finish (cps_chain p3 c4 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]))
    (by rw [setPC_setReg_comm, setPC_overwrite]) rfl rfl

private theorem w6_load_wide0_ex {whole : Image} {regions : Option MemoryRegions} {idx heap : Nat} {rd : Reg}
    (hrd0 : rd ≠ .x0) (hrd5 : rd ≠ .x5) (hrd29 : rd ≠ .x29) (hb : idx + 4 < 2 ^ 40)
    (h0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.LUI .x5 (BitVec.ofNat 20 17676))))
    (h1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (BitVec.ofNat 12 3712))))
    (h2 : (whole.code[idx + 2]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (BitVec.ofNat 6 12))))
    (h3 : (whole.code[idx + 3]?).bind decodeInstruction = some (.base (.ADD rd .x29 .x5)))
    (s : State) (hpc : s.pc = pcAt idx) (hx29 : s.getReg .x29 = BitVec.ofNat 64 heap) :
    ∃ t, Cps whole regions s t 4 4 ∧ t.pc = pcAt (idx + 4) ∧ t.mem = s.mem ∧
      t.getReg rd = (CellReduction64.wide 0).pointer heap ∧
      (∀ r, r ≠ .x5 → r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, w6_load_wide0 hrd0 hrd5 hrd29 hb h0 h1 h2 h3 s hpc hx29, rfl,
    by simp only [mem_setPC, mem_setReg_eq],
    by rw [getReg_setPC, getReg_setReg_self _ _ hrd0],
    fun r h5 hrd => by rw [getReg_setPC, getReg_setReg_ne _ _ _ hrd.symm, getReg_setReg_ne _ _ _ h5.symm]⟩

private theorem w6_load_widek_ex {whole : Image} {regions : Option MemoryRegions} {idx heap : Nat} {rd : Reg}
    (widx : Nat) (hi20 : BitVec 20) (lo12 adj12 : BitVec 12)
    (hval : ((((hi20.zeroExtend 32 <<< 12).signExtend 64 + signExtend12 lo12) <<< 12) + signExtend12 adj12) =
      BitVec.ofNat 64 ((CellReduction64.wide widx).offset + 16))
    (hrd0 : rd ≠ .x0) (hrd5 : rd ≠ .x5) (hrd29 : rd ≠ .x29) (hb : idx + 5 < 2 ^ 40)
    (h0 : (whole.code[idx]?).bind decodeInstruction = some (.base (.LUI .x5 hi20)))
    (h1 : (whole.code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 lo12)))
    (h2 : (whole.code[idx + 2]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (BitVec.ofNat 6 12))))
    (h3 : (whole.code[idx + 3]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 adj12)))
    (h4 : (whole.code[idx + 4]?).bind decodeInstruction = some (.base (.ADD rd .x29 .x5)))
    (s : State) (hpc : s.pc = pcAt idx) (hx29 : s.getReg .x29 = BitVec.ofNat 64 heap) :
    ∃ t, Cps whole regions s t 5 5 ∧ t.pc = pcAt (idx + 5) ∧ t.mem = s.mem ∧
      t.getReg rd = (CellReduction64.wide widx).pointer heap ∧
      (∀ r, r ≠ .x5 → r ≠ rd → t.getReg r = s.getReg r) :=
  ⟨_, w6_load_widek widx hi20 lo12 adj12 hval hrd0 hrd5 hrd29 hb h0 h1 h2 h3 h4 s hpc hx29, rfl,
    by simp only [mem_setPC, mem_setReg_eq],
    by rw [getReg_setPC, getReg_setReg_self _ _ hrd0],
    fun r h5 hrd => by rw [getReg_setPC, getReg_setReg_ne _ _ _ hrd.symm, getReg_setReg_ne _ _ _ h5.symm]⟩

/-- Exact 7-instruction canonical negative-zero-safe sign check matching `CellNegative64.resultWord`. -/
private theorem w6_sign_check_wide2 {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (values : Heap) (hpc : s.pc = pcAt 3850)
    (hx2 : s.getReg .x2 = (CellReduction64.wide 2).pointer (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      ((((s.setReg .x10 (if values (CellReduction64.wide 2) < 0 then 1#64 else 0#64)).setReg .x3
        (if BitVec.ult 0#64 (CellNegative64.marker s ((CellReduction64.wide 2).pointer (w6Heap cfg p k a b))) then 1#64 else 0#64)).setReg .x4
        (s.getMem ((CellReduction64.wide 2).pointer (w6Heap cfg p k a b)))).setPC (pcAt 3857)) 7 7 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let ptr := (CellReduction64.wide 2).pointer heap
  have hf := hs.layout_facts hkp hp
  have hpl : (CellReduction64.wide 2).placed := by change 2 < 4; decide
  have hports := hs.ext_ports hkp hp
  have hrw_sgn : NormalizedQuotientSafety.ReadWrite (w6Image cfg) regs (ptr - 8) := by
    have := hports.sign (CellReduction64.wide 2) hpl; exact ⟨this.1, this.2.1, this.2.2⟩
  have hrw_len : NormalizedQuotientSafety.ReadWrite (w6Image cfg) regs (ptr - 16) := by
    have := hports.length (CellReduction64.wide 2) hpl; exact ⟨this.1, this.2.1, this.2.2⟩
  have hrw_d0 : NormalizedQuotientSafety.ReadWrite (w6Image cfg) regs ptr := by
    have := hports.digit (CellReduction64.wide 2) hpl 0 (by decide)
    simpa [Digit32MemorySplice.atOffset] using (show NormalizedQuotientSafety.ReadWrite (w6Image cfg) regs (Digit32MemorySplice.atOffset ptr 0) from ⟨this.1, this.2.1, this.2.2⟩)
  have hm8 : ptr + signExtend12 (BitVec.ofNat 12 4088) = ptr - 8 := by rw [BitVec.sub_eq_add_neg]; rfl
  have hm16 : ptr + signExtend12 (BitVec.ofNat 12 4080) = ptr - 16 := by rw [BitVec.sub_eq_add_neg]; rfl
  have hm1 (w : Word) : w + signExtend12 (BitVec.ofNat 12 4095) = w - 1 := by rw [BitVec.sub_eq_add_neg]; rfl
  have hp0 : ptr + signExtend12 (BitVec.ofNat 12 0) = ptr := by rw [signExtend12_ofNat_small (v := 0) (by decide)]; exact BitVec.add_zero ptr
  have c0 := w6_step_ld (regions := regs) (by decide) .x10 .x2 _ (w6_code_localLLL_at cfg 3850 181 rfl (by decide) _ rfl)
    s hpc (addr := ptr - 8) (val := s.getMem (ptr - 8)) (by rw [hx2]; exact hm8) hrw_sgn rfl
  have c1 := w6_step_ld (regions := regs) (by decide) .x3 .x2 _ (w6_code_localLLL_at cfg 3851 182 rfl (by decide) _ rfl)
    ((s.setReg .x10 (s.getMem (ptr - 8))).setPC (pcAt 3851)) rfl (addr := ptr - 16) (val := s.getMem (ptr - 16))
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx2]; exact hm16) hrw_len (by rw [getMem_setPC, getMem_setReg])
  have c2 := w6_step_addi (regions := regs) (by decide) .x3 .x3 _ (w6_code_localLLL_at cfg 3852 183 rfl (by decide) _ rfl)
    (((s.setReg .x10 (s.getMem (ptr - 8))).setReg .x3 (s.getMem (ptr - 16))).setPC (pcAt 3852)) rfl
    (val := s.getMem (ptr - 16) - 1) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact hm1 _)
  have c3 := w6_step_ld (regions := regs) (by decide) .x4 .x2 _ (w6_code_localLLL_at cfg 3853 184 rfl (by decide) _ rfl)
    (((s.setReg .x10 (s.getMem (ptr - 8))).setReg .x3 (s.getMem (ptr - 16) - 1)).setPC (pcAt 3853)) rfl
    (addr := ptr) (val := s.getMem ptr)
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), hx2]; exact hp0) hrw_d0
    (by rw [getMem_setPC, getMem_setReg, getMem_setReg])
  let mk := CellNegative64.marker s ptr
  have c4 := w6_step_or (regions := regs) (by decide) .x3 .x3 .x4 (w6_code_localLLL_at cfg 3854 185 rfl (by decide) _ rfl)
    ((((s.setReg .x10 (s.getMem (ptr - 8))).setReg .x3 (s.getMem (ptr - 16) - 1)).setReg .x4 (s.getMem ptr)).setPC (pcAt 3854)) rfl
    (val := mk) (by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl)
  let nz : Word := if BitVec.ult 0#64 mk then 1#64 else 0#64
  have c5 := w6_step_sltu (regions := regs) (by decide) .x3 .x0 .x3 (w6_code_localLLL_at cfg 3855 186 rfl (by decide) _ rfl)
    ((((s.setReg .x10 (s.getMem (ptr - 8))).setReg .x3 mk).setReg .x4 (s.getMem ptr)).setPC (pcAt 3855)) rfl
    (val := nz) (by simp only [getReg_setPC, getReg_x0, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl)
  have hres_eq : (s.getMem (ptr - 8) &&& nz) = (if values (CellReduction64.wide 2) < 0 then 1#64 else 0#64) := by
    have hget20 : (s.setReg .x20 ptr).getReg .x20 = ptr := getReg_setReg_self s .x20 (by decide) ptr
    have hreal20 := realizes_of_memory hreal (mem_setReg_eq s .x20 ptr) (CellReduction64.wide 2) hpl
    have hval := CellNegative64.state_value (s.setReg .x20 ptr) (CellReduction64.wide 2).kind.capacity
      (by rw [hget20]; exact hreal20.1)
    rw [CellNegative64.state_result, hget20] at hval
    have hval_eq : Digit32Cell.value (s.setReg .x20 ptr) ptr = values (CellReduction64.wide 2) := hreal20.2
    rw [hval_eq] at hval
    have hrw_eq : CellNegative64.resultWord (s.setReg .x20 ptr) ptr = (s.getMem (ptr - 8) &&& nz) := by
      unfold CellNegative64.resultWord CellNegative64.marker
      dsimp only [nz, mk, CellNegative64.marker]
      simp only [getMem_setReg, BitVec.ult_iff_toNat_lt, BitVec.toNat_zero]
      rfl
    rw [← hrw_eq]; exact hval
  have c6 := w6_step_and (regions := regs) (by decide) .x10 .x10 .x3 (w6_code_localLLL_at cfg 3856 187 rfl (by decide) _ rfl)
    ((((s.setReg .x10 (s.getMem (ptr - 8))).setReg .x3 nz).setReg .x4 (s.getMem ptr)).setPC (pcAt 3856)) rfl
    (val := if values (CellReduction64.wide 2) < 0 then 1#64 else 0#64)
    (by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hres_eq)
  have hcomm_x3 (v10 v3a v3b v4 : Word) :
      ((((s.setReg .x10 v10).setReg .x3 v3a).setReg .x4 v4).setReg .x3 v3b) =
      (((s.setReg .x10 v10).setReg .x3 v3b).setReg .x4 v4) := by
    cases s; simp only [MachineState.setReg, MachineState.mk.injEq, and_true]
    funext r; by_cases h4 : r = .x4 <;> by_cases h3 : r = .x3 <;> simp [h4, h3]
  have hcomm_x10 (v10a v10b v3 v4 : Word) :
      ((((s.setReg .x10 v10a).setReg .x3 v3).setReg .x4 v4).setReg .x10 v10b) =
      (((s.setReg .x10 v10b).setReg .x3 v3).setReg .x4 v4) := by
    cases s; simp only [MachineState.setReg, MachineState.mk.injEq, and_true]
    funext r; by_cases h4 : r = .x4 <;> by_cases h3 : r = .x3 <;> by_cases h10 : r = .x10 <;> simp [h4, h3, h10]
  have p1 := cps_chain c0 c1 rfl
  have p2 := cps_chain p1 c2 (by rw [setPC_setReg_comm, setPC_overwrite])
  have p3 := cps_chain p2 c3 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
  have p4 := cps_chain p3 c4 (by rw [setPC_setReg_comm, setPC_overwrite])
  have p5 := cps_chain p4 c5 (by rw [setPC_setReg_comm, setPC_overwrite, hcomm_x3])
  exact cps_finish (cps_chain p5 c6 (by rw [setPC_setReg_comm, setPC_overwrite, hcomm_x3]))
    (by rw [setPC_setReg_comm, setPC_overwrite, hcomm_x10]) rfl rfl

private theorem lov34_mul_lift {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (caller : Nat) (off : BitVec 21) (u : State) (vals : Heap) (ca cb ct : Cell)
    (hcb : caller < 2 ^ 40)
    (hcw : ((w6Image cfg).code[caller]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    (hupc : u.pc = pcAt caller)
    (hlands : pcAt caller + signExtend21 off = pcAt 3065)
    (hurl : Realizes u (w6Heap cfg p k a b) vals)
    (hpa : ca.placed) (hpb : cb.placed) (hpt : ct.placed) (hda : ct ≠ ca) (hdb : ct ≠ cb)
    (h18 : u.getReg .x18 = ca.pointer (w6Heap cfg p k a b))
    (h19 : u.getReg .x19 = cb.pointer (w6Heap cfg p k a b))
    (h20 : u.getReg .x20 = ct.pointer (w6Heap cfg p k a b))
    (hma : Digit32Cell.usedLength u (ca.pointer (w6Heap cfg p k a b)) ≤ 35137)
    (hmb : Digit32Cell.usedLength u (cb.pointer (w6Heap cfg p k a b)) ≤ 35137)
    (hwk : ct.kind = .wide) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∃ v sv cv,
      Cps (w6Image cfg) regs u v sv cv ∧ v.pc = pcAt (caller + 1) ∧
      Realizes v heap (CellHeap64.assign vals ct (vals ca * vals cb)) ∧
      ControlFrame u v heap ∧ (∀ r, r = .x29 ∨ r = .x30 → v.getReg r = u.getReg r) ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → v.getMem target = u.getMem target) ∧
      sv ≤ 18000000000 ∧ cv ≤ 18000000000 := by
  let heap := w6Heap cfg p k a b
  let tregs := some (w6TightRegs cfg p k a b)
  have hf := hs.layout_facts hkp hp
  have space : heap + scratchBytes ≤ 2 ^ 64 := hf.2.2.2.2
  have tports : CellPorts64.Access (w6Image cfg) tregs heap := w6_ports_tight hs hkp hp
  have hcap : ct.kind.capacity = 18022400 := by rw [hwk]; rfl
  change Digit32Cell.usedLength u (ca.pointer heap) ≤ 35137 at hma
  change Digit32Cell.usedLength u (cb.pointer heap) ≤ 35137 at hmb
  have hmul := CellInvoke64.multiply (w6Image cfg) tregs caller 3065 heap hcb (by decide) off hcw
    (w6_leaf_mul_return cfg) (w6_leaf_mul_placed cfg) u hupc hlands vals hurl space tports ca cb ct
    hpa hpb hpt hda hdb h18 h19 h20 _ _ rfl rfl (by omega)
  obtain ⟨hCps, hFr⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) hmul.1.execution
  have hcyc : Digit32FullMultiply.runCycles (Digit32Cell.usedLength u (ca.pointer heap)) (Digit32Cell.usedLength u (cb.pointer heap)) (CallExecution.callState off u) + 2 ≤ 18000000000 := by
    have h1 := hmul.2
    have hprod : Digit32Cell.usedLength u (ca.pointer heap) * Digit32Cell.usedLength u (cb.pointer heap) ≤ 35137 * 35137 :=
      Nat.mul_le_mul hma hmb
    have hmul14 : 14 * Digit32Cell.usedLength u (ca.pointer heap) * Digit32Cell.usedLength u (cb.pointer heap) ≤ 14 * (35137 * 35137) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 hprod
    omega
  have hstp : Digit32FullMultiply.runSteps (Digit32Cell.usedLength u (ca.pointer heap)) (Digit32Cell.usedLength u (cb.pointer heap)) (CallExecution.callState off u) + 2 ≤ 18000000000 := by
    have hle_cps : ∀ {s1 s2 : State} {st cy : Nat}, Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s1 s2 st cy → st ≤ cy := by
      intro s1 s2 st
      induction st generalizing s1 with
      | zero => intro cy _; omega
      | succ k ih =>
        intro cy hc
        obtain ⟨instr, next, cy', _, _, _, _, rfl, hrest⟩ := cps_peel_step hc
        have h1 : 1 ≤ instructionCycles instr := by
          cases instr with
          | base op => cases op <;> simp [instructionCycles]
          | word op => cases op <;> simp [instructionCycles]
          | sraiw _ _ _ => simp [instructionCycles]
        have := ih hrest; omega
    have hsc := hle_cps hCps; omega
  exact ⟨_, _, _, hCps, hmul.1.pc, hmul.1.realizes, hmul.1.controls, hmul.1.registers, hFr, hstp, hcyc⟩

private theorem lov34_add_lift {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (caller : Nat) (off : BitVec 21) (sub : Bool) (u : State) (vals : Heap) (ca cb ct : Cell)
    (hcb : caller < 2 ^ 40)
    (hcw : ((w6Image cfg).code[caller]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    (hupc : u.pc = pcAt caller)
    (hlands : pcAt caller + signExtend21 off = pcAt (3119 + Digit32SignedAdd.Dispatch.entryIndex sub))
    (hurl : Realizes u (w6Heap cfg p k a b) vals)
    (hpa : ca.placed) (hpb : cb.placed) (hpt : ct.placed) (hda : ct ≠ ca) (hdb : ct ≠ cb)
    (h18 : u.getReg .x18 = ca.pointer (w6Heap cfg p k a b))
    (h19 : u.getReg .x19 = cb.pointer (w6Heap cfg p k a b))
    (h20 : u.getReg .x20 = ct.pointer (w6Heap cfg p k a b))
    (hma : Digit32Cell.usedLength u (ca.pointer (w6Heap cfg p k a b)) ≤ 100000)
    (hmb : Digit32Cell.usedLength u (cb.pointer (w6Heap cfg p k a b)) ≤ 100000)
    (hwk : ct.kind = .wide) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∃ v sv cv,
      Cps (w6Image cfg) regs u v sv cv ∧ v.pc = pcAt (caller + 1) ∧
      Realizes v heap (CellHeap64.assign vals ct (if sub then vals ca - vals cb else vals ca + vals cb)) ∧
      ControlFrame u v heap ∧ (∀ r, r = .x29 ∨ r = .x30 → v.getReg r = u.getReg r) ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → v.getMem target = u.getMem target) ∧
      sv ≤ 3000000 ∧ cv ≤ 3000000 := by
  let heap := w6Heap cfg p k a b
  let tregs := some (w6TightRegs cfg p k a b)
  have hf := hs.layout_facts hkp hp
  have space : heap + scratchBytes ≤ 2 ^ 64 := hf.2.2.2.2
  have tports : CellPorts64.Access (w6Image cfg) tregs heap := w6_ports_tight hs hkp hp
  have hcap : ct.kind.capacity = 18022400 := by rw [hwk]; rfl
  change Digit32Cell.usedLength u (ca.pointer heap) ≤ 100000 at hma
  change Digit32Cell.usedLength u (cb.pointer heap) ≤ 100000 at hmb
  obtain ⟨v, sv, cv, hres, heqsc, hcyc⟩ := CellInvoke64.signed_add_sub (w6Image cfg) tregs caller 3119 heap hcb (by decide)
    off sub hcw (w6_leaf_add_return cfg) (w6_leaf_add_placed cfg) u hupc hlands vals hurl space tports ca cb ct
    hpa hpb hpt hda hdb h18 h19 h20 _ _ rfl rfl (by omega)
  obtain ⟨hCps, hFr⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) hres.execution
  exact ⟨v, sv, cv, hCps, hres.pc, hres.realizes, hres.controls, hres.registers, hFr, by omega, by omega⟩

private theorem lov34_len_of_abs {heap : Nat} (u : State) (vals : Heap) (c : Cell) (m : Nat)
    (hurl : Realizes u heap vals) (hpl : c.placed) (hm : 1 ≤ m) (habs : |vals c| < (2 : Int) ^ (32 * m)) :
    Digit32Cell.usedLength u (c.pointer heap) ≤ m := by
  have hv := (hurl c hpl).1
  have hve := (hurl c hpl).2
  by_contra hgt
  have hgt1 : 1 < Digit32Cell.usedLength u (c.pointer heap) := by omega
  have hlen_eq : (Digit32Cell.words u (c.pointer heap)).length = Digit32Cell.usedLength u (c.pointer heap) := by
    unfold Digit32Cell.words; exact LimbMemory.readWords_length _ _ _
  have hne_nil : Digit32Cell.words u (c.pointer heap) ≠ [] := by
    intro h; rw [h] at hlen_eq; simp at hlen_eq; omega
  have hlast_ne : (Digit32Cell.words u (c.pointer heap)).getLast? ≠ some 0 := by
    rcases hv.canonical with h1 | ⟨_, h2⟩
    · rw [h1] at hlen_eq; simp at hlen_eq; omega
    · exact h2
  have hlow := Digit32CompareMath.nonzero_last_lower (Digit32Cell.words u (c.pointer heap)) hne_nil hlast_ne
  have hmag_ge : (2 : Nat) ^ (32 * m) ≤ Digit32.value (Digit32Cell.words u (c.pointer heap)) := by
    have hpow : (2 : Nat) ^ (32 * m) ≤ Digit32.base ^ ((Digit32Cell.words u (c.pointer heap)).length - 1) := by
      rw [hlen_eq, Digit32.base, ← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact hpow.trans hlow
  have habs_eq : |vals c| = (Digit32.value (Digit32Cell.words u (c.pointer heap)) : Int) := by
    rw [← hve]; unfold CellHeap64.value Digit32Cell.value Digit32Cell.signedValue
    cases Digit32Cell.sign u (c.pointer heap) <;> simp
  rw [habs_eq] at habs
  have : (2 : Int) ^ (32 * m) ≤ (Digit32.value (Digit32Cell.words u (c.pointer heap)) : Int) := by exact_mod_cast hmag_ge
  omega

private theorem lov34_abs_add_step {x y : Int} {m m' : Nat} (hm : m + 1 = m')
    (hx : |x| < (2 : Int) ^ (32 * m)) (hy : |y| < (2 : Int) ^ (32 * m)) :
    |x + y| < (2 : Int) ^ (32 * m') := by
  have hpow : (2 : Int) ^ (32 * m) + (2 : Int) ^ (32 * m) ≤ (2 : Int) ^ (32 * m') := by
    rw [← two_mul, ← pow_succ']; exact pow_le_pow_right₀ (by decide) (by omega)
  exact (abs_add_le x y).trans_lt ((add_lt_add hx hy).trans_le hpow)

private theorem lov34_det_ptr (heap idx : Nat) :
    BitVec.ofNat 64 heap + BitVec.ofNat 64 (Kind.determinant.base + 16) +
      BitVec.ofNat 64 idx * BitVec.ofNat 64 Kind.determinant.stride = (determinant idx).pointer heap := by
  unfold Cell.pointer Cell.offset determinant
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1; ring

private theorem lov34_row_sub1 {row : Nat} (hpos : 1 ≤ row) (hrow : row < 1024) :
    BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (row - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hsgn : signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hsgn, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : row < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : row - 1 < 2 ^ 64)]
  have hrew : row + (2 ^ 64 - 1) = (row - 1) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem lov34_row_1024 {row : Nat} (hpos : 1 ≤ row) (hrow : row < 1024) :
    BitVec.ofNat 64 row <<< (BitVec.ofNat 6 10).toNat + BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 4095) =
      BitVec.ofNat 64 (1024 * row + (row - 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hsgn : signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  have hsh : BitVec.ofNat 64 row <<< 10 = BitVec.ofNat 64 (1024 * row) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [show (BitVec.ofNat 6 10).toNat = 10 from rfl, hsh, hsgn, ← BitVec.ofNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 1024 * row + row < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 1024 * row + (row - 1) < 2 ^ 64)]
  have hrew : (1024 * row + row) + (2 ^ 64 - 1) = (1024 * row + (row - 1)) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem lov34_row_lt1025 {n row : Nat} (hsmall : n ≤ 1024) (hinside : row < n) : row < 1025 := by omega
private theorem lov34_row1_lt1025 {n row : Nat} (hsmall : n ≤ 1024) (hinside : row < n) : row + 1 < 1025 := by omega
private theorem lov34_rowm1_lt1025 {n row : Nat} (hsmall : n ≤ 1024) (hinside : row < n) : row - 1 < 1025 := by omega
private theorem lov34_nu_lt {n row : Nat} (hsmall : n ≤ 1024) (hinside : row < n) : 1024 * row + (row - 1) < 1048576 := by omega
private theorem lov34_row1_le {n row : Nat} (hinside : row < n) : row + 1 ≤ n := by omega
private theorem lov34_rowm1_le {n row : Nat} (hinside : row < n) : row - 1 ≤ n := by omega

private theorem lov34_partA_steps {a b c d e : Nat}
    (ha : a ≤ 18000000000) (hb : b ≤ 18000000000) (hc : c ≤ 3000000) (hd : d ≤ 3000000) (he : e ≤ 3000000) :
    ((((((((((((2 + 17) + a) + 5) + 17) + b) + ((4 + 5) + 5)) + c) + ((5 + 1) + 4)) + d) + ((4 + 1) + 5)) + e) + 5) ≤ 37000000000 := by omega

private theorem lov34_partA_cycles {a b c d e : Nat}
    (ha : a ≤ 18000000000) (hb : b ≤ 18000000000) (hc : c ≤ 3000000) (hd : d ≤ 3000000) (he : e ≤ 3000000) :
    ((((((((((((2 + 19) + a) + 5) + 18) + b) + ((4 + 5) + 5)) + c) + ((5 + 1) + 4)) + d) + ((4 + 1) + 5)) + e) + 5) ≤ 37000000000 := by omega

private theorem lov34_partB_steps {a b c d : Nat}
    (ha : a ≤ 18000000000) (hb : b ≤ 3000000) (hc : c ≤ 3000000) (hd : d ≤ 3000000) :
    ((((((((14 + a) + ((4 + 1) + 5)) + b) + ((5 + 4) + 5)) + c) + ((5 + 5) + 5)) + d) + (((5 + 5) + 7) + (1 + 1))) ≤ 20000000000 := by omega

private theorem lov34_partB_cycles {a b c d : Nat}
    (ha : a ≤ 18000000000) (hb : b ≤ 3000000) (hc : c ≤ 3000000) (hd : d ≤ 3000000) :
    ((((((((15 + a) + ((4 + 1) + 5)) + b) + ((5 + 4) + 5)) + c) + ((5 + 5) + 5)) + d) + (((5 + 5) + 7) + (1 + 1))) ≤ 20000000000 := by omega

private theorem getMem_of_mem_eq {s1 s2 : State} (h : s1.mem = s2.mem) (a : Word) :
    s1.getMem a = s2.getMem a := by
  simp only [MachineState.getMem, h]

/-- Part A of `fn_test_lovasz34` (`3698 → 3783`): saves `(retPC, row)` and computes
`wide 1 = 4 * (D[row+1] * D[row-1] + nu[row][row-1]^2)`! -/
private theorem lov34_partA {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n row : Nat) (values : Heap) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_test_lovasz34)
    (hx1 : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 row)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hsmall : n ≤ 1024) (hpos : 1 ≤ row) (hinside : row < n)
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hd_le : ∀ j, j ≤ n → |values (determinant j)| < (2 : Int) ^ (32 * 35137))
    (hnu_le : |values (nu row (row - 1))| < (2 : Int) ^ (32 * 35137)) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∃ (m5B : State) (stA cyA : Nat) (v5 : Heap),
      Cps (w6Image cfg) regs s m5B stA cyA ∧
      m5B.pc = pcAt 3783 ∧
      m5B.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      m5B.getReg .x29 = BitVec.ofNat 64 heap ∧
      m5B.getReg .x30 = s.getReg .x30 ∧
      Realizes m5B heap v5 ∧
      v5 (wide 1) = 4 * (values (determinant (row + 1)) * values (determinant (row - 1)) +
        values (nu row (row - 1)) * values (nu row (row - 1))) ∧
      |v5 (wide 1)| < (2 : Int) ^ (32 * 70277) ∧
      (∀ cell : Cell, cell.kind ≠ .wide → v5 cell = values cell) ∧
      m5B.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 row ∧
      m5B.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC ∧
      (∀ slot < 64, m5B.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      W6ExtraPreservedExcept heap s m5B [CTRL_TMP0, CTRL_RA_SAVE] ∧
      stA ≤ 37000000000 ∧ cyA ≤ 37000000000 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hmul_lift := lov34_mul_lift hs hkp hp
  have hadd_lift := lov34_add_lift hs hkp hp
  have hlen_of_abs := @lov34_len_of_abs heap
  have hdet_ptr := lov34_det_ptr heap
  -- Save `x1` → `CTRL_RA_SAVE`, `x10` → `CTRL_TMP0` (`3698..3699`)
  have cS0 := w6_step_sd (regions := regs) (by decide) .x28 .x1 _ (w6_code_localLLL_at cfg 3698 29 rfl (by decide) _ rfl)
    s hpc (addr := w6CtrlAddr heap CTRL_RA_SAVE) (val := retPC) (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_RA_SAVE (by decide))
    (hs.w6_rw hkp hp (off := CTRL_RA_SAVE * 8) (by decide) (by decide)) hx1
  let s1 := s.setMem (w6CtrlAddr heap CTRL_RA_SAVE) retPC
  have cS1 := w6_step_sd (regions := regs) (by decide) .x28 .x10 _ (w6_code_localLLL_at cfg 3699 30 rfl (by decide) _ rfl)
    (s1.setPC (pcAt 3699)) rfl (addr := w6CtrlAddr heap CTRL_TMP0) (val := BitVec.ofNat 64 row)
    (by rw [getReg_setPC, getReg_setMem, hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
    (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) (by rw [getReg_setPC, getReg_setMem]; exact hx10)
  let s2 := s1.setMem (w6CtrlAddr heap CTRL_TMP0) (BitVec.ofNat 64 row)
  have cSave : Cps (w6Image cfg) regs s (s2.setPC (pcAt 3700)) 2 2 :=
    cps_finish (cS0.trans cS1) (by rw [setPC_setMem_comm, setPC_overwrite]) rfl rfl
  have hs2_real : Realizes s2 heap values :=
    realizes_setMem_w6Ctrl (realizes_setMem_w6Ctrl hreal (idx := CTRL_RA_SAVE) (by decide) hf.2.2.2.1)
      (idx := CTRL_TMP0) (by decide) hf.2.2.2.1
  have hnu_ptr :
      BitVec.ofNat 64 heap + BitVec.ofNat 64 (Kind.nu.base + 16) +
        BitVec.ofNat 64 (1024 * row + (row - 1)) * BitVec.ofNat 64 Kind.nu.stride = (nu row (row - 1)).pointer heap := by
    unfold Cell.pointer Cell.offset nu
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; ring
  have hrow1 : BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 1) = BitVec.ofNat 64 (row + 1) := by
    rw [signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add]
  have hrowm1 : BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (row - 1) :=
    lov34_row_sub1 hpos (Nat.lt_of_lt_of_le hinside hsmall)
  -- Call 1 (`3700..3717`): `wide 0 := D[row+1] * D[row-1]`
  have hsetup1 : ∃ u1, Cps (w6Image cfg) regs (s2.setPC (pcAt 3700)) u1 17 19 ∧
      u1.pc = pcAt 3717 ∧ u1.mem = s2.mem ∧ u1.getReg .x29 = BitVec.ofNat 64 heap ∧ u1.getReg .x30 = s.getReg .x30 ∧
      u1.getReg .x18 = (determinant (row + 1)).pointer heap ∧
      u1.getReg .x19 = (determinant (row - 1)).pointer heap ∧
      u1.getReg .x20 = (wide 0).pointer heap := by
    have cA := AluFast.w6_cps_alu_slice (regions := regs) sl_31_9 (by decide)
      (w6_code_slice_localLLL cfg 31 9 (by decide) sl_31_9 sl_31_9_eq) (by decide) (s2.setPC (pcAt 3700)) rfl
    let pA := (AluFast.execAluList (s2.setPC (pcAt 3700)) sl_31_9).setPC (pcAt 3709)
    have hpA_29 : pA.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide), getReg_setPC]
      simp only [s2, s1, getReg_setMem]; exact hx29
    have hpA_30 : pA.getReg .x30 = s.getReg .x30 := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide), getReg_setPC]
      simp only [s2, s1, getReg_setMem]
    have hpA_10 : pA.getReg .x10 = BitVec.ofNat 64 row := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x10 (by decide), getReg_setPC]
      simp only [s2, s1, getReg_setMem]; exact hx10
    have hpA_3 : pA.getReg .x3 = BitVec.ofNat 64 Kind.determinant.stride := by
      simp only [pA, sl_31_9, getReg_setPC, AluFast.execAluList, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
      exact detStride_const_val
    have hpA_4 : pA.getReg .x4 = BitVec.ofNat 64 (Kind.determinant.base + 16) := by
      simp only [pA, sl_31_9, getReg_setPC, AluFast.execAluList, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
      exact detBase_const_val
    have hpA_18 : pA.getReg .x18 = (determinant (row + 1)).pointer heap := by
      simp only [pA, sl_31_9, getReg_setPC, AluFast.execAluList, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
      have h29 : s2.getReg .x29 = BitVec.ofNat 64 heap := by simp only [s2, s1, getReg_setMem]; exact hx29
      have h10 : s2.getReg .x10 = BitVec.ofNat 64 row := by simp only [s2, s1, getReg_setMem]; exact hx10
      rw [show (BitVec.ofNat 6 12).toNat = 12 from rfl, h29, h10, hrow1, detStride_const_val, detBase_const_val]; exact hdet_ptr (row + 1)
    have cB := AluFast.w6_cps_alu_slice (regions := regs) sl_40_4 (by decide)
      (w6_code_slice_localLLL cfg 40 4 (by decide) sl_40_4 sl_40_4_eq) (by decide) pA rfl
    let pB := (AluFast.execAluList pA sl_40_4).setPC (pcAt 3713)
    have hpB_29 : pB.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hpA_29
    have hpB_30 : pB.getReg .x30 = s.getReg .x30 := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]; exact hpA_30
    have hpB_18 : pB.getReg .x18 = (determinant (row + 1)).pointer heap := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x18 (by decide)]; exact hpA_18
    have hpB_19 : pB.getReg .x19 = (determinant (row - 1)).pointer heap := by
      simp only [pB, sl_40_4, getReg_setPC, AluFast.execAluList, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
      rw [hpA_29, hpA_10, hpA_3, hpA_4, hrowm1]; exact hdet_ptr (row - 1)
    obtain ⟨u1, cW, hu1pc, hu1mem, hu1_20, hu1oth⟩ := w6_load_wide0_ex (regions := regs) (rd := .x20) (by decide) (by decide) (by decide) (by decide)
      (w6_code_localLLL_at cfg 3713 44 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3714 45 rfl (by decide) _ rfl)
      (w6_code_localLLL_at cfg 3715 46 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3716 47 rfl (by decide) _ rfl) pB rfl hpB_29
    exact ⟨u1, cps_finish ((cA.trans cB).trans cW) rfl (by decide) (by decide),
      hu1pc, by rw [hu1mem]; simp only [pB, pA, mem_setPC, AluFast.mem_execAluList],
      (hu1oth .x29 (by decide) (by decide)).trans hpB_29,
      (hu1oth .x30 (by decide) (by decide)).trans hpB_30,
      (hu1oth .x18 (by decide) (by decide)).trans hpB_18,
      (hu1oth .x19 (by decide) (by decide)).trans hpB_19, hu1_20⟩
  obtain ⟨u1, cU1, hu1_pc, hu1_mem, hu1_29, hu1_30, hu1_18, hu1_19, hu1_20⟩ := hsetup1
  have hu1_real : Realizes u1 heap values := realizes_of_memory hs2_real hu1_mem
  obtain ⟨m1, sm1, cm1, cM1, hm1_pc, hm1_real, hm1_ctrl, hm1_reg, hm1_fr, hsm1, hcm1⟩ :=
    hmul_lift 3717 (BitVec.ofNat 21 2094544) u1 values (determinant (row + 1)) (determinant (row - 1)) (wide 0)
      (by decide) (w6_code_localLLL_at cfg 3717 48 rfl (by decide) _ rfl) hu1_pc (by decide) hu1_real
      (lov34_row1_lt1025 hsmall hinside) (lov34_rowm1_lt1025 hsmall hinside) (by change 0 < 4; decide)
      (by simp [wide, determinant]) (by simp [wide, determinant]) hu1_18 hu1_19 hu1_20
      (hlen_of_abs u1 values _ 35137 hu1_real (lov34_row1_lt1025 hsmall hinside) (by decide) (hd_le (row + 1) (lov34_row1_le hinside)))
      (hlen_of_abs u1 values _ 35137 hu1_real (lov34_rowm1_lt1025 hsmall hinside) (by decide) (hd_le (row - 1) (lov34_rowm1_le hinside))) rfl
  let v1 := CellHeap64.assign values (wide 0) (values (determinant (row + 1)) * values (determinant (row - 1)))
  have hm1_29 : m1.getReg .x29 = BitVec.ofNat 64 heap := (hm1_reg .x29 (Or.inl rfl)).trans hu1_29
  have hm1_30 : m1.getReg .x30 = s.getReg .x30 := (hm1_reg .x30 (Or.inr rfl)).trans hu1_30
  have cB1 := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := 3718) (heap := heap) (rd := .x28)
    (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3718 49 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3719 50 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3720 51 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3721 52 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3722 53 rfl (by decide) _ rfl) m1 hm1_pc hm1_29
  -- Call 2 (`3723..3740`): `wide 1 := nu[row][row-1] ^ 2`
  have hm1_tmp0 : m1.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 row := by
    rw [w6CtrlAddr_eq]
    have hfr := hm1_fr (w6Addr heap (CTRL_TMP0 * 8)) (w6Addr_outside_tightRegs (off := CTRL_TMP0 * 8) (by decide) (by decide) hf.2.2.2.1)
    rw [hfr, getMem_of_mem_eq hu1_mem _, ← w6CtrlAddr_eq]
    exact MachineState.getMem_setMem_eq
  have hsetup2 : ∃ u2, Cps (w6Image cfg) regs ((m1.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt 3723)) u2 17 18 ∧
      u2.pc = pcAt 3740 ∧ u2.mem = m1.mem ∧ u2.getReg .x29 = BitVec.ofNat 64 heap ∧ u2.getReg .x30 = s.getReg .x30 ∧
      u2.getReg .x18 = (nu row (row - 1)).pointer heap ∧
      u2.getReg .x19 = (nu row (row - 1)).pointer heap ∧
      u2.getReg .x20 = (wide 1).pointer heap := by
    have h1024 : BitVec.ofNat 64 row <<< (BitVec.ofNat 6 10).toNat + BitVec.ofNat 64 row + signExtend12 (BitVec.ofNat 12 4095) =
        BitVec.ofNat 64 (1024 * row + (row - 1)) :=
      lov34_row_1024 hpos (Nat.lt_of_lt_of_le hinside hsmall)
    let q0 := (m1.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt 3723)
    have b0 := w6_step_ld (regions := regs) (by decide) .x10 .x28 _ (w6_code_localLLL_at cfg 3723 54 rfl (by decide) _ rfl)
      q0 rfl (addr := w6CtrlAddr heap CTRL_TMP0) (val := BitVec.ofNat 64 row)
      (by dsimp only [q0]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) (by dsimp only [q0]; rw [getMem_setPC, getMem_setReg]; exact hm1_tmp0)
    let q1 := (q0.setReg .x10 (BitVec.ofNat 64 row)).setPC (pcAt 3724)
    have cA := AluFast.w6_cps_alu_slice (regions := regs) sl_55_10 (by decide)
      (w6_code_slice_localLLL cfg 55 10 (by decide) sl_55_10 sl_55_10_eq) (by decide) q1 rfl
    let qA := (AluFast.execAluList q1 sl_55_10).setPC (pcAt 3734)
    have hqA_29 : qA.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]
      simp only [q1, q0, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x10 ≠ .x29), getReg_setReg_ne _ _ _ (by decide : Reg.x28 ≠ .x29)]; exact hm1_29
    have hqA_30 : qA.getReg .x30 = s.getReg .x30 := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
      simp only [q1, q0, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x10 ≠ .x30), getReg_setReg_ne _ _ _ (by decide : Reg.x28 ≠ .x30)]; exact hm1_30
    have hqA_18 : qA.getReg .x18 = (nu row (row - 1)).pointer heap := by
      simp only [qA, sl_55_10, getReg_setPC, AluFast.execAluList, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
      have h10 : q1.getReg .x10 = BitVec.ofNat 64 row := by dsimp only [q1]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]
      have h29 : q1.getReg .x29 = BitVec.ofNat 64 heap := by
        simp only [q1, q0, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x10 ≠ .x29), getReg_setReg_ne _ _ _ (by decide : Reg.x28 ≠ .x29)]; exact hm1_29
      rw [h10, h29, h1024, detStride_const_val, nuBase_const_val]; exact hnu_ptr
    have b11 := w6_step_addi (regions := regs) (by decide) .x19 .x18 _ (w6_code_localLLL_at cfg 3734 65 rfl (by decide) _ rfl) qA rfl
      (val := (nu row (row - 1)).pointer heap) (by rw [hqA_18, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero])
    let q12 := (qA.setReg .x19 ((nu row (row - 1)).pointer heap)).setPC (pcAt 3735)
    have hq12_29 : q12.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hqA_29
    obtain ⟨u2, b12, hu2pc, hu2mem, hu2_20, hu2oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x20) 1 _ _ _ wide1_const_val (by decide) (by decide) (by decide) (by decide)
      (w6_code_localLLL_at cfg 3735 66 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3736 67 rfl (by decide) _ rfl)
      (w6_code_localLLL_at cfg 3737 68 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3738 69 rfl (by decide) _ rfl)
      (w6_code_localLLL_at cfg 3739 70 rfl (by decide) _ rfl) q12 rfl hq12_29
    exact ⟨u2, cps_finish (((b0.trans cA).trans b11).trans b12) rfl (by decide) (by decide),
      hu2pc, by rw [hu2mem]; simp only [q12, qA, q1, q0, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList],
      (hu2oth .x29 (by decide) (by decide)).trans hq12_29,
      (hu2oth .x30 (by decide) (by decide)).trans (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hqA_30),
      (hu2oth .x18 (by decide) (by decide)).trans (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hqA_18),
      (hu2oth .x19 (by decide) (by decide)).trans (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]),
      hu2_20⟩
  obtain ⟨u2, cU2, hu2_pc, hu2_mem, hu2_29, hu2_30, hu2_18, hu2_19, hu2_20⟩ := hsetup2
  have hu2_real : Realizes u2 heap v1 := realizes_of_memory hm1_real hu2_mem
  have hv1_nu : v1 (nu row (row - 1)) = values (nu row (row - 1)) := by simp [v1, CellHeap64.assign, wide, nu]
  obtain ⟨m2, sm2, cm2, cM2, hm2_pc, hm2_real, hm2_ctrl, hm2_reg, hm2_fr, hsm2, hcm2⟩ :=
    hmul_lift 3740 (BitVec.ofNat 21 2094452) u2 v1 (nu row (row - 1)) (nu row (row - 1)) (wide 1)
      (by decide) (w6_code_localLLL_at cfg 3740 71 rfl (by decide) _ rfl) hu2_pc (by decide) hu2_real
      (lov34_nu_lt hsmall hinside) (lov34_nu_lt hsmall hinside) (by change 1 < 4; decide)
      (by simp [wide, nu]) (by simp [wide, nu]) hu2_18 hu2_19 hu2_20
      (hlen_of_abs u2 v1 _ 35137 hu2_real (lov34_nu_lt hsmall hinside) (by decide) (by rw [hv1_nu]; exact hnu_le))
      (hlen_of_abs u2 v1 _ 35137 hu2_real (lov34_nu_lt hsmall hinside) (by decide) (by rw [hv1_nu]; exact hnu_le)) rfl
  let v2 := CellHeap64.assign v1 (wide 1) (v1 (nu row (row - 1)) * v1 (nu row (row - 1)))
  have hm2_29 : m2.getReg .x29 = BitVec.ofNat 64 heap := (hm2_reg .x29 (Or.inl rfl)).trans hu2_29
  have hm2_30 : m2.getReg .x30 = s.getReg .x30 := (hm2_reg .x30 (Or.inr rfl)).trans hu2_30
  -- Digit bounds on intermediate wide values (polymorphic `m` avoids kernel evaluation of `2 ^ 2248768`!)
  have habs_add_step := @lov34_abs_add_step
  have hP0_abs : |values (determinant (row + 1)) * values (determinant (row - 1))| < (2 : Int) ^ (32 * 70274) := by
    rw [abs_mul, (congrArg ((2 : Int) ^ ·) (by decide : 32 * 70274 = 32 * 35137 + 32 * 35137)).trans (pow_add (2 : Int) _ _)]
    exact mul_lt_mul'' (hd_le (row + 1) (lov34_row1_le hinside)) (hd_le (row - 1) (lov34_rowm1_le hinside)) (abs_nonneg _) (abs_nonneg _)
  have hP1_abs : |values (nu row (row - 1)) * values (nu row (row - 1))| < (2 : Int) ^ (32 * 70274) := by
    rw [abs_mul, (congrArg ((2 : Int) ^ ·) (by decide : 32 * 70274 = 32 * 35137 + 32 * 35137)).trans (pow_add (2 : Int) _ _)]
    exact mul_lt_mul'' hnu_le hnu_le (abs_nonneg _) (abs_nonneg _)
  have hv2_w0 : v2 (wide 0) = values (determinant (row + 1)) * values (determinant (row - 1)) := by
    simp [v2, v1, CellHeap64.assign, wide]
  have hv2_w1 : v2 (wide 1) = values (nu row (row - 1)) * values (nu row (row - 1)) := by
    simp [v2, v1, CellHeap64.assign, wide, nu]
  have hA_abs : |v2 (wide 0) + v2 (wide 1)| < (2 : Int) ^ (32 * 70275) := by
    rw [hv2_w0, hv2_w1]; exact habs_add_step (m := 70274) (m' := 70275) rfl hP0_abs hP1_abs
  -- Call 3 (`3741..3755`): `wide 2 := wide 0 + wide 1` (= `A`)
  obtain ⟨u3a, cP3_0, hu3a_pc, hu3a_mem, hu3a_18, hu3a_oth⟩ := w6_load_wide0_ex (regions := regs) (rd := .x18) (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3741 72 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3742 73 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3743 74 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3744 75 rfl (by decide) _ rfl) m2 hm2_pc hm2_29
  obtain ⟨u3b, cP3_1, hu3b_pc, hu3b_mem, hu3b_19, hu3b_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x19) 1 _ _ _ wide1_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3745 76 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3746 77 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3747 78 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3748 79 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3749 80 rfl (by decide) _ rfl) u3a hu3a_pc ((hu3a_oth .x29 (by decide) (by decide)).trans hm2_29)
  obtain ⟨u3, cP3_2, hu3_pc, hu3_mem, hu3_20, hu3_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x20) 2 _ _ _ wide2_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3750 81 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3751 82 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3752 83 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3753 84 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3754 85 rfl (by decide) _ rfl) u3b hu3b_pc ((hu3b_oth .x29 (by decide) (by decide)).trans ((hu3a_oth .x29 (by decide) (by decide)).trans hm2_29))
  have cU3 := (cP3_0.trans cP3_1).trans cP3_2
  have hu3_m2 : u3.mem = m2.mem := hu3_mem.trans (hu3b_mem.trans hu3a_mem)
  have hu3_real : Realizes u3 heap v2 := realizes_of_memory hm2_real hu3_m2
  obtain ⟨m3, sm3, cm3, cM3, hm3_pc, hm3_real, hm3_ctrl, hm3_reg, hm3_fr, hsm3, hcm3⟩ :=
    hadd_lift 3755 (BitVec.ofNat 21 2094608) false u3 v2 (wide 0) (wide 1) (wide 2)
      (by decide) (w6_code_localLLL_at cfg 3755 86 rfl (by decide) _ rfl) hu3_pc (by decide) hu3_real
      (by change 0 < 4; decide) (by change 1 < 4; decide) (by change 2 < 4; decide)
      (by simp [wide]) (by simp [wide])
      ((hu3_oth .x18 (by decide) (by decide)).trans ((hu3b_oth .x18 (by decide) (by decide)).trans hu3a_18))
      ((hu3_oth .x19 (by decide) (by decide)).trans hu3b_19) hu3_20
      ((hlen_of_abs u3 v2 (wide 0) 70274 hu3_real (by change 0 < 4; decide) (by decide) (by rw [hv2_w0]; exact hP0_abs)).trans (by decide))
      ((hlen_of_abs u3 v2 (wide 1) 70274 hu3_real (by change 1 < 4; decide) (by decide) (by rw [hv2_w1]; exact hP1_abs)).trans (by decide)) rfl
  let v3 := CellHeap64.assign v2 (wide 2) (v2 (wide 0) + v2 (wide 1))
  have hm3_29 : m3.getReg .x29 = BitVec.ofNat 64 heap := (hm3_reg .x29 (Or.inl rfl)).trans ((hu3_oth .x29 (by decide) (by decide)).trans ((hu3b_oth .x29 (by decide) (by decide)).trans ((hu3a_oth .x29 (by decide) (by decide)).trans hm2_29)))
  have hm3_30 : m3.getReg .x30 = s.getReg .x30 := (hm3_reg .x30 (Or.inr rfl)).trans ((hu3_oth .x30 (by decide) (by decide)).trans ((hu3b_oth .x30 (by decide) (by decide)).trans ((hu3a_oth .x30 (by decide) (by decide)).trans hm2_30)))
  -- Call 4 (`3756..3766`): `wide 0 := wide 2 + wide 2` (= `2A`)
  obtain ⟨u4a, cP4_0, hu4a_pc, hu4a_mem, hu4a_18, hu4a_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x18) 2 _ _ _ wide2_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3756 87 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3757 88 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3758 89 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3759 90 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3760 91 rfl (by decide) _ rfl) m3 hm3_pc hm3_29
  have cP4_1 := w6_step_addi (regions := regs) (by decide) .x19 .x18 _ (w6_code_localLLL_at cfg 3761 92 rfl (by decide) _ rfl) u4a hu4a_pc
    (val := (wide 2).pointer heap) (by rw [hu4a_18, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero])
  let u4b := (u4a.setReg .x19 ((wide 2).pointer heap)).setPC (pcAt 3762)
  obtain ⟨u4, cP4_2, hu4_pc, hu4_mem, hu4_20, hu4_oth⟩ := w6_load_wide0_ex (regions := regs) (rd := .x20) (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3762 93 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3763 94 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3764 95 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3765 96 rfl (by decide) _ rfl) u4b rfl
    (by dsimp only [u4b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact (hu4a_oth .x29 (by decide) (by decide)).trans hm3_29)
  have cU4 := (cP4_0.trans cP4_1).trans cP4_2
  have hu4_m3 : u4.mem = m3.mem := hu4_mem.trans (by simp only [u4b, mem_setPC, mem_setReg_eq]; exact hu4a_mem)
  have hu4_real : Realizes u4 heap v3 := realizes_of_memory hm3_real hu4_m3
  obtain ⟨m4, sm4, cm4, cM4, hm4_pc, hm4_real, hm4_ctrl, hm4_reg, hm4_fr, hsm4, hcm4⟩ :=
    hadd_lift 3766 (BitVec.ofNat 21 2094564) false u4 v3 (wide 2) (wide 2) (wide 0)
      (by decide) (w6_code_localLLL_at cfg 3766 97 rfl (by decide) _ rfl) hu4_pc (by decide) hu4_real
      (by change 2 < 4; decide) (by change 2 < 4; decide) (by change 0 < 4; decide)
      (by simp [wide]) (by simp [wide])
      ((hu4_oth .x18 (by decide) (by decide)).trans (by dsimp only [u4b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hu4a_18))
      ((hu4_oth .x19 (by decide) (by decide)).trans (by dsimp only [u4b]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])) hu4_20
      ((hlen_of_abs u4 v3 (wide 2) 70275 hu4_real (by change 2 < 4; decide) (by decide) (by rw [show v3 (wide 2) = v2 (wide 0) + v2 (wide 1) by simp [v3, CellHeap64.assign, wide]]; exact hA_abs)).trans (by decide))
      ((hlen_of_abs u4 v3 (wide 2) 70275 hu4_real (by change 2 < 4; decide) (by decide) (by rw [show v3 (wide 2) = v2 (wide 0) + v2 (wide 1) by simp [v3, CellHeap64.assign, wide]]; exact hA_abs)).trans (by decide)) rfl
  let v4 := CellHeap64.assign v3 (wide 0) (v3 (wide 2) + v3 (wide 2))
  have hm4_29 : m4.getReg .x29 = BitVec.ofNat 64 heap := (hm4_reg .x29 (Or.inl rfl)).trans ((hu4_oth .x29 (by decide) (by decide)).trans (by dsimp only [u4b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact (hu4a_oth .x29 (by decide) (by decide)).trans hm3_29))
  have hm4_30 : m4.getReg .x30 = s.getReg .x30 := (hm4_reg .x30 (Or.inr rfl)).trans ((hu4_oth .x30 (by decide) (by decide)).trans (by dsimp only [u4b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact (hu4a_oth .x30 (by decide) (by decide)).trans hm3_30))
  have h2A_abs : |v4 (wide 0)| < (2 : Int) ^ (32 * 70276) := by
    have heq : v4 (wide 0) = (v2 (wide 0) + v2 (wide 1)) + (v2 (wide 0) + v2 (wide 1)) := by simp [v4, v3, CellHeap64.assign, wide]
    rw [heq]; exact habs_add_step (m := 70275) (m' := 70276) rfl hA_abs hA_abs
  -- Call 5 (`3767..3777`): `wide 1 := wide 0 + wide 0` (= `4A`)
  obtain ⟨u5a, cP5_0, hu5a_pc, hu5a_mem, hu5a_18, hu5a_oth⟩ := w6_load_wide0_ex (regions := regs) (rd := .x18) (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3767 98 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3768 99 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3769 100 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3770 101 rfl (by decide) _ rfl) m4 hm4_pc hm4_29
  have cP5_1 := w6_step_addi (regions := regs) (by decide) .x19 .x18 _ (w6_code_localLLL_at cfg 3771 102 rfl (by decide) _ rfl) u5a hu5a_pc
    (val := (wide 0).pointer heap) (by rw [hu5a_18, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero])
  let u5b := (u5a.setReg .x19 ((wide 0).pointer heap)).setPC (pcAt 3772)
  obtain ⟨u5, cP5_2, hu5_pc, hu5_mem, hu5_20, hu5_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x20) 1 _ _ _ wide1_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3772 103 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3773 104 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3774 105 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3775 106 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3776 107 rfl (by decide) _ rfl) u5b rfl
    (by dsimp only [u5b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact (hu5a_oth .x29 (by decide) (by decide)).trans hm4_29)
  have cU5 := (cP5_0.trans cP5_1).trans cP5_2
  have hu5_m4 : u5.mem = m4.mem := hu5_mem.trans (by simp only [u5b, mem_setPC, mem_setReg_eq]; exact hu5a_mem)
  have hu5_real : Realizes u5 heap v4 := realizes_of_memory hm4_real hu5_m4
  obtain ⟨m5, sm5, cm5, cM5, hm5_pc, hm5_real, hm5_ctrl, hm5_reg, hm5_fr, hsm5, hcm5⟩ :=
    hadd_lift 3777 (BitVec.ofNat 21 2094520) false u5 v4 (wide 0) (wide 0) (wide 1)
      (by decide) (w6_code_localLLL_at cfg 3777 108 rfl (by decide) _ rfl) hu5_pc (by decide) hu5_real
      (by change 0 < 4; decide) (by change 0 < 4; decide) (by change 1 < 4; decide)
      (by simp [wide]) (by simp [wide])
      ((hu5_oth .x18 (by decide) (by decide)).trans (by dsimp only [u5b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hu5a_18))
      ((hu5_oth .x19 (by decide) (by decide)).trans (by dsimp only [u5b]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])) hu5_20
      ((hlen_of_abs u5 v4 (wide 0) 70276 hu5_real (by change 0 < 4; decide) (by decide) h2A_abs).trans (by decide))
      ((hlen_of_abs u5 v4 (wide 0) 70276 hu5_real (by change 0 < 4; decide) (by decide) h2A_abs).trans (by decide)) rfl
  let v5 := CellHeap64.assign v4 (wide 1) (v4 (wide 0) + v4 (wide 0))
  have hm5_29 : m5.getReg .x29 = BitVec.ofNat 64 heap := (hm5_reg .x29 (Or.inl rfl)).trans ((hu5_oth .x29 (by decide) (by decide)).trans (by dsimp only [u5b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact (hu5a_oth .x29 (by decide) (by decide)).trans hm4_29))
  have hm5_30 : m5.getReg .x30 = s.getReg .x30 := (hm5_reg .x30 (Or.inr rfl)).trans ((hu5_oth .x30 (by decide) (by decide)).trans (by dsimp only [u5b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact (hu5a_oth .x30 (by decide) (by decide)).trans hm4_30))
  have h4A_abs : |v5 (wide 1)| < (2 : Int) ^ (32 * 70277) := by
    have heq : v5 (wide 1) = v4 (wide 0) + v4 (wide 0) := by simp [v5, CellHeap64.assign, wide]
    rw [heq]; exact habs_add_step (m := 70276) (m' := 70277) rfl h2A_abs h2A_abs
  have cB2 := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := 3778) (heap := heap) (rd := .x28)
    (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3778 109 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3779 110 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3780 111 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3781 112 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3782 113 rfl (by decide) _ rfl) m5 hm5_pc hm5_29
  let m5B := (m5.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt 3783)
  have hm5_tmp0 : m5.getMem (w6CtrlAddr heap CTRL_TMP0) = BitVec.ofNat 64 row := by
    have hout : OutsideRegions (w6TightRegs cfg p k a b) (w6Addr heap (CTRL_TMP0 * 8)) :=
      w6Addr_outside_tightRegs (off := CTRL_TMP0 * 8) (by decide) (by decide) hf.2.2.2.1
    rw [w6CtrlAddr_eq]
    rw [hm5_fr (w6Addr heap (CTRL_TMP0 * 8)) hout, getMem_of_mem_eq hu5_m4 _,
      hm4_fr (w6Addr heap (CTRL_TMP0 * 8)) hout, getMem_of_mem_eq hu4_m3 _,
      hm3_fr (w6Addr heap (CTRL_TMP0 * 8)) hout, getMem_of_mem_eq hu3_m2 _,
      hm2_fr (w6Addr heap (CTRL_TMP0 * 8)) hout, getMem_of_mem_eq hu2_mem _,
      ← w6CtrlAddr_eq]
    exact hm1_tmp0
  have hm5_ra : m5.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC := by
    have hout : OutsideRegions (w6TightRegs cfg p k a b) (w6Addr heap (CTRL_RA_SAVE * 8)) :=
      w6Addr_outside_tightRegs (off := CTRL_RA_SAVE * 8) (by decide) (by decide) hf.2.2.2.1
    rw [w6CtrlAddr_eq]
    rw [hm5_fr (w6Addr heap (CTRL_RA_SAVE * 8)) hout, getMem_of_mem_eq hu5_m4 _,
      hm4_fr (w6Addr heap (CTRL_RA_SAVE * 8)) hout, getMem_of_mem_eq hu4_m3 _,
      hm3_fr (w6Addr heap (CTRL_RA_SAVE * 8)) hout, getMem_of_mem_eq hu3_m2 _,
      hm2_fr (w6Addr heap (CTRL_RA_SAVE * 8)) hout, getMem_of_mem_eq hu2_mem _,
      hm1_fr (w6Addr heap (CTRL_RA_SAVE * 8)) hout, getMem_of_mem_eq hu1_mem _,
      ← w6CtrlAddr_eq]
    simp only [s2, s1]
    rw [getMem_setMem_ne _ _ _ _ (w6_ctrl_ne (i := CTRL_RA_SAVE) (j := CTRL_TMP0) (by decide) (by decide) (by decide) hf.2.2.2.1)]
    exact MachineState.getMem_setMem_eq
  have hv5_val : v5 (wide 1) = 4 * (values (determinant (row + 1)) * values (determinant (row - 1)) +
      values (nu row (row - 1)) * values (nu row (row - 1))) := by
    have h51 : v5 (wide 1) = v4 (wide 0) + v4 (wide 0) := by simp only [v5, CellHeap64.assign, ite_true]
    have h40 : v4 (wide 0) = v3 (wide 2) + v3 (wide 2) := by simp only [v4, CellHeap64.assign, ite_true]
    have h32 : v3 (wide 2) = v2 (wide 0) + v2 (wide 1) := by simp only [v3, CellHeap64.assign, ite_true]
    rw [h51, h40, h32, hv2_w0, hv2_w1]; ring
  have hv5_nonwide : ∀ cell : Cell, cell.kind ≠ .wide → v5 cell = values cell := by
    intro cell hnw
    have hne : ∀ j, cell ≠ wide j := fun j h => hnw (congrArg Cell.kind h)
    have step : ∀ (h : Heap) (j : Nat) (x : Int), CellHeap64.assign h (wide j) x cell = h cell :=
      fun h j x => by simp only [CellHeap64.assign, ite_eq_right (hne j)]
    change CellHeap64.assign v4 (wide 1) _ cell = _
    rw [step]; change CellHeap64.assign v3 (wide 0) _ cell = _
    rw [step]; change CellHeap64.assign v2 (wide 2) _ cell = _
    rw [step]; change CellHeap64.assign v1 (wide 1) _ cell = _
    rw [step]; change CellHeap64.assign values (wide 0) _ cell = _
    rw [step]
  have cPartA := ((((((((((((cSave.trans cU1).trans cM1).trans cB1).trans cU2).trans cM2).trans cU3).trans cM3).trans cU4).trans cM4).trans cU5).trans cM5).trans cB2)
  refine ⟨m5B, _, _, v5, cPartA, rfl,
    by dsimp only [m5B]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)],
    by dsimp only [m5B]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hm5_29,
    by dsimp only [m5B]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hm5_30,
    realizes_of_memory hm5_real (by simp only [m5B, mem_setPC, mem_setReg_eq]),
    hv5_val, h4A_abs, hv5_nonwide,
    by simp only [m5B, getMem_setPC, getMem_setReg]; exact hm5_tmp0,
    by simp only [m5B, getMem_setPC, getMem_setReg]; exact hm5_ra,
    ?_, ?_,
    lov34_partA_steps hsm1 hsm2 hsm3 hsm4 hsm5,
    lov34_partA_cycles hcm1 hcm2 hcm3 hcm4 hcm5⟩
  · intro slot hsl
    simp only [m5B, getMem_setPC, getMem_setReg]
    rw [hm5_ctrl slot hsl, getMem_of_mem_eq hu5_m4 _,
      hm4_ctrl slot hsl, getMem_of_mem_eq hu4_m3 _,
      hm3_ctrl slot hsl, getMem_of_mem_eq hu3_m2 _,
      hm2_ctrl slot hsl, getMem_of_mem_eq hu2_mem _,
      hm1_ctrl slot hsl, getMem_of_mem_eq hu1_mem _]
    simp only [s2, s1]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_TMP0) (by decide) hsl hf.2.2.2.1).symm,
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_slot (idx := CTRL_RA_SAVE) (by decide) hsl hf.2.2.2.1).symm]
  · intro off hoff hal hnc
    have hout : OutsideRegions (w6TightRegs cfg p k a b) (w6Addr heap off) :=
      w6Addr_outside_tightRegs hoff hal hf.2.2.2.1
    simp only [m5B, getMem_setPC, getMem_setReg]
    rw [hm5_fr (w6Addr heap off) hout, getMem_of_mem_eq hu5_m4 _,
      hm4_fr (w6Addr heap off) hout, getMem_of_mem_eq hu4_m3 _,
      hm3_fr (w6Addr heap off) hout, getMem_of_mem_eq hu3_m2 _,
      hm2_fr (w6Addr heap off) hout, getMem_of_mem_eq hu2_mem _,
      hm1_fr (w6Addr heap off) hout, getMem_of_mem_eq hu1_mem _]
    simp only [s2, s1]
    rw [getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_TMP0 < 64) (hnc CTRL_TMP0 (by simp)) hf.2.2.2.1),
      getMem_setMem_ne _ _ _ _ (w6CtrlAddr_ne_of_off_ne hoff (by decide : CTRL_RA_SAVE < 64) (hnc CTRL_RA_SAVE (by simp)) hf.2.2.2.1)]

/-- Part B of `fn_test_lovasz34` (`3783 → retPC`): computes `3 * D[row]^2`, subtracts from `wide 1`,
checks exact sign into `x10`, and returns to `retPC`! -/
private theorem lov34_partB {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n row : Nat) (v5 : Heap) (m5B : State) (retPC : Word)
    (hpc : m5B.pc = pcAt 3783) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx28 : m5B.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : m5B.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hsmall : n ≤ 1024) (hinside : row < n)
    (hreal : Realizes m5B (w6Heap cfg p k a b) v5)
    (hd_row : |v5 (determinant row)| < (2 : Int) ^ (32 * 35137))
    (h4A_abs : |v5 (wide 1)| < (2 : Int) ^ (32 * 70277))
    (htmp0 : m5B.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_TMP0) = BitVec.ofNat 64 row)
    (hra : m5B.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_RA_SAVE) = retPC) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∃ (t : State) (stB cyB : Nat) (v9 : Heap),
      Cps (w6Image cfg) regs m5B t stB cyB ∧
      t.pc = retPC ∧
      t.getReg .x10 = (if v5 (wide 1) - 3 * v5 (determinant row) ^ 2 < 0 then 1#64 else 0#64) ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = m5B.getReg .x30 ∧
      Realizes t heap v9 ∧
      (∀ cell : Cell, cell.kind ≠ .wide → v9 cell = v5 cell) ∧
      (∀ slot < 64, t.getMem (slotAddress heap slot) = m5B.getMem (slotAddress heap slot)) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 → t.getMem (w6Addr heap off) = m5B.getMem (w6Addr heap off)) ∧
      stB ≤ 20000000000 ∧ cyB ≤ 20000000000 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hmul_lift := lov34_mul_lift hs hkp hp
  have hadd_lift := lov34_add_lift hs hkp hp
  have hlen_of_abs := @lov34_len_of_abs heap
  have habs_add_step := @lov34_abs_add_step
  have hdet_ptr := lov34_det_ptr heap
  -- Call 6 (`3783..3797`): `wide 0 := D[row] * D[row]` (= `B`)
  have hsetup6 : ∃ u6, Cps (w6Image cfg) regs m5B u6 14 15 ∧
      u6.pc = pcAt 3797 ∧ u6.mem = m5B.mem ∧ u6.getReg .x29 = BitVec.ofNat 64 heap ∧ u6.getReg .x30 = m5B.getReg .x30 ∧
      u6.getReg .x18 = (determinant row).pointer heap ∧
      u6.getReg .x19 = (determinant row).pointer heap ∧
      u6.getReg .x20 = (wide 0).pointer heap := by
    have d0 := w6_step_ld (regions := regs) (by decide) .x10 .x28 _ (w6_code_localLLL_at cfg 3783 114 rfl (by decide) _ rfl)
      m5B hpc (addr := w6CtrlAddr heap CTRL_TMP0) (val := BitVec.ofNat 64 row)
      (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_TMP0 (by decide))
      (hs.w6_rw hkp hp (off := CTRL_TMP0 * 8) (by decide) (by decide)) htmp0
    let r1 := (m5B.setReg .x10 (BitVec.ofNat 64 row)).setPC (pcAt 3784)
    have cA := AluFast.w6_cps_alu_slice (regions := regs) sl_115_8 (by decide)
      (w6_code_slice_localLLL cfg 115 8 (by decide) sl_115_8 sl_115_8_eq) (by decide) r1 rfl
    let rA := (AluFast.execAluList r1 sl_115_8).setPC (pcAt 3792)
    have hrA_29 : rA.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]
      simp only [r1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x10 ≠ .x29)]; exact hx29
    have hrA_30 : rA.getReg .x30 = m5B.getReg .x30 := by
      rw [getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
      simp only [r1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x10 ≠ .x30)]
    have hrA_18 : rA.getReg .x18 = (determinant row).pointer heap := by
      simp only [rA, sl_115_8, getReg_setPC, AluFast.execAluList, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
      have h10 : r1.getReg .x10 = BitVec.ofNat 64 row := by dsimp only [r1]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]
      have h29 : r1.getReg .x29 = BitVec.ofNat 64 heap := by
        simp only [r1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x10 ≠ .x29)]; exact hx29
      rw [show (BitVec.ofNat 6 12).toNat = 12 from rfl, h10, h29, detStride_const_val, detBase_const_val]; exact hdet_ptr row
    have d9 := w6_step_addi (regions := regs) (by decide) .x19 .x18 _ (w6_code_localLLL_at cfg 3792 123 rfl (by decide) _ rfl) rA rfl
      (val := (determinant row).pointer heap) (by rw [hrA_18, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero])
    let r10 := (rA.setReg .x19 ((determinant row).pointer heap)).setPC (pcAt 3793)
    have hr10_29 : r10.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hrA_29
    obtain ⟨u6, d10, hu6pc, hu6mem, hu6_20, hu6oth⟩ := w6_load_wide0_ex (regions := regs) (rd := .x20) (by decide) (by decide) (by decide) (by decide)
      (w6_code_localLLL_at cfg 3793 124 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3794 125 rfl (by decide) _ rfl)
      (w6_code_localLLL_at cfg 3795 126 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3796 127 rfl (by decide) _ rfl) r10 rfl hr10_29
    exact ⟨u6, cps_finish (((d0.trans cA).trans d9).trans d10) rfl (by decide) (by decide),
      hu6pc, by rw [hu6mem]; simp only [r10, rA, r1, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList],
      (hu6oth .x29 (by decide) (by decide)).trans hr10_29,
      (hu6oth .x30 (by decide) (by decide)).trans (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hrA_30),
      (hu6oth .x18 (by decide) (by decide)).trans (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hrA_18),
      (hu6oth .x19 (by decide) (by decide)).trans (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]),
      hu6_20⟩
  obtain ⟨u6, cU6, hu6_pc, hu6_mem, hu6_29, hu6_30, hu6_18, hu6_19, hu6_20⟩ := hsetup6
  have hu6_real : Realizes u6 heap v5 := realizes_of_memory hreal hu6_mem
  obtain ⟨m6, sm6, cm6, cM6, hm6_pc, hm6_real, hm6_ctrl, hm6_reg, hm6_fr, hsm6, hcm6⟩ :=
    hmul_lift 3797 (BitVec.ofNat 21 2094224) u6 v5 (determinant row) (determinant row) (wide 0)
      (by decide) (w6_code_localLLL_at cfg 3797 128 rfl (by decide) _ rfl) hu6_pc (by decide) hu6_real
      (lov34_row_lt1025 hsmall hinside) (lov34_row_lt1025 hsmall hinside) (by change 0 < 4; decide)
      (by simp [wide, determinant]) (by simp [wide, determinant]) hu6_18 hu6_19 hu6_20
      (hlen_of_abs u6 v5 _ 35137 hu6_real (lov34_row_lt1025 hsmall hinside) (by decide) hd_row)
      (hlen_of_abs u6 v5 _ 35137 hu6_real (lov34_row_lt1025 hsmall hinside) (by decide) hd_row) rfl
  let v6 := CellHeap64.assign v5 (wide 0) (v5 (determinant row) * v5 (determinant row))
  have hm6_29 : m6.getReg .x29 = BitVec.ofNat 64 heap := (hm6_reg .x29 (Or.inl rfl)).trans hu6_29
  have hm6_30 : m6.getReg .x30 = m5B.getReg .x30 := (hm6_reg .x30 (Or.inr rfl)).trans hu6_30
  have hB_abs : |v6 (wide 0)| < (2 : Int) ^ (32 * 70274) := by
    have heq : v6 (wide 0) = v5 (determinant row) * v5 (determinant row) := by
      simp [v6, CellHeap64.assign, wide]
    rw [heq, abs_mul, (congrArg ((2 : Int) ^ ·) (by decide : 32 * 70274 = 32 * 35137 + 32 * 35137)).trans (pow_add (2 : Int) _ _)]
    exact mul_lt_mul'' hd_row hd_row (abs_nonneg _) (abs_nonneg _)
  -- Call 7 (`3798..3808`): `wide 2 := wide 0 + wide 0` (= `2B`)
  obtain ⟨u7a, cP7_0, hu7a_pc, hu7a_mem, hu7a_18, hu7a_oth⟩ := w6_load_wide0_ex (regions := regs) (rd := .x18) (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3798 129 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3799 130 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3800 131 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3801 132 rfl (by decide) _ rfl) m6 hm6_pc hm6_29
  have cP7_1 := w6_step_addi (regions := regs) (by decide) .x19 .x18 _ (w6_code_localLLL_at cfg 3802 133 rfl (by decide) _ rfl) u7a hu7a_pc
    (val := (wide 0).pointer heap) (by rw [hu7a_18, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero])
  let u7b := (u7a.setReg .x19 ((wide 0).pointer heap)).setPC (pcAt 3803)
  obtain ⟨u7, cP7_2, hu7_pc, hu7_mem, hu7_20, hu7_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x20) 2 _ _ _ wide2_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3803 134 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3804 135 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3805 136 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3806 137 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3807 138 rfl (by decide) _ rfl) u7b rfl
    (by dsimp only [u7b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact (hu7a_oth .x29 (by decide) (by decide)).trans hm6_29)
  have cU7 := (cP7_0.trans cP7_1).trans cP7_2
  have hu7_m6 : u7.mem = m6.mem := hu7_mem.trans (by simp only [u7b, mem_setPC, mem_setReg_eq]; exact hu7a_mem)
  have hu7_real : Realizes u7 heap v6 := realizes_of_memory hm6_real hu7_m6
  obtain ⟨m7, sm7, cm7, cM7, hm7_pc, hm7_real, hm7_ctrl, hm7_reg, hm7_fr, hsm7, hcm7⟩ :=
    hadd_lift 3808 (BitVec.ofNat 21 2094396) false u7 v6 (wide 0) (wide 0) (wide 2)
      (by decide) (w6_code_localLLL_at cfg 3808 139 rfl (by decide) _ rfl) hu7_pc (by decide) hu7_real
      (by change 0 < 4; decide) (by change 0 < 4; decide) (by change 2 < 4; decide)
      (by simp [wide]) (by simp [wide])
      ((hu7_oth .x18 (by decide) (by decide)).trans (by dsimp only [u7b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hu7a_18))
      ((hu7_oth .x19 (by decide) (by decide)).trans (by dsimp only [u7b]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)])) hu7_20
      ((hlen_of_abs u7 v6 (wide 0) 70274 hu7_real (by change 0 < 4; decide) (by decide) hB_abs).trans (by decide))
      ((hlen_of_abs u7 v6 (wide 0) 70274 hu7_real (by change 0 < 4; decide) (by decide) hB_abs).trans (by decide)) rfl
  let v7 := CellHeap64.assign v6 (wide 2) (v6 (wide 0) + v6 (wide 0))
  have hm7_29 : m7.getReg .x29 = BitVec.ofNat 64 heap := (hm7_reg .x29 (Or.inl rfl)).trans ((hu7_oth .x29 (by decide) (by decide)).trans (by dsimp only [u7b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact (hu7a_oth .x29 (by decide) (by decide)).trans hm6_29))
  have hm7_30 : m7.getReg .x30 = m5B.getReg .x30 := (hm7_reg .x30 (Or.inr rfl)).trans ((hu7_oth .x30 (by decide) (by decide)).trans (by dsimp only [u7b]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact (hu7a_oth .x30 (by decide) (by decide)).trans hm6_30))
  have h2B_abs : |v7 (wide 2)| < (2 : Int) ^ (32 * 70275) := by
    have heq : v7 (wide 2) = v6 (wide 0) + v6 (wide 0) := by simp [v7, CellHeap64.assign, wide]
    rw [heq]; exact habs_add_step (m := 70274) (m' := 70275) rfl hB_abs hB_abs
  -- Call 8 (`3809..3823`): `wide 3 := wide 2 + wide 0` (= `3B`)
  obtain ⟨u8a, cP8_0, hu8a_pc, hu8a_mem, hu8a_18, hu8a_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x18) 2 _ _ _ wide2_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3809 140 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3810 141 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3811 142 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3812 143 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3813 144 rfl (by decide) _ rfl) m7 hm7_pc hm7_29
  obtain ⟨u8b, cP8_1, hu8b_pc, hu8b_mem, hu8b_19, hu8b_oth⟩ := w6_load_wide0_ex (regions := regs) (rd := .x19) (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3814 145 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3815 146 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3816 147 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3817 148 rfl (by decide) _ rfl) u8a hu8a_pc
    ((hu8a_oth .x29 (by decide) (by decide)).trans hm7_29)
  obtain ⟨u8, cP8_2, hu8_pc, hu8_mem, hu8_20, hu8_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x20) 3 _ _ _ wide3_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3818 149 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3819 150 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3820 151 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3821 152 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3822 153 rfl (by decide) _ rfl) u8b hu8b_pc ((hu8b_oth .x29 (by decide) (by decide)).trans ((hu8a_oth .x29 (by decide) (by decide)).trans hm7_29))
  have cU8 := (cP8_0.trans cP8_1).trans cP8_2
  have hu8_m7 : u8.mem = m7.mem := hu8_mem.trans (hu8b_mem.trans hu8a_mem)
  have hu8_real : Realizes u8 heap v7 := realizes_of_memory hm7_real hu8_m7
  obtain ⟨m8, sm8, cm8, cM8, hm8_pc, hm8_real, hm8_ctrl, hm8_reg, hm8_fr, hsm8, hcm8⟩ :=
    hadd_lift 3823 (BitVec.ofNat 21 2094336) false u8 v7 (wide 2) (wide 0) (wide 3)
      (by decide) (w6_code_localLLL_at cfg 3823 154 rfl (by decide) _ rfl) hu8_pc (by decide) hu8_real
      (by change 2 < 4; decide) (by change 0 < 4; decide) (by change 3 < 4; decide)
      (by simp [wide]) (by simp [wide])
      ((hu8_oth .x18 (by decide) (by decide)).trans ((hu8b_oth .x18 (by decide) (by decide)).trans hu8a_18))
      ((hu8_oth .x19 (by decide) (by decide)).trans hu8b_19) hu8_20
      ((hlen_of_abs u8 v7 (wide 2) 70275 hu8_real (by change 2 < 4; decide) (by decide) h2B_abs).trans (by decide))
      ((hlen_of_abs u8 v7 (wide 0) 70274 hu8_real (by change 0 < 4; decide) (by decide) (by rw [show v7 (wide 0) = v6 (wide 0) by simp [v7, CellHeap64.assign, wide]]; exact hB_abs)).trans (by decide)) rfl
  let v8 := CellHeap64.assign v7 (wide 3) (v7 (wide 2) + v7 (wide 0))
  have hm8_29 : m8.getReg .x29 = BitVec.ofNat 64 heap := (hm8_reg .x29 (Or.inl rfl)).trans ((hu8_oth .x29 (by decide) (by decide)).trans ((hu8b_oth .x29 (by decide) (by decide)).trans ((hu8a_oth .x29 (by decide) (by decide)).trans hm7_29)))
  have hm8_30 : m8.getReg .x30 = m5B.getReg .x30 := (hm8_reg .x30 (Or.inr rfl)).trans ((hu8_oth .x30 (by decide) (by decide)).trans ((hu8b_oth .x30 (by decide) (by decide)).trans ((hu8a_oth .x30 (by decide) (by decide)).trans hm7_30)))
  have h3B_abs : |v8 (wide 3)| < (2 : Int) ^ (32 * 70276) := by
    have heq : v8 (wide 3) = v7 (wide 2) + v6 (wide 0) := by simp [v8, v7, CellHeap64.assign, wide]
    rw [heq]
    exact habs_add_step (m := 70275) (m' := 70276) rfl h2B_abs (hB_abs.trans_le (pow_le_pow_right₀ (by decide) (by decide)))
  -- Call 9 (`3824..3839`): `wide 2 := wide 1 - wide 3` (= `4A - 3B`)
  obtain ⟨u9a, cP9_0, hu9a_pc, hu9a_mem, hu9a_18, hu9a_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x18) 1 _ _ _ wide1_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3824 155 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3825 156 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3826 157 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3827 158 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3828 159 rfl (by decide) _ rfl) m8 hm8_pc hm8_29
  obtain ⟨u9b, cP9_1, hu9b_pc, hu9b_mem, hu9b_19, hu9b_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x19) 3 _ _ _ wide3_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3829 160 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3830 161 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3831 162 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3832 163 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3833 164 rfl (by decide) _ rfl) u9a hu9a_pc ((hu9a_oth .x29 (by decide) (by decide)).trans hm8_29)
  obtain ⟨u9, cP9_2, hu9_pc, hu9_mem, hu9_20, hu9_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x20) 2 _ _ _ wide2_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3834 165 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3835 166 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3836 167 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3837 168 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3838 169 rfl (by decide) _ rfl) u9b hu9b_pc ((hu9b_oth .x29 (by decide) (by decide)).trans ((hu9a_oth .x29 (by decide) (by decide)).trans hm8_29))
  have cU9 := (cP9_0.trans cP9_1).trans cP9_2
  have hu9_m8 : u9.mem = m8.mem := hu9_mem.trans (hu9b_mem.trans hu9a_mem)
  have hu9_real : Realizes u9 heap v8 := realizes_of_memory hm8_real hu9_m8
  obtain ⟨m9, sm9, cm9, cM9, hm9_pc, hm9_real, hm9_ctrl, hm9_reg, hm9_fr, hsm9, hcm9⟩ :=
    hadd_lift 3839 (BitVec.ofNat 21 2094280) true u9 v8 (wide 1) (wide 3) (wide 2)
      (by decide) (w6_code_localLLL_at cfg 3839 170 rfl (by decide) _ rfl) hu9_pc (by decide) hu9_real
      (by change 1 < 4; decide) (by change 3 < 4; decide) (by change 2 < 4; decide)
      (by simp [wide]) (by simp [wide])
      ((hu9_oth .x18 (by decide) (by decide)).trans ((hu9b_oth .x18 (by decide) (by decide)).trans hu9a_18))
      ((hu9_oth .x19 (by decide) (by decide)).trans hu9b_19) hu9_20
      ((hlen_of_abs u9 v8 (wide 1) 70277 hu9_real (by change 1 < 4; decide) (by decide) (by rw [show v8 (wide 1) = v5 (wide 1) by simp [v8, v7, v6, CellHeap64.assign, wide]]; exact h4A_abs)).trans (by decide))
      ((hlen_of_abs u9 v8 (wide 3) 70276 hu9_real (by change 3 < 4; decide) (by decide) h3B_abs).trans (by decide)) rfl
  let v9 := CellHeap64.assign v8 (wide 2) (v8 (wide 1) - v8 (wide 3))
  have hm9_29 : m9.getReg .x29 = BitVec.ofNat 64 heap := (hm9_reg .x29 (Or.inl rfl)).trans ((hu9_oth .x29 (by decide) (by decide)).trans ((hu9b_oth .x29 (by decide) (by decide)).trans ((hu9a_oth .x29 (by decide) (by decide)).trans hm8_29)))
  have hm9_30 : m9.getReg .x30 = m5B.getReg .x30 := (hm9_reg .x30 (Or.inr rfl)).trans ((hu9_oth .x30 (by decide) (by decide)).trans ((hu9b_oth .x30 (by decide) (by decide)).trans ((hu9a_oth .x30 (by decide) (by decide)).trans hm8_30)))
  -- Reload `x28 = w6Base` (`3840..3844`), load `x2 = (wide 2).pointer` (`3845..3849`), exact sign check (`3850..3856`), return (`3857..3858`)!
  have cB3 := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := 3840) (heap := heap) (rd := .x28)
    (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3840 171 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3841 172 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3842 173 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3843 174 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3844 175 rfl (by decide) _ rfl) m9 hm9_pc hm9_29
  let m9B := (m9.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt 3845)
  obtain ⟨m9W, cW2, hm9W_pc, hm9W_mem, hm9W_2, hm9W_oth⟩ := w6_load_widek_ex (regions := regs) (rd := .x2) 2 _ _ _ wide2_const_val (by decide) (by decide) (by decide) (by decide)
    (w6_code_localLLL_at cfg 3845 176 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3846 177 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3847 178 rfl (by decide) _ rfl) (w6_code_localLLL_at cfg 3848 179 rfl (by decide) _ rfl)
    (w6_code_localLLL_at cfg 3849 180 rfl (by decide) _ rfl) m9B rfl (by dsimp only [m9B]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hm9_29)
  have hm9W_m9 : m9W.mem = m9.mem := hm9W_mem.trans (by simp only [m9B, mem_setPC, mem_setReg_eq])
  have cSgn := w6_sign_check_wide2 hs hkp hp m9W v9 hm9W_pc hm9W_2 (realizes_of_memory hm9_real hm9W_m9)
  let m9S := (((m9W.setReg .x10 (if v9 (CellReduction64.wide 2) < 0 then 1#64 else 0#64)).setReg .x3
        (if BitVec.ult 0#64 (CellNegative64.marker m9W ((CellReduction64.wide 2).pointer heap)) then 1#64 else 0#64)).setReg .x4
        (m9W.getMem ((CellReduction64.wide 2).pointer heap))).setPC (pcAt 3857)
  have hm9_ra : m9.getMem (w6CtrlAddr heap CTRL_RA_SAVE) = retPC := by
    have hout : OutsideRegions (w6TightRegs cfg p k a b) (w6Addr heap (CTRL_RA_SAVE * 8)) :=
      w6Addr_outside_tightRegs (off := CTRL_RA_SAVE * 8) (by decide) (by decide) hf.2.2.2.1
    rw [w6CtrlAddr_eq]
    rw [hm9_fr (w6Addr heap (CTRL_RA_SAVE * 8)) hout, getMem_of_mem_eq hu9_m8 _,
      hm8_fr (w6Addr heap (CTRL_RA_SAVE * 8)) hout, getMem_of_mem_eq hu8_m7 _,
      hm7_fr (w6Addr heap (CTRL_RA_SAVE * 8)) hout, getMem_of_mem_eq hu7_m6 _,
      hm6_fr (w6Addr heap (CTRL_RA_SAVE * 8)) hout, getMem_of_mem_eq hu6_mem _,
      ← w6CtrlAddr_eq]
    exact hra
  have cRetLd := w6_step_ld (regions := regs) (by decide) .x1 .x28 _ (w6_code_localLLL_at cfg 3857 188 rfl (by decide) _ rfl)
    m9S rfl (addr := w6CtrlAddr heap CTRL_RA_SAVE) (val := retPC)
    (by
      dsimp only [m9S]
      rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide),
        getReg_setReg_ne _ _ _ (by decide), hm9W_oth .x28 (by decide) (by decide)]
      dsimp only [m9B]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]
      exact w6_ctrl_addr_eq heap CTRL_RA_SAVE (by decide))
    (hs.w6_rw hkp hp (off := CTRL_RA_SAVE * 8) (by decide) (by decide))
    (by simp only [m9S, getMem_setPC, getMem_setReg]; exact (getMem_of_mem_eq hm9W_m9 _).trans hm9_ra)
  let m9R := (m9S.setReg .x1 retPC).setPC (pcAt 3858)
  have cRetJmp := w6_step_jalr_x0 (regions := regs) (by decide) .x1 (w6_code_localLLL_at cfg 3858 189 rfl (by decide) _ rfl)
    m9R rfl (by dsimp only [m9R]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]) hret_even
  have hv9_val : v9 (wide 2) = v5 (wide 1) - 3 * v5 (determinant row) ^ 2 := by
    have h9 : v9 (wide 2) = v8 (wide 1) - v8 (wide 3) := by simp only [v9, CellHeap64.assign, ite_true]
    have h81 : v8 (wide 1) = v5 (wide 1) := by simp only [v8, v7, v6, CellHeap64.assign, wide, Cell.mk.injEq, true_and, Nat.reduceEqDiff, ite_false]
    have h83 : v8 (wide 3) = v7 (wide 2) + v7 (wide 0) := by simp only [v8, CellHeap64.assign, ite_true]
    have h70 : v7 (wide 0) = v6 (wide 0) := by simp only [v7, CellHeap64.assign, wide, Cell.mk.injEq, true_and, Nat.reduceEqDiff, ite_false]
    have h72 : v7 (wide 2) = v6 (wide 0) + v6 (wide 0) := by simp only [v7, CellHeap64.assign, ite_true]
    have h60 : v6 (wide 0) = v5 (determinant row) * v5 (determinant row) := by simp only [v6, CellHeap64.assign, ite_true]
    rw [h9, h81, h83, h70, h72, h60]; ring
  have hv9_nonwide : ∀ cell : Cell, cell.kind ≠ .wide → v9 cell = v5 cell := by
    intro cell hnw
    have hne : ∀ j, cell ≠ wide j := fun j h => hnw (congrArg Cell.kind h)
    have step : ∀ (h : Heap) (j : Nat) (x : Int), CellHeap64.assign h (wide j) x cell = h cell :=
      fun h j x => by simp only [CellHeap64.assign, ite_eq_right (hne j)]
    change CellHeap64.assign v8 (wide 2) _ cell = _
    rw [step]; change CellHeap64.assign v7 (wide 3) _ cell = _
    rw [step]; change CellHeap64.assign v6 (wide 2) _ cell = _
    rw [step]; change CellHeap64.assign v5 (wide 0) _ cell = _
    rw [step]
  have cPartB := (((((((((cU6.trans cM6).trans cU7).trans cM7).trans cU8).trans cM8).trans cU9).trans cM9).trans (((cB3.trans cW2).trans cSgn).trans (cRetLd.trans cRetJmp))))
  refine ⟨_, _, _, v9, cPartB, rfl,
    by dsimp only [m9R, m9S]; rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), getReg_setReg_self _ _ (by decide), hv9_val],
    by dsimp only [m9R, m9S]; rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), hm9W_oth .x28 (by decide) (by decide)]; dsimp only [m9B]; rw [getReg_setPC, getReg_setReg_self _ _ (by decide)],
    by dsimp only [m9R, m9S]; rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), hm9W_oth .x29 (by decide) (by decide)]; dsimp only [m9B]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hm9_29,
    by dsimp only [m9R, m9S]; rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), getReg_setReg_ne _ _ _ (by decide), hm9W_oth .x30 (by decide) (by decide)]; dsimp only [m9B]; rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hm9_30,
    realizes_of_memory hm9_real (by simp only [m9R, m9S, mem_setPC, mem_setReg_eq, hm9W_m9]),
    hv9_nonwide, ?_, ?_,
    lov34_partB_steps hsm6 hsm7 hsm8 hsm9,
    lov34_partB_cycles hcm6 hcm7 hcm8 hcm9⟩
  · intro slot hsl
    simp only [m9R, m9S, getMem_setPC, getMem_setReg]
    rw [getMem_of_mem_eq hm9W_m9 _,
      hm9_ctrl slot hsl, getMem_of_mem_eq hu9_m8 _,
      hm8_ctrl slot hsl, getMem_of_mem_eq hu8_m7 _,
      hm7_ctrl slot hsl, getMem_of_mem_eq hu7_m6 _,
      hm6_ctrl slot hsl, getMem_of_mem_eq hu6_mem _]
  · intro off hoff hal
    have hout := w6Addr_outside_tightRegs hoff hal hf.2.2.2.1
    simp only [m9R, m9S, getMem_setPC, getMem_setReg]
    rw [getMem_of_mem_eq hm9W_m9 _,
      hm9_fr (w6Addr heap off) hout, getMem_of_mem_eq hu9_m8 _,
      hm8_fr (w6Addr heap off) hout, getMem_of_mem_eq hu8_m7 _,
      hm7_fr (w6Addr heap off) hout, getMem_of_mem_eq hu7_m6 _,
      hm6_fr (w6Addr heap off) hout, getMem_of_mem_eq hu6_mem _]

/-- Exact arbitrary-precision `δ = 3/4` Lovász check `fn_test_lovasz34(x10 = row)` (`LBL_fn_test_lovasz34 = 3698`). -/
theorem w6_test_lovasz34_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n row : Nat) (values : Heap) (st : Core.State n n) (s : State) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_test_lovasz34)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 row)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hsmall : n ≤ 1024) (hpos : 1 ≤ row) (hinside : row < n)
    (hreal : Realizes s (w6Heap cfg p k a b) values)
    (hview : Controller64.NativeView (project values) st)
    (hbdry : TargetBounds.Boundary st)
    (hconst : CellLovasz64.Constants values) :
    let rFin : Fin n := ⟨row, hinside⟩
    let fails34 : Prop :=
      4 * (D st rFin.succ * D st (Hex.GramSchmidt.prevRow rFin hpos).castSucc +
        Nu st rFin (Hex.GramSchmidt.prevRow rFin hpos) ^ 2) < 3 * (D st rFin.castSucc) ^ 2
    ∃ (t : State) (steps cycles : Nat) (values1 : Heap),
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t steps cycles ∧
      t.pc = retPC ∧
      t.getReg .x10 = (if fails34 then 1#64 else 0#64) ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t (w6Heap cfg p k a b) values1 ∧
      Controller64.NativeView (project values1) st ∧
      CellLovasz64.Constants values1 ∧
      (∀ slot < 64, t.getMem (slotAddress (w6Heap cfg p k a b) slot) = s.getMem (slotAddress (w6Heap cfg p k a b) slot)) ∧
      W6ExtraPreservedExcept (w6Heap cfg p k a b) s t [CTRL_TMP0, CTRL_RA_SAVE] ∧
      steps ≤ 60000000000 ∧
      cycles ≤ 60000000000 := by
  let rFin : Fin n := ⟨row, hinside⟩
  have hd_le : ∀ j, j ≤ n → |values (determinant j)| < (2 : Int) ^ (32 * 35137) := by
    intro j hj
    have hj_lt : j < n + 1 := Nat.lt_succ_of_le hj
    have hv := hview.determinant ⟨j, hj_lt⟩
    change values (determinant j) = D st ⟨j, hj_lt⟩ at hv
    rw [hv, abs_of_pos (hbdry.determinant ⟨j, hj_lt⟩).1]
    exact (hbdry.determinant ⟨j, hj_lt⟩).2.trans_lt (pow_lt_pow_right₀ (by decide) (by clear hbdry hview hreal hconst hv; omega))
  have hnu_le : |values (nu row (row - 1))| < (2 : Int) ^ (32 * 35137) := by
    have hrm1_lt : row - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le row 1) hinside
    have hrm1_lt_r : row - 1 < row := Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hpos) (by decide)
    have hv := hview.coefficient rFin ⟨row - 1, hrm1_lt⟩ hrm1_lt_r
    change values (nu row (row - 1)) = Nu st rFin ⟨row - 1, hrm1_lt⟩ at hv
    rw [hv]
    exact (hbdry.coefficient rFin ⟨row - 1, hrm1_lt⟩ hrm1_lt_r).trans_le
      (by unfold TargetBounds.boundaryNuLimit; exact pow_le_pow_right₀ (by decide) (by clear hbdry hview hreal hconst hv hd_le; omega))
  obtain ⟨m5B, stA, cyA, v5, cA, hm5_pc, hm5_28, hm5_29, hm5_30, hm5_real, hv5_w1, hv5_abs, hv5_nw,
    hm5_tmp0, hm5_ra, hm5_sl, hm5_ex, hstA, hcyA⟩ :=
    lov34_partA hs hkp hp n row values s retPC hpc hx1 hx10 hx28 hx29 hsmall hpos hinside hreal hd_le hnu_le
  have hv5_drow : v5 (determinant row) = values (determinant row) :=
    hv5_nw (determinant row) (by show Kind.determinant ≠ .wide; decide)
  obtain ⟨t, stB, cyB, v9, cB, ht_pc, ht_10, ht_28, ht_29, ht_30, ht_real, hv9_nw, ht_sl, ht_ex, hstB, hcyB⟩ :=
    lov34_partB hs hkp hp n row v5 m5B retPC hm5_pc hret_even hm5_28 hm5_29 hsmall hinside hm5_real
      (by rw [hv5_drow]; exact hd_le row (Nat.le_of_lt hinside)) hv5_abs hm5_tmp0 hm5_ra
  have hv9_nonwide : ∀ cell : Cell, cell.kind ≠ .wide → v9 cell = values cell :=
    fun cell hnw => (hv9_nw cell hnw).trans (hv5_nw cell hnw)
  have hiff : (v5 (wide 1) - 3 * v5 (determinant row) ^ 2 < 0) ↔
      (4 * (D st rFin.succ * D st (Hex.GramSchmidt.prevRow rFin hpos).castSucc +
        Nu st rFin (Hex.GramSchmidt.prevRow rFin hpos) ^ 2) < 3 * (D st rFin.castSucc) ^ 2) := by
    have hd1 : values (determinant (row + 1)) = D st rFin.succ := hview.determinant rFin.succ
    have hd0 : values (determinant (row - 1)) = D st (Hex.GramSchmidt.prevRow rFin hpos).castSucc :=
      hview.determinant (Hex.GramSchmidt.prevRow rFin hpos).castSucc
    have hdc : values (determinant row) = D st rFin.castSucc := hview.determinant rFin.castSucc
    have hnu : values (nu row (row - 1)) = Nu st rFin (Hex.GramSchmidt.prevRow rFin hpos) :=
      hview.coefficient rFin (Hex.GramSchmidt.prevRow rFin hpos)
        (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hpos) (by decide))
    rw [hv5_w1, hv5_drow, hd1, hd0, hdc, hnu]
    have hsq : Nu st rFin (Hex.GramSchmidt.prevRow rFin hpos) * Nu st rFin (Hex.GramSchmidt.prevRow rFin hpos) =
        Nu st rFin (Hex.GramSchmidt.prevRow rFin hpos) ^ 2 := by ring
    rw [hsq]; exact sub_lt_zero
  refine ⟨t, stA + stB, cyA + cyB, v9, cA.trans cB, ht_pc, by rw [ht_10]; simp only [hiff]; rfl, ht_28, ht_29, ht_30.trans hm5_30,
    ht_real,
    ⟨fun i j => (hv9_nonwide (basis i.val j.val) (by show Kind.basis ≠ .wide; decide)).trans (hview.basis i j),
     fun i j h => (hv9_nonwide (nu i.val j.val) (by show Kind.nu ≠ .wide; decide)).trans (hview.coefficient i j h),
     fun j => (hv9_nonwide (determinant j.val) (by show Kind.determinant ≠ .wide; decide)).trans (hview.determinant j)⟩,
    ⟨(hv9_nonwide _ (by decide)).trans hconst.1, (hv9_nonwide _ (by decide)).trans hconst.2⟩,
    fun slot hsl => (ht_sl slot hsl).trans (hm5_sl slot hsl),
    fun off hoff hal hnc => (ht_ex off hoff hal).trans (hm5_ex off hoff hal hnc),
    (Nat.add_le_add hstA hstB).trans (by decide), (Nat.add_le_add hcyA hcyB).trans (by decide)⟩

#print axioms w6_call_hexlll_at
#print axioms w6_local_lll_at
#print axioms w6_test_lovasz34_at

end HermiteSVP.W6.ExecLocal
