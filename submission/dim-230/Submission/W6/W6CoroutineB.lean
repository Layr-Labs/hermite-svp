import Submission.W6.W6CoroutineB2

/-!
# Wave-6 `fn_solve_block` Part 3: `Dm-2HKZ` Boundary Loop (`W6CoroutineB`)

Certifies `w6_sb_dm2_loop_at` (`6336..6437 → 6438`), re-exporting all of `W6CoroutineB1` and
`W6CoroutineB2` in `namespace HermiteSVP.W6.CoroutineB`:
- `w6_sb_dm2_iter_prefix_at`: shared iteration prefix `6336..6403` (`sb_hkz1` + `sb_hkz2` +
  `fn_call_reduce_test(pos + m)` + `LD x2, CTRL_LOVASZ_RES`).
- `w6_sb_dm2_loop_at`: proves termination in `K ≤ 30 * (m * b_prev)` (INNER) or
  `K ≤ (21 * (m * b_prev)) / 20` (TOP) boundary swaps via `dm2hkz_inner_swaps_le` /
  `dm2hkz_top34_swaps_le`, outputting every hypothesis required by `inner_build_W6BlockHyp`,
  `top_build_W6Top34BlockHyp`, `drop_2p19_of_dm2`, and `w6_sb_enum_tail_at`.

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

/-! ## Section 3: `w6_sb_dm2_loop_at` (`6336..6437 → 6438`) -/

/-- Shared iteration prefix (`6336..6403`): resets `i := 0`, runs `sb_hkz1`, sets `i := m`,
runs `sb_hkz2`, calls `fn_call_reduce_test(pos + m)`, and loads `CTRL_LOVASZ_RES` into `x2`. -/
private theorem w6_sb_dm2_iter_prefix_at {maxDim S a b p k n pos s_len b_prev m sp : Nat} {cfg : W6Config}
    {cBound : Nat → Nat}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 175) (hstop : pos + s_len ≤ n)
    (hb2 : 2 ≤ b_prev) (hm1 : 1 ≤ m) (hmb : m + b_prev = s_len) (hm_le_bp : m ≤ b_prev)
    (hbp126 : b_prev ≤ 132) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hChild : W6ChildSpec cfg maxDim S a b p k n sp b_prev cBound)
    (stC : Core.State n n) (valsC : Heap) (sC : State)
    (hpcC : sC.pc = pcAt 6336)
    (hx28C : sC.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29C : sC.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hsl2C : sC.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hN_C : sC.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hspC : sC.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfrP : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfrS : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfrM : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 4) = BitVec.ofNat 64 m)
    (hrealC : Realizes sC (w6Heap cfg p k a b) valsC)
    (hviewC : Controller64.NativeView (project valsC) stC)
    (hbdryC : TargetBounds.Boundary stC)
    (hconstC : CellLovasz64.Constants valsC)
    (hredC : PrefixSizeReduced stC.b (pos + m))
    (hceC : W6CEValid sC (w6Heap cfg p k a b) b_prev) :
    let heap := w6Heap cfg p k a b
    let hkz1Cy := ((List.range' 2 (m - 1)).map cBound).sum
    let hkz2Cy := ((List.range' 2 (b_prev - 1)).map cBound).sum
    ∃ u7 u8 stP cyP vals2 stH2,
      let phaseVals := CellReductionRow64.phase vals2 n (pos + m)
      let measured := CellLovasz64.state phaseVals (pos + m)
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) sC u8 stP cyP ∧
      u8 = (u7.setReg .x2 (if CellOuter64.negative measured then 1#64 else 0#64)).setPC (pcAt 6403) ∧
      u7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      u7.getReg .x29 = BitVec.ofNat 64 heap ∧
      u7.getReg .x30 = sC.getReg .x30 ∧
      Realizes u7 heap measured ∧
      Controller64.NativeView (project phaseVals) stH2 ∧
      CellLovasz64.Constants phaseVals ∧
      TargetBounds.Boundary stH2 ∧
      PrefixSizeReduced stH2.b (pos + s_len) ∧
      (∀ j < m - 1, W6ApproxSVP stH2 (pos + j) (m - j)) ∧
      (∀ j, m ≤ j → j < s_len - 1 → W6ApproxSVP stH2 (pos + j) (s_len - j)) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stC.b stH2.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stH2.b n le_rfl = Hex.GramSchmidt.Int.gramDet stC.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stH2.b v ↔ Hex.Matrix.memLattice stC.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stH2 j = D stC j) ∧
      D stH2 ⟨pos + m, by omega⟩ = D stC ⟨pos + m, by omega⟩ ∧
      u7.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → u7.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f)) ∧
      W6FramePreserved heap (sp - 1) sC u7 ∧
      stP ≤ hkz1Cy + hkz2Cy + W6_C_RED_TEST + 8000 ∧
      cyP ≤ hkz1Cy + hkz2Cy + W6_C_RED_TEST + 8000 := by
  intro heap hkz1Cy hkz2Cy
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    ca_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hhkz1_sum : ((List.range' 0 (m - 1 - 0)).map fun u => cBound (m - u)).sum = hkz1Cy := by
    simpa only [Nat.sub_zero, hkz1Cy] using sum_rev_range' cBound 0 m (Nat.zero_le _)
  have hhkz2_sum : ((List.range' m (s_len - 1 - m)).map fun u => cBound (s_len - u)).sum = hkz2Cy := by
    have h1 := sum_rev_range' cBound m s_len (by omega)
    simpa only [show s_len - 1 - m = b_prev - 1 by omega, hkz2Cy] using h1
  have hcap_red : CapacityBudget.phaseCap + 50 ≤ W6_C_RED_TEST := Nat.le_of_ble_eq_true (by decide)
  obtain ⟨u0, cFr0, hu0_pc, hu0_mem, hu0_4, hu0_keep⟩ :=
    w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6336) (by rw [w6Image_code_length]; omega)
      (w6_code_solveBlock_p4_at cfg 6336 46 rfl (by decide) _ rfl)
      (w6_frame_x4_slice_p4 cfg 47 (by decide) rfl) sC hpcC hx28C hspC
  have cSd0 := w6_step_sd (regions := regs) (by decide) .x4 .x0 _ (w6_code_solveBlock_p4_at cfg 6342 52 rfl (by decide) _ rfl) u0 hu0_pc
    (addr := w6StackAddr heap (sp - 1) 7) (val := 0#64)
    (by rw [hu0_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) (getReg_x0 _)
  let u1 := (u0.setMem (w6StackAddr heap (sp - 1) 7) 0#64).setPC (pcAt 6343)
  have hfw0 : W6OnlyWrites heap sC u1 (fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) :=
    (W6OnlyWrites.of_mem_eq (s := sC) (t := u0) hu0_mem).trans
      ((W6OnlyWrites.setMem_w6 (s := u0) (P := fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 rfl).trans
        (W6OnlyWrites.of_mem_eq (t := u1) (mem_setPC _ _)))
  have hfp0 : W6FramePreserved heap (sp - 1) sC u1 :=
    w6OnlyWrites_framePreserved hsp1 (by omega) hsp_lt hfw0 (fun off hoff => by
      subst hoff; have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl; have hWc : W6_CE_OFF = 9480 := rfl; simp only [hWs, hWf, hWc]
      refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;>
        (dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE] at h; omega), by omega, by omega⟩)
  -- `sb_hkz1`: `6343 → 6370`
  obtain ⟨u2, st1, cy1, vals1, stH1, cH1, hu2_pc, hu2_4, hu2_9, hu2_28, hu2_29, hu2_30, hu2_real, hu2_view, hu2_bdry, hu2_const,
    hu2_red, hu2_svp1, hu2_span, hu2_det, hu2_lat, hu2_Dout, hu2_sp, hu2_fr, hu2_fp, hst1, hcy1⟩ :=
    w6_sb_hkz1_at hs hkp hp hn hm1 hm_le_bp (by omega) hsp1 hsp5 (by omega) hChild 0 (Nat.zero_le _)
      stC valsC u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setMem]; exact (hu0_keep .x28 (by decide) (by decide) (by decide)).trans hx28C)
      (by simp only [u1, getReg_setPC, getReg_setMem]; exact (hu0_keep .x29 (by decide) (by decide) (by decide)).trans hx29C)
      ((hfp0.1 2 (by simp)).trans hsl2C) ((hfp0.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN_C)
      ((hfw0.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_STACK_OFF = 512 := rfl; dsimp only [CTRL_SP]; omega) hsp_lt).trans hspC)
      ((hfw0.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans hfrP)
      ((hfw0.read_w6 (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2 (by omega) hsp_lt).trans hfrM)
      (by simp only [u1, getMem_setPC]; exact MachineState.getMem_setMem_eq)
      (hfw0.realizes hrealC hsp_lt) hviewC hbdryC hconstC (by rw [ite_eq_left rfl]; exact hredC) (hfp0.ceValid (by omega) hceC) (fun _ h => by omega)
  -- `6370`: `SD x4, x9, 56` (`i := m`)
  have cSdm := w6_step_sd (regions := regs) (by decide) .x4 .x9 _ (w6_code_solveBlock_p4_at cfg 6370 80 rfl (by decide) _ rfl) u2 hu2_pc
    (addr := w6StackAddr heap (sp - 1) 7) (val := BitVec.ofNat 64 m)
    (by rw [hu2_4]; exact ca_stack_field_eq heap (sp - 1) 7 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2) hu2_9
  let u2m := (u2.setMem (w6StackAddr heap (sp - 1) 7) (BitVec.ofNat 64 m)).setPC (pcAt 6371)
  have hfw2m : W6OnlyWrites heap u2 u2m (fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) :=
    (W6OnlyWrites.setMem_w6 (s := u2) (P := fun off => off = W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + 7) * 8) (hfr_ok 7 (by decide)).1 (hfr_ok 7 (by decide)).2 rfl).trans
      (W6OnlyWrites.of_mem_eq (t := u2m) (mem_setPC _ _))
  have hfp2m : W6FramePreserved heap (sp - 1) u2 u2m :=
    w6OnlyWrites_framePreserved hsp1 (by omega) hsp_lt hfw2m (fun off hoff => by
      subst hoff; have hWs : W6_STACK_OFF = 512 := rfl; have hWf : W6_FRAME_WORDS = 16 := rfl; have hWc : W6_CE_OFF = 9480 := rfl; simp only [hWs, hWf, hWc]
      refine ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h|h|h|h|h) <;>
        (dsimp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE] at h; omega), by omega, by omega⟩)
  have hfp_to2m : W6FramePreserved heap (sp - 1) sC u2m := (hfp0.trans hu2_fp).trans hfp2m
  -- `sb_hkz2`: `6371 → 6398`
  obtain ⟨u3, st2, cy2, vals2, stH2, cH2, hu3_pc, hu3_4, hu3_28, hu3_29, hu3_30, hu3_real, hu3_view, hu3_bdry, hu3_const,
    hu3_red, hu3_svp2, hu3_span, hu3_det, hu3_lat, hu3_Dout, hu3_sp, hu3_fr, hu3_fp, hst2, hcy2⟩ :=
    w6_sb_hkz2_at hs hkp hp hn hm1 (by omega) (by omega) hstop hsp1 hsp5 (by omega) hChild m le_rfl (by omega)
      stH1 vals1 u2m rfl
      (by simp only [u2m, getReg_setPC, getReg_setMem, hu2_28]) (by simp only [u2m, getReg_setPC, getReg_setMem, hu2_29])
      ((hfp_to2m.1 2 (by simp)).trans hsl2C) ((hfp_to2m.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN_C)
      ((hfw2m.read_ctrl (idx := CTRL_SP) (by decide) (by have : W6_STACK_OFF = 512 := rfl; dsimp only [CTRL_SP]; omega) hsp_lt).trans hu2_sp)
      ((hfw2m.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans ((hu2_fr 0 (by decide) (by decide)).trans ((hfw0.read_w6 (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2 (by omega) hsp_lt).trans hfrP)))
      ((hfw2m.read_w6 (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 (by omega) hsp_lt).trans ((hu2_fr 1 (by decide) (by decide)).trans ((hfw0.read_w6 (hfr_ok 1 (by decide)).1 (hfr_ok 1 (by decide)).2 (by omega) hsp_lt).trans hfrS)))
      (by simp only [u2m, getMem_setPC]; exact MachineState.getMem_setMem_eq)
      (hfw2m.realizes hu2_real hsp_lt) hu2_view hu2_bdry hu2_const (by rw [ite_eq_left rfl]; exact hu2_red)
      (hfp_to2m.ceValid (by omega) hceC) (fun _ h1 h2 => by omega)
  have hfp_to3 : W6FramePreserved heap (sp - 1) sC u3 := hfp_to2m.trans hu3_fp
  have hu3_frS : ∀ f < 16, f ≠ 7 → u3.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f) := fun f hf h7 =>
    (hu3_fr f hf h7).trans ((hfw2m.read_w6 (hfr_ok f hf).1 (hfr_ok f hf).2 (by omega) hsp_lt).trans
      ((hu2_fr f hf h7).trans (hfw0.read_w6 (hfr_ok f hf).1 (hfr_ok f hf).2 (by omega) hsp_lt)))
  have hu3_30s : u3.getReg .x30 = sC.getReg .x30 :=
    hu3_30.trans (by simp only [u2m, getReg_setPC, getReg_setMem]; exact hu2_30.trans (by simp only [u1, getReg_setPC, getReg_setMem]; exact hu0_keep .x30 (by decide) (by decide) (by decide)))
  have hsvp1_H2 : ∀ j < m - 1, W6ApproxSVP stH2 (pos + j) (m - j) := fun j hj => by
    have hsp_j : BlockSubspaceSpan stH1.b stH2.b (pos + j) (m - j) := by
      refine ⟨fun r hr => (hu3_span (pos + s_len) le_rfl hstop).1 r (by omega), fun r hr1 hr2 => ?_⟩
      have heq := (hu3_span (pos + s_len) le_rfl hstop).1 r (by omega)
      refine ⟨fun u => if u.1 = r.1 then 1 else 0, fun col => ?_⟩
      rw [heq, Finset.sum_eq_single ⟨r.1, by omega⟩]
      · simp
      · intro u _ hne; have : u.1 ≠ r.1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact w6_approxSVP_transfer hu2_bdry hu3_bdry (by omega) (by omega) hsp_j
      (hu3_Dout ⟨pos + j, by omega⟩ (Or.inl (by dsimp; omega)))
      (hu3_Dout ⟨pos + j + 1, by omega⟩ (Or.inl (by dsimp; omega)))
      (hu2_svp1 j hj)
  have hspan_H2 : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stC.b stH2.b pos (bound - pos) :=
    fun bound hb1 hb2' =>
      (hu2_span bound (by omega) hb2').trans
        (blockSubspaceSpan_lift_subblock (pos := pos) (s := s_len) (pos' := pos + m) (s' := s_len - m)
          (by omega) (by omega) (by simpa only [show pos + m + (s_len - m) = pos + s_len by omega] using hu3_span) bound hb1 hb2')
  have hD_H2_out : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stH2 j = D stC j := fun j hj =>
    (hu3_Dout j (by rcases hj with hj | hj <;> omega)).trans (hu2_Dout j (by rcases hj with hj | hj <;> omega))
  have hD_H2_m : D stH2 ⟨pos + m, by omega⟩ = D stC ⟨pos + m, by omega⟩ :=
    (hu3_Dout ⟨pos + m, by omega⟩ (Or.inl le_rfl)).trans (hu2_Dout ⟨pos + m, by omega⟩ (Or.inr le_rfl))
  -- `6398..6403`: `fn_call_reduce_test(pos + m)` + `LD x2, CTRL_LOVASZ_RES`
  have c5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6398 108 rfl (by decide) _ rfl) u3 hu3_pc
    (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
    (by rw [hu3_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((hu3_frS 0 (by decide) (by decide)).trans hfrP)
  let u4 := (u3.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6399)
  have c9 := w6_step_ld (regions := regs) (by decide) .x9 .x4 _ (w6_code_solveBlock_p4_at cfg 6399 109 rfl (by decide) _ rfl) u4 rfl
    (addr := w6StackAddr heap (sp - 1) 4) (val := BitVec.ofNat 64 m)
    (by simp only [u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_4]; exact ca_stack_field_eq heap (sp - 1) 4 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2) (by simp only [u4, getMem_setPC, getMem_setReg]; exact (hu3_frS 4 (by decide) (by decide)).trans hfrM)
  let u5 := (u4.setReg .x9 (BitVec.ofNat 64 m)).setPC (pcAt 6400)
  have c10 := w6_step_add (regions := regs) (by decide) .x10 .x5 .x9 (w6_code_solveBlock_p4_at cfg 6400 110 rfl (by decide) _ rfl) u5 rfl
    (val := BitVec.ofNat 64 (pos + m))
    (by simp only [u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
  let u6 := (u5.setReg .x10 (BitVec.ofNat 64 (pos + m))).setPC (pcAt 6401)
  have cJalR := w6_step_jal_x1 (regions := regs) (target := LBL_fn_call_reduce_test) (by decide) (BitVec.ofNat 21 2086128)
    (w6_code_solveBlock_p4_at cfg 6401 111 rfl (by decide) _ rfl) u6 rfl (by decide)
  let uCallR := (u6.setReg .x1 (pcAt 6402)).setPC (pcAt LBL_fn_call_reduce_test)
  have huCR_mem : uCallR.mem = u3.mem := by simp only [uCallR, u6, u5, u4, mem_setPC, mem_setReg_eq]
  let rFin : Fin n := ⟨pos + m, by omega⟩
  have hsr_id : stH2.sizeReduce (pos + m) = stH2 := sizeReduce_eq_self_of_prefixSizeReduced hu3_bdry (by omega) (hu3_red.mono (by omega))
  have hps := w6_phase_safe_realized vals2 stH2 rFin hn hu3_view hu3_bdry (hu3_red.mono (by dsimp [rFin]; omega)) u3 heap hu3_real
  have hpv0 := CellReductionRow64.phase_native vals2 stH2 rFin hn hu3_view
  have hpv : Controller64.NativeView (project (CellReductionRow64.phase vals2 n (pos + m))) stH2 := hsr_id ▸ hpv0
  have hpc3 := CellPersistent64.phase_constants vals2 n (pos + m) hu3_const
  have hct : CellSafety64.Digits (CellReductionRow64.phase vals2 n (pos + m) CellLovasz64.constantThree) 1 := by
    rw [hpc3.1]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
  have hcf : CellSafety64.Digits (CellReductionRow64.phase vals2 n (pos + m) CellLovasz64.constantFifty) 1 := by
    rw [hpc3.2]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
  have hls := CellLovaszSafety64.native_safe (CellReductionRow64.phase vals2 n (pos + m)) (stH2.sizeReduce (pos + m))
    rFin (by dsimp [rFin]; omega) hn hpv0 (hu3_bdry.phase hn rFin) hct hcf
  obtain ⟨u7, stRd, cyRd, cRd, hu7_pc, hu7_28, hu7_29, hu7_30, hu7_real, hu7_lov, hu7_slots, hu7_ext, hstRd, hcyRd⟩ :=
    w6_call_reduce_test_at hs hkp hp n (pos + m) vals2 uCallR (pcAt 6402) rfl
      (by simp only [uCallR, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6402)
      (by simp only [uCallR, u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [uCallR, u6, u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_28])
      (by simp only [uCallR, u6, u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_29])
      hn (by omega) (by omega) ((enum_getMem_of_mem_eq huCR_mem _).trans ((hfp_to3.1 2 (by simp)).trans hsl2C))
      (realizes_of_memory hu3_real huCR_mem) hps hls
  let measured := CellLovasz64.state (CellReductionRow64.phase vals2 n (pos + m)) (pos + m)
  have hu7_sp : u7.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp := by
    rw [w6CtrlAddr_eq]; exact (hu7_ext (CTRL_SP * 8) (by decide) (by decide) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl|rfl <;> decide)).trans ((enum_getMem_of_mem_eq huCR_mem _).trans hu3_sp)
  have hu7_fr : ∀ f < 16, f ≠ 7 → u7.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f) := fun f hf h7 => by
    have hok := hfr_ok f hf; unfold w6StackAddr
    exact (hu7_ext _ hok.1 hok.2 (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; have : W6_STACK_OFF = 512 := rfl; rcases hx with rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES]; omega))).trans ((enum_getMem_of_mem_eq huCR_mem _).trans (hu3_frS f hf h7))
  have hfp_u7 : W6FramePreserved heap (sp - 1) sC u7 :=
    hfp_to3.trans ⟨fun sl hsl => (hu7_slots sl hsl).trans (enum_getMem_of_mem_eq huCR_mem _),
      fun off h1 h2 h3 => (hu7_ext off h1 h2 (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
        rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl|rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl|rfl <;> decide
        · rcases hx with rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES]; omega)
        · rcases hx with rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES]; omega))).trans (enum_getMem_of_mem_eq huCR_mem _)⟩
  have hu7_30s : u7.getReg .x30 = sC.getReg .x30 := hu7_30.trans (by simp only [uCallR, u6, u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_30s])
  have cLRes := w6_step_ld (regions := regs) (by decide) .x2 .x28 _ (w6_code_solveBlock_p4_at cfg 6402 112 rfl (by decide) _ rfl) u7 hu7_pc
    (addr := w6CtrlAddr heap CTRL_LOVASZ_RES) (val := if CellOuter64.negative measured then 1#64 else 0#64)
    (by rw [hu7_28]; exact w6_ctrl_addr_eq heap CTRL_LOVASZ_RES (by decide))
    (hs.w6_rw hkp hp (off := CTRL_LOVASZ_RES * 8) (by decide) (by decide)) hu7_lov
  let u8 := (u7.setReg .x2 (if CellOuter64.negative measured then 1#64 else 0#64)).setPC (pcAt 6403)
  have cToU8 := (((((cFr0.trans cSd0).trans cH1).trans cSdm).trans cH2).trans ((((c5.trans c9).trans c10).trans cJalR).trans cRd)).trans cLRes
  exact ⟨u7, u8, _, _, vals2, stH2, cToU8, rfl, hu7_28, hu7_29, hu7_30s, hu7_real, hpv, hpc3, hu3_bdry, hu3_red,
    hsvp1_H2, hu3_svp2, hspan_H2, hu3_det.trans hu2_det, fun v => (hu3_lat v).trans (hu2_lat v), hD_H2_out, hD_H2_m,
    hu7_sp, hu7_fr, hfp_u7,
    by rw [hhkz1_sum] at hst1; rw [hhkz2_sum] at hst2; omega,
    by rw [hhkz1_sum] at hcy1; rw [hhkz2_sum] at hcy2; omega⟩

/-- Standalone log/potential postcondition abbreviation for `w6_sb_dm2_loop_at` (definitionally identical). -/
private def W6Dm2LogPost (isTop : Bool) {n : Nat} (stOut : Core.State n n) (pos s_len b_prev m : Nat) : Prop :=
  let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
  ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
    ((s_len : Int) * ((gsIterUQ24 s_len b_prev 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) ∧
  (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
  (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
  (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
    ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
      ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) ∧
  (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
    ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
      ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) ∧
  (isTop = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) ∧
  (isTop = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ))

/-- Standalone helper: produce `W6Dm2LogPost` from `hsvp1`, `hsvp2`, `hDm_le`, and the boundary check. -/
private theorem w6_sb_dm2_mk_post {n pos s_len b_prev m : Nat} (isTop : Bool)
    (hs2 : 2 ≤ s_len) (hstop : pos + s_len ≤ n) (hb2 : 2 ≤ b_prev) (hm1 : 1 ≤ m) (hmb : m + b_prev = s_len)
    (hm_le_bp : m ≤ b_prev) (hbp126 : b_prev ≤ 132)
    {stPre st2 : Core.State n n} (hbdry : TargetBounds.Boundary stPre)
    (hpotPre : blockPot stPre pos s_len hstop m ≤ ((gsIterUQ24 s_len b_prev 25).getD m 0 : ℝ) / (D24 : ℝ))
    (hb2_st : TargetBounds.Boundary st2) (hred2 : PrefixSizeReduced st2.b (pos + s_len))
    (hD0 : D st2 ⟨pos, by omega⟩ = D stPre ⟨pos, by omega⟩)
    (hDs : D st2 ⟨pos + s_len, by omega⟩ = D stPre ⟨pos + s_len, by omega⟩)
    (hDm_le : D st2 ⟨pos + m, by omega⟩ ≤ D stPre ⟨pos + m, by omega⟩)
    (hsvp1 : ∀ j < m - 1, W6ApproxSVP st2 (pos + j) (m - j))
    (hsvp2 : ∀ j, m ≤ j → j < s_len - 1 → W6ApproxSVP st2 (pos + j) (s_len - j))
    (hbdry_in : isTop = false → LLLBounds.Lovasz st2 ⟨pos + m, by omega⟩ (by dsimp; omega))
    (hbdry_top : isTop = true → ¬ (4 * (D st2 ⟨pos + m + 1, by omega⟩ * D st2 ⟨pos + m - 1, by omega⟩ +
      Nu st2 ⟨pos + m, by omega⟩ ⟨pos + m - 1, by omega⟩ ^ 2) < 3 * (D st2 ⟨pos + m, by omega⟩) ^ 2)) :
    W6Dm2LogPost isTop st2 pos s_len b_prev m := by
  unfold W6Dm2LogPost
  intro Df
  have hD2_pos : ∀ q ≤ s_len, (0 : ℝ) < Df q := fun q hq => by
    dsimp only [Df]; rw [dite_eq_left (by omega)]; exact_mod_cast (hb2_st.determinant ⟨pos + q, by omega⟩).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpot2 : blockPot st2 pos s_len hstop m ≤ ((gsIterUQ24 s_len b_prev 25).getD m 0 : ℝ) / (D24 : ℝ) :=
      (blockPot_mono_D hbdry hb2_st hstop (by omega) hD0 hDs hDm_le).trans hpotPre
    unfold blockPot at hpot2; rw [dite_eq_left (by omega)] at hpot2
    have hs_pos : (0 : ℝ) < (s_len : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_left hpot2 hs_pos.le
    have hlog_sub : Real.log (Df s_len / Df m) = Real.log (Df s_len / Df 0) - Real.log (Df m / Df 0) := by
      rw [← Real.log_div (div_pos (hD2_pos s_len le_rfl) (hD2_pos 0 (Nat.zero_le _))).ne'
        (div_pos (hD2_pos m (by omega)) (hD2_pos 0 (Nat.zero_le _))).ne']
      congr 1; rw [div_div_div_cancel_right₀ (hD2_pos 0 (Nat.zero_le _)).ne']
    have hsm_cast : ((s_len - m : Nat) : ℝ) = (s_len : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
    have hDf0 : Df 0 = ((D st2 ⟨pos, by omega⟩ : Int) : ℝ) := by dsimp only [Df]; rw [dite_eq_left (by omega)]; simp
    have hDfm : Df m = ((D st2 ⟨pos + m, by omega⟩ : Int) : ℝ) := by dsimp only [Df]; rw [dite_eq_left (by omega)]
    have hDfs : Df s_len = ((D st2 ⟨pos + s_len, by omega⟩ : Int) : ℝ) := by dsimp only [Df]; rw [dite_eq_left hstop]
    rw [hlog_sub, hsm_cast, hDf0, hDfm, hDfs]
    have hL : (s_len : ℝ) * (Real.log (((D st2 ⟨pos + m, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos, by omega⟩ : Int) : ℝ)) -
        (m : ℝ) / (s_len : ℝ) * Real.log (((D st2 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos, by omega⟩ : Int) : ℝ))) =
        ((s_len : ℝ) - (m : ℝ)) * Real.log (((D st2 ⟨pos + m, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos, by omega⟩ : Int) : ℝ)) -
        (m : ℝ) * (Real.log (((D st2 ⟨pos + s_len, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos, by omega⟩ : Int) : ℝ)) -
          Real.log (((D st2 ⟨pos + m, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos, by omega⟩ : Int) : ℝ))) := by
      have hmd : (s_len : ℝ) * ((m : ℝ) / (s_len : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hs_pos.ne'
      rw [mul_sub, ← mul_assoc, hmd]; ring
    have hR : (s_len : ℝ) * (((gsIterUQ24 s_len b_prev 25).getD m 0 : ℝ) / (D24 : ℝ)) =
        ((s_len : Int) * ((gsIterUQ24 s_len b_prev 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) := by push_cast; ring
    rw [hL, hR] at hmul; exact hmul
  · intro i hi
    have h := approxSVP_to_hlovasz hb2_st (by omega) (by omega) (hred2.mono (by omega)) (hsvp1 i hi)
    dsimp only [Df]; rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    simpa only [show pos + (i + 1) = pos + i + 1 by omega, show pos + (i + 2) = pos + i + 2 by omega] using h
  · intro i hi1 hi2
    have h := approxSVP_to_hlovasz hb2_st (by omega) (by omega) (hred2.mono (by omega)) (hsvp2 i hi1 hi2)
    dsimp only [Df]; rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    simpa only [show pos + (i + 1) = pos + i + 1 by omega, show pos + (i + 2) = pos + i + 2 by omega] using h
  · intro i hi k' hk2 hkm
    have h := approxSVP_to_hce (pos := pos + i) (s := m - i) (k := k') hb2_st (by omega) hk2 (by omega) (by omega) (hsvp1 i hi)
    dsimp only at h; rw [dite_eq_left (by omega)] at h
    have hsum : ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) =
        ∑ u ∈ Finset.Ico 1 k', Real.log (if hj : pos + i + u + 1 ≤ n then
          ((D st2 ⟨pos + i + u + 1, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos + i + u, by omega⟩ : Int) : ℝ) else 1) := by
      refine Finset.sum_bij (fun j _ => j - i)
        (fun j hj => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun a ha b' hb' heq => by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb'; omega)
        (fun u hu => ⟨i + u, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hu; omega), by omega⟩)
        (fun j hj => by
          have hj' := Finset.mem_Ico.mp hj
          dsimp only [Df]; rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
          have hf1 : (⟨pos + (j + 1), by omega⟩ : Fin (n + 1)) = ⟨pos + i + (j - i) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hf2 : (⟨pos + j, by omega⟩ : Fin (n + 1)) = ⟨pos + i + (j - i), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hf1, hf2])
    rw [hsum]; dsimp only [Df]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    simpa only [show pos + (i + 1) = pos + i + 0 + 1 by omega, show pos + i + 0 = pos + i by omega] using h
  · intro i hi1 hi2 k' hk2 hks
    have h := approxSVP_to_hce (pos := pos + i) (s := s_len - i) (k := k') hb2_st (by omega) hk2 (by omega) (by omega) (hsvp2 i hi1 hi2)
    dsimp only at h; rw [dite_eq_left (by omega)] at h
    have hsum : ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) =
        ∑ u ∈ Finset.Ico 1 k', Real.log (if hj : pos + i + u + 1 ≤ n then
          ((D st2 ⟨pos + i + u + 1, by omega⟩ : Int) : ℝ) / ((D st2 ⟨pos + i + u, by omega⟩ : Int) : ℝ) else 1) := by
      refine Finset.sum_bij (fun j _ => j - i)
        (fun j hj => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun a ha b' hb' heq => by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb'; omega)
        (fun u hu => ⟨i + u, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hu; omega), by omega⟩)
        (fun j hj => by
          have hj' := Finset.mem_Ico.mp hj
          dsimp only [Df]; rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
          have hf1 : (⟨pos + (j + 1), by omega⟩ : Fin (n + 1)) = ⟨pos + i + (j - i) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hf2 : (⟨pos + j, by omega⟩ : Fin (n + 1)) = ⟨pos + i + (j - i), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hf1, hf2])
    rw [hsum]; dsimp only [Df]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    simpa only [show pos + (i + 1) = pos + i + 0 + 1 by omega, show pos + i + 0 = pos + i by omega] using h
  · intro htopF
    have h := (lovasz_to_50_37_and_log hb2_st (by omega : 1 ≤ pos + m) (by omega : pos + m < n) (hred2.mono (by omega)) (hbdry_in htopF)).2
    dsimp only [Df]; rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    unfold LN_LLL_Q24
    simpa only [show pos + (m - 1) = pos + m - 1 by omega, show pos + (m + 1) = pos + m + 1 by omega, Int.cast_natCast] using h
  · intro htopT
    have h := lovasz34_to_log hb2_st (by omega : 1 ≤ pos + m) (by omega : pos + m < n) (hred2.mono (by omega)) (hbdry_top htopT)
    dsimp only [Df]; rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    unfold LN_BDRY34_Q24
    simpa only [show pos + (m - 1) = pos + m - 1 by omega, show pos + (m + 1) = pos + m + 1 by omega, Int.cast_natCast] using h

/-- Standalone helper (`6404..6416`) for the `isTop = true` boundary `δ = 3/4` test. -/
private theorem w6_sb_dm2_lovasz34_at {maxDim S a b p k n pos s_len b_prev m sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hstop : pos + s_len ≤ n) (hb2 : 2 ≤ b_prev) (hm1 : 1 ≤ m) (hmb : m + b_prev = s_len)
    (hpos_pm : 1 ≤ pos + m) (hinside_pm : pos + m < n)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (stH2 : Core.State n n) (measured : Heap) (sC u7 sStart : State)
    (hStart_pc : sStart.pc = pcAt 6404) (hStart_mem : sStart.mem = u7.mem)
    (hStart_28 : sStart.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hStart_29 : sStart.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hStart_30 : sStart.getReg .x30 = sC.getReg .x30)
    (hu7_real : Realizes u7 (w6Heap cfg p k a b) measured)
    (hmv : Controller64.NativeView (project measured) stH2)
    (hu3_bdry : TargetBounds.Boundary stH2)
    (hmc3 : CellLovasz64.Constants measured)
    (hu7_sp : u7.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hu7_fr : ∀ f < 16, f ≠ 7 → u7.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) f) = sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) f))
    (hfp_u7 : W6FramePreserved (w6Heap cfg p k a b) (sp - 1) sC u7)
    (hfrP : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfrT : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 2) = 1#64)
    (hfrM : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 4) = BitVec.ofNat 64 m) :
    let heap := w6Heap cfg p k a b
    let rFin : Fin n := ⟨pos + m, hinside_pm⟩
    let fails34 : Prop :=
      4 * (D stH2 rFin.succ * D stH2 (Hex.GramSchmidt.prevRow rFin hpos_pm).castSucc +
        Nu stH2 rFin (Hex.GramSchmidt.prevRow rFin hpos_pm) ^ 2) < 3 * (D stH2 rFin.castSucc) ^ 2
    ∃ v6 st34 cy34 vals34,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) sStart v6 st34 cy34 ∧
      v6.pc = pcAt 6416 ∧
      v6.getReg .x10 = (if fails34 then 1#64 else 0#64) ∧
      v6.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      v6.getReg .x29 = BitVec.ofNat 64 heap ∧
      v6.getReg .x30 = sC.getReg .x30 ∧
      Realizes v6 heap vals34 ∧
      Controller64.NativeView (project vals34) stH2 ∧
      CellLovasz64.Constants vals34 ∧
      v6.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → v6.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f)) ∧
      W6FramePreserved heap (sp - 1) sC v6 ∧
      st34 ≤ W6_C_LOV34 + 100 ∧ cy34 ≤ W6_C_LOV34 + 100 := by
  intro heap rFin fails34
  let regs := some (w6ExtRegs cfg p k S a b)
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    ca_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hcap_lov34 : 60000000000 ≤ W6_C_LOV34 := Nat.le_of_ble_eq_true (by decide)
  obtain ⟨v1, cFrT, hv1_pc, hv1_mem, hv1_4, hv1_keep⟩ :=
    w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6404) (by rw [w6Image_code_length]; omega)
      (w6_code_solveBlock_p4_at cfg 6404 114 rfl (by decide) _ rfl)
      (w6_frame_x4_slice_p4 cfg 115 (by decide) rfl) sStart hStart_pc hStart_28
      ((enum_getMem_of_mem_eq hStart_mem _).trans hu7_sp)
  have hv1_u7 : v1.mem = u7.mem := hv1_mem.trans hStart_mem
  have cL7 := w6_step_ld (regions := regs) (by decide) .x7 .x4 _ (w6_code_solveBlock_p4_at cfg 6410 120 rfl (by decide) _ rfl) v1 hv1_pc
    (addr := w6StackAddr heap (sp - 1) 2) (val := 1#64)
    (by rw [hv1_4]; exact ca_stack_field_eq heap (sp - 1) 2 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 2 (by decide)).1 (hfr_ok 2 (by decide)).2)
    ((enum_getMem_of_mem_eq hv1_u7 _).trans ((hu7_fr 2 (by decide) (by decide)).trans hfrT))
  let v2 := (v1.setReg .x7 1#64).setPC (pcAt 6411)
  have cBrT := w6_step_beq_ne (regions := regs) (by decide) .x7 .x0 _ (w6_code_solveBlock_p4_at cfg 6411 121 rfl (by decide) _ rfl) v2 rfl
    (by simp only [v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; decide)
  have cL5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6412 122 rfl (by decide) _ rfl) (v2.setPC (pcAt 6412)) rfl
    (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
    (by simp only [v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2)
    (by simp only [v2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hv1_u7 _).trans ((hu7_fr 0 (by decide) (by decide)).trans hfrP))
  let v3 := ((v2.setPC (pcAt 6412)).setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6413)
  have cL9 := w6_step_ld (regions := regs) (by decide) .x9 .x4 _ (w6_code_solveBlock_p4_at cfg 6413 123 rfl (by decide) _ rfl) v3 rfl
    (addr := w6StackAddr heap (sp - 1) 4) (val := BitVec.ofNat 64 m)
    (by simp only [v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hv1_4]; exact ca_stack_field_eq heap (sp - 1) 4 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2)
    (by simp only [v3, v2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hv1_u7 _).trans ((hu7_fr 4 (by decide) (by decide)).trans hfrM))
  let v4 := (v3.setReg .x9 (BitVec.ofNat 64 m)).setPC (pcAt 6414)
  have cAdd := w6_step_add (regions := regs) (by decide) .x10 .x5 .x9 (w6_code_solveBlock_p4_at cfg 6414 124 rfl (by decide) _ rfl) v4 rfl
    (val := BitVec.ofNat 64 (pos + m))
    (by simp only [v4, v3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
  let v5 := (v4.setReg .x10 (BitVec.ofNat 64 (pos + m))).setPC (pcAt 6415)
  have cJal34 := w6_step_jal_x1 (regions := regs) (target := LBL_fn_test_lovasz34) (by decide) (BitVec.ofNat 21 2086284)
    (w6_code_solveBlock_p4_at cfg 6415 125 rfl (by decide) _ rfl) v5 rfl (by decide)
  let vCall34 := (v5.setReg .x1 (pcAt 6416)).setPC (pcAt LBL_fn_test_lovasz34)
  have hvC34_mem : vCall34.mem = u7.mem := by simp only [vCall34, v5, v4, v3, v2, mem_setPC, mem_setReg_eq, hv1_u7]
  obtain ⟨v6, st34, cy34, vals34, c34, hv6_pc, hv6_10, hv6_28, hv6_29, hv6_30, hv6_real, hv6_view, hv6_const, hv6_slots, hv6_ext, hst34, hcy34⟩ :=
    w6_test_lovasz34_at hs hkp hp n (pos + m) measured stH2 vCall34 (pcAt 6416) rfl
      (by simp only [vCall34, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6416)
      (by simp only [vCall34, v5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [vCall34, v5, v4, v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hv1_keep .x28 (by decide) (by decide) (by decide)).trans hStart_28)
      (by simp only [vCall34, v5, v4, v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hv1_keep .x29 (by decide) (by decide) (by decide)).trans hStart_29)
      hn hpos_pm hinside_pm (realizes_of_memory hu7_real hvC34_mem) hmv hu3_bdry hmc3
  have hv6_sp : v6.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp := by
    rw [w6CtrlAddr_eq]; exact (hv6_ext (CTRL_SP * 8) (by decide) (by decide) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> decide)).trans ((enum_getMem_of_mem_eq hvC34_mem _).trans hu7_sp)
  have hv6_fr : ∀ f < 16, f ≠ 7 → v6.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f) := fun f hf h7 => by
    have hok := hfr_ok f hf; unfold w6StackAddr
    exact (hv6_ext _ hok.1 hok.2 (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; have : W6_STACK_OFF = 512 := rfl; rcases hx with rfl|rfl <;> (dsimp only [CTRL_TMP0, CTRL_RA_SAVE]; omega))).trans ((enum_getMem_of_mem_eq hvC34_mem _).trans (hu7_fr f hf h7))
  have hv6_fp : W6FramePreserved heap (sp - 1) sC v6 :=
    hfp_u7.trans ⟨fun sl hsl => (hv6_slots sl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; omega)).trans (enum_getMem_of_mem_eq hvC34_mem _),
      fun off h1 h2 h3 => (hv6_ext off h1 h2 (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
        rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with rfl|rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl <;> decide
        · rcases hx with rfl|rfl <;> (dsimp only [CTRL_TMP0, CTRL_RA_SAVE]; omega)
        · rcases hx with rfl|rfl <;> (dsimp only [CTRL_TMP0, CTRL_RA_SAVE]; omega))).trans (enum_getMem_of_mem_eq hvC34_mem _)⟩
  have hv6_30s : v6.getReg .x30 = sC.getReg .x30 := hv6_30.trans (by
    simp only [vCall34, v5, v4, v3, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    exact (hv1_keep .x30 (by decide) (by decide) (by decide)).trans hStart_30)
  exact ⟨v6, _, _, vals34, ((((((cFrT.trans cL7).trans cBrT).trans cL5).trans cL9).trans cAdd).trans (cJal34.trans c34)),
    hv6_pc, hv6_10, hv6_28, hv6_29, hv6_30s, hv6_real, hv6_view, hv6_const, hv6_sp, hv6_fr, hv6_fp,
    by omega, by omega⟩

/-- Standalone helper (`6417..6437 → 6336`): executes `sb_bdry_swap` + `fn_call_reduce_test(pos + m)` + jump to `6336`. -/
private theorem w6_sb_dm2_bdry_swap_at {maxDim S a b p k n pos s_len b_prev m sp : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hstop : pos + s_len ≤ n) (hb2 : 2 ≤ b_prev) (hm1 : 1 ≤ m) (hmb : m + b_prev = s_len)
    (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (stH2 : Core.State n n) (valsSw : Heap) (sC sSw : State)
    (hsSw_pc : sSw.pc = pcAt 6417)
    (hsSw_28 : sSw.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hsSw_29 : sSw.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hsSw_30 : sSw.getReg .x30 = sC.getReg .x30)
    (hsl2C : sC.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hfrP : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfrM : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 4) = BitVec.ofNat 64 m)
    (hsSw_real : Realizes sSw (w6Heap cfg p k a b) valsSw)
    (hsSw_view : Controller64.NativeView (project valsSw) stH2)
    (hu3_bdry : TargetBounds.Boundary stH2)
    (hsSw_const : CellLovasz64.Constants valsSw)
    (hu3_red : PrefixSizeReduced stH2.b (pos + s_len))
    (hsSw_sp : sSw.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hsSw_fr : ∀ f < 16, f ≠ 7 → sSw.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) f) = sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) f))
    (hsSw_fp : W6FramePreserved (w6Heap cfg p k a b) (sp - 1) sC sSw)
    (hst99 : let rFin : Fin n := ⟨pos + m, by omega⟩
      100 * (D stH2 rFin.succ * D stH2 (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)).castSucc +
        Nu stH2 rFin (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)) ^ 2) < 99 * (D stH2 rFin.castSucc) ^ 2) :
    let heap := w6Heap cfg p k a b
    let valsSw' := CellSwap64.state valsSw n (pos + m)
    let stSw' := stH2.swapStep (pos + m)
    let valsNext := CellLovasz64.state (CellReductionRow64.phase valsSw' n (pos + m)) (pos + m)
    let stNext := stSw'.sizeReduce (pos + m)
    ∃ sNext stTail cyTail,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) sSw sNext stTail cyTail ∧
      sNext.pc = pcAt 6336 ∧
      sNext.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      sNext.getReg .x29 = BitVec.ofNat 64 heap ∧
      sNext.getReg .x30 = sC.getReg .x30 ∧
      Realizes sNext heap valsNext ∧
      Controller64.NativeView (project valsNext) stNext ∧
      TargetBounds.Boundary stNext ∧
      CellLovasz64.Constants valsNext ∧
      PrefixSizeReduced stNext.b (pos + m) ∧
      sNext.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → sNext.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f)) ∧
      W6FramePreserved heap (sp - 1) sC sNext ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stH2.b stNext.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stNext.b n le_rfl = Hex.GramSchmidt.Int.gramDet stH2.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stNext.b v ↔ Hex.Matrix.memLattice stH2.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stNext j = D stH2 j) ∧
      D stNext ⟨pos + m, by omega⟩ = D stSw' ⟨pos + m, by omega⟩ ∧
      stTail ≤ W6_C_SWAP + W6_C_RED_TEST + 100 ∧ cyTail ≤ W6_C_SWAP + W6_C_RED_TEST + 100 := by
  intro heap valsSw' stSw' valsNext stNext
  let regs := some (w6ExtRegs cfg p k S a b)
  let rFin : Fin n := ⟨pos + m, by omega⟩
  have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
      (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
    ca_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
  have hcap_red : CapacityBudget.phaseCap + 50 ≤ W6_C_RED_TEST := Nat.le_of_ble_eq_true (by decide)
  have hcap_sw : CapacityBudget.swapCap + 36 ≤ W6_C_SWAP := Nat.le_of_ble_eq_true (by decide)
  obtain ⟨q1, cFrS1, hq1_pc, hq1_mem, hq1_4, hq1_keep⟩ :=
    w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6417) (by rw [w6Image_code_length]; omega)
      (w6_code_solveBlock_p4_at cfg 6417 127 rfl (by decide) _ rfl)
      (w6_frame_x4_slice_p4 cfg 128 (by decide) rfl) sSw hsSw_pc hsSw_28 hsSw_sp
  have cS5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6423 133 rfl (by decide) _ rfl) q1 hq1_pc
    (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
    (by rw [hq1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hq1_mem _).trans ((hsSw_fr 0 (by decide) (by decide)).trans hfrP))
  let q2 := (q1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6424)
  have cS9 := w6_step_ld (regions := regs) (by decide) .x9 .x4 _ (w6_code_solveBlock_p4_at cfg 6424 134 rfl (by decide) _ rfl) q2 rfl
    (addr := w6StackAddr heap (sp - 1) 4) (val := BitVec.ofNat 64 m)
    (by simp only [q2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hq1_4]; exact ca_stack_field_eq heap (sp - 1) 4 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2) (by simp only [q2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hq1_mem _).trans ((hsSw_fr 4 (by decide) (by decide)).trans hfrM))
  let q3 := (q2.setReg .x9 (BitVec.ofNat 64 m)).setPC (pcAt 6425)
  have cS10 := w6_step_add (regions := regs) (by decide) .x10 .x5 .x9 (w6_code_solveBlock_p4_at cfg 6425 135 rfl (by decide) _ rfl) q3 rfl
    (val := BitVec.ofNat 64 (pos + m)) (by simp only [q3, q2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
  let q4 := (q3.setReg .x10 (BitVec.ofNat 64 (pos + m))).setPC (pcAt 6426)
  have cJalS := w6_step_jal_x1 (regions := regs) (target := LBL_fn_call_swap) (by decide) (BitVec.ofNat 21 2086064)
    (w6_code_solveBlock_p4_at cfg 6426 136 rfl (by decide) _ rfl) q4 rfl (by decide)
  let qCallS := (q4.setReg .x1 (pcAt 6427)).setPC (pcAt LBL_fn_call_swap)
  have hqCS_mem : qCallS.mem = sSw.mem := by simp only [qCallS, q4, q3, q2, mem_setPC, mem_setReg_eq, hq1_mem]
  have hss := CellSwapSafety64.swap_safe valsSw stH2 rFin (by dsimp [rFin]; omega) hn hsSw_view hu3_bdry hst99
  obtain ⟨q5, stSw, cySw, cSw, hq5_pc, hq5_28, hq5_29, hq5_30, hq5_real, hq5_slots, hq5_ext, hstSw, hcySw⟩ :=
    w6_call_swap_at hs hkp hp n (pos + m) valsSw qCallS (pcAt 6427) rfl
      (by simp only [qCallS, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6427)
      (by simp only [qCallS, q4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [qCallS, q4, q3, q2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hq1_keep .x28 (by decide) (by decide) (by decide)).trans hsSw_28)
      (by simp only [qCallS, q4, q3, q2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hq1_keep .x29 (by decide) (by decide) (by decide)).trans hsSw_29)
      hn (by omega) (by omega) ((enum_getMem_of_mem_eq hqCS_mem _).trans ((hsSw_fp.1 2 (by simp)).trans hsl2C))
      (realizes_of_memory hsSw_real hqCS_mem) hss
  have hsw_view : Controller64.NativeView (project valsSw') stSw' := CellSwap64.native valsSw stH2 rFin (by dsimp [rFin]; omega) hn hsSw_view
  have hsw_bdry : TargetBounds.Boundary stSw' := hu3_bdry.swap rFin (by dsimp [rFin]; omega) hst99
  have hsw_const : CellLovasz64.Constants valsSw' := CellPersistent64.swap_constants valsSw n (pos + m) hsSw_const
  have hsw_red : PrefixSizeReduced stSw'.b (pos + m) :=
    swapStep_prefixSizeReduced_cb valsSw stH2 hu3_bdry hn rFin (by dsimp [rFin]; omega) hsSw_view (hu3_red.mono (by dsimp [rFin]; omega))
  have hq5_sp : q5.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp := by
    rw [w6CtrlAddr_eq]; exact (hq5_ext (CTRL_SP * 8) (by decide) (by decide) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> decide)).trans ((enum_getMem_of_mem_eq hqCS_mem _).trans hsSw_sp)
  have hq5_fr : ∀ f < 16, f ≠ 7 → q5.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f) := fun f hf h7 => by
    have hok := hfr_ok f hf; unfold w6StackAddr
    exact (hq5_ext _ hok.1 hok.2 (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; have : W6_STACK_OFF = 512 := rfl; rcases hx with rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC]; omega))).trans ((enum_getMem_of_mem_eq hqCS_mem _).trans (hsSw_fr f hf h7))
  have hfp_q5 : W6FramePreserved heap (sp - 1) sC q5 :=
    hsSw_fp.trans ⟨fun sl hsl => (hq5_slots sl hsl).trans (enum_getMem_of_mem_eq hqCS_mem _),
      fun off h1 h2 h3 => (hq5_ext off h1 h2 (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
        rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with rfl|rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl <;> decide
        · rcases hx with rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC]; omega)
        · rcases hx with rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC]; omega))).trans (enum_getMem_of_mem_eq hqCS_mem _)⟩
  have hq5_30s : q5.getReg .x30 = sC.getReg .x30 := hq5_30.trans (by
    simp only [qCallS, q4, q3, q2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    exact (hq1_keep .x30 (by decide) (by decide) (by decide)).trans hsSw_30)
  obtain ⟨r1, cFrS2, hr1_pc, hr1_mem, hr1_4, hr1_keep⟩ :=
    w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6427) (by rw [w6Image_code_length]; omega)
      (w6_code_solveBlock_p4_at cfg 6427 137 rfl (by decide) _ rfl)
      (w6_frame_x4_slice_p4 cfg 138 (by decide) rfl) q5 hq5_pc hq5_28 hq5_sp
  have cR5 := w6_step_ld (regions := regs) (by decide) .x5 .x4 _ (w6_code_solveBlock_p4_at cfg 6433 143 rfl (by decide) _ rfl) r1 hr1_pc
    (addr := w6StackAddr heap (sp - 1) 0) (val := BitVec.ofNat 64 pos)
    (by rw [hr1_4]; exact ca_stack_field_eq heap (sp - 1) 0 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 0 (by decide)).1 (hfr_ok 0 (by decide)).2) ((enum_getMem_of_mem_eq hr1_mem _).trans ((hq5_fr 0 (by decide) (by decide)).trans hfrP))
  let r2 := (r1.setReg .x5 (BitVec.ofNat 64 pos)).setPC (pcAt 6434)
  have cR9 := w6_step_ld (regions := regs) (by decide) .x9 .x4 _ (w6_code_solveBlock_p4_at cfg 6434 144 rfl (by decide) _ rfl) r2 rfl
    (addr := w6StackAddr heap (sp - 1) 4) (val := BitVec.ofNat 64 m)
    (by simp only [r2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hr1_4]; exact ca_stack_field_eq heap (sp - 1) 4 (by decide))
    (hs.w6_rw hkp hp (hfr_ok 4 (by decide)).1 (hfr_ok 4 (by decide)).2) (by simp only [r2, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hr1_mem _).trans ((hq5_fr 4 (by decide) (by decide)).trans hfrM))
  let r3 := (r2.setReg .x9 (BitVec.ofNat 64 m)).setPC (pcAt 6435)
  have cR10 := w6_step_add (regions := regs) (by decide) .x10 .x5 .x9 (w6_code_solveBlock_p4_at cfg 6435 145 rfl (by decide) _ rfl) r3 rfl
    (val := BitVec.ofNat 64 (pos + m)) (by simp only [r3, r2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, ← BitVec.ofNat_add])
  let r4 := (r3.setReg .x10 (BitVec.ofNat 64 (pos + m))).setPC (pcAt 6436)
  have cJalR2 := w6_step_jal_x1 (regions := regs) (target := LBL_fn_call_reduce_test) (by decide) (BitVec.ofNat 21 2085988)
    (w6_code_solveBlock_p4_at cfg 6436 146 rfl (by decide) _ rfl) r4 rfl (by decide)
  let rCallR2 := (r4.setReg .x1 (pcAt 6437)).setPC (pcAt LBL_fn_call_reduce_test)
  have hrCR2_mem : rCallR2.mem = q5.mem := by simp only [rCallR2, r4, r3, r2, mem_setPC, mem_setReg_eq, hr1_mem]
  have hps2 := w6_phase_safe_realized valsSw' stSw' rFin hn hsw_view hsw_bdry hsw_red q5 heap hq5_real
  have hpv2 := CellReductionRow64.phase_native valsSw' stSw' rFin hn hsw_view
  have hpb2 := hsw_bdry.phase hn rFin
  have hpc3_2 := CellPersistent64.phase_constants valsSw' n (pos + m) hsw_const
  have hct2 : CellSafety64.Digits (CellReductionRow64.phase valsSw' n (pos + m) CellLovasz64.constantThree) 1 := by
    rw [hpc3_2.1]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
  have hcf2 : CellSafety64.Digits (CellReductionRow64.phase valsSw' n (pos + m) CellLovasz64.constantFifty) 1 := by
    rw [hpc3_2.2]; norm_num [CellSafety64.Digits, TargetOperandBounds.Fits]
  have hls2 := CellLovaszSafety64.native_safe (CellReductionRow64.phase valsSw' n (pos + m)) (stSw'.sizeReduce (pos + m))
    rFin (by dsimp [rFin]; omega) hn hpv2 hpb2 hct2 hcf2
  obtain ⟨r5, stR2, cyR2, cR2, hr5_pc, hr5_28, hr5_29, hr5_30, hr5_real, _, hr5_slots, hr5_ext, hstR2, hcyR2⟩ :=
    w6_call_reduce_test_at hs hkp hp n (pos + m) valsSw' rCallR2 (pcAt 6437) rfl
      (by simp only [rCallR2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6437)
      (by simp only [rCallR2, r4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [rCallR2, r4, r3, r2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hr1_keep .x28 (by decide) (by decide) (by decide)).trans hq5_28)
      (by simp only [rCallR2, r4, r3, r2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hr1_keep .x29 (by decide) (by decide) (by decide)).trans hq5_29)
      hn (by omega) (by omega) ((enum_getMem_of_mem_eq hrCR2_mem _).trans ((hfp_q5.1 2 (by simp)).trans hsl2C))
      (realizes_of_memory hq5_real hrCR2_mem) hps2 hls2
  have cJmp := w6_step_jal_x0 (regions := regs) (target := 6336) (by decide) (BitVec.ofNat 21 2096748)
    (w6_code_solveBlock_p4_at cfg 6437 147 rfl (by decide) _ rfl) r5 hr5_pc (by decide)
  let sNext := r5.setPC (pcAt 6336)
  have hfp_next : W6FramePreserved heap (sp - 1) sC sNext :=
    hfp_q5.trans ⟨fun sl hsl => by rw [getMem_setPC]; exact (hr5_slots sl hsl).trans (enum_getMem_of_mem_eq hrCR2_mem _),
      fun off h1 h2 h3 => by
        rw [getMem_setPC]
        exact (hr5_ext off h1 h2 (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          have : W6_STACK_OFF = 512 := rfl; have : W6_CE_OFF = 9480 := rfl
          rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with rfl|rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl|rfl <;> decide
          · rcases hx with rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES]; omega)
          · rcases hx with rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES]; omega))).trans (enum_getMem_of_mem_eq hrCR2_mem _)⟩
  have hsN_fr : ∀ f < 16, f ≠ 7 → sNext.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f) := fun f hf h7 => by
    have hok := hfr_ok f hf; rw [getMem_setPC]; unfold w6StackAddr
    exact (hr5_ext _ hok.1 hok.2 (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; have : W6_STACK_OFF = 512 := rfl; rcases hx with rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES]; omega))).trans ((enum_getMem_of_mem_eq hrCR2_mem _).trans (hq5_fr f hf h7))
  have hsN_sp : sNext.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp := by
    rw [getMem_setPC, w6CtrlAddr_eq]
    exact (hr5_ext (CTRL_SP * 8) (by decide) (by decide) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl|rfl <;> decide)).trans ((enum_getMem_of_mem_eq hrCR2_mem _).trans hq5_sp)
  have hsN_30 : sNext.getReg .x30 = sC.getReg .x30 := by
    rw [getReg_setPC]
    exact hr5_30.trans (by
      simp only [rCallR2, r4, r3, r2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      exact (hr1_keep .x30 (by decide) (by decide) (by decide)).trans hq5_30s)
  have cTail := ((((((cFrS1.trans cS5).trans cS9).trans cS10).trans cJalS).trans cSw).trans
    ((((((cFrS2.trans cR5).trans cR9).trans cR10).trans cJalR2).trans cR2).trans cJmp))
  exact ⟨sNext, _, _, cTail, rfl, by rw [getReg_setPC, hr5_28], by rw [getReg_setPC, hr5_29], hsN_30,
    realizes_of_memory hr5_real (mem_setPC _ _), CellLovasz64.native_view _ (pos + m) _ hpv2, hpb2,
    CellPersistent64.lovasz_constants _ (pos + m) hpc3_2,
    (sizeReduce_prefixSizeReduced_cb stSw' hsw_bdry rFin hsw_red).mono (by dsimp [rFin]; omega),
    hsN_sp, hsN_fr, hfp_next,
    fun bound hb1 hb2' =>
      (swapStep_blockSubspaceSpan stH2 (pos := pos) (bound := bound) (k := pos + m) (by omega) (by omega) hb2').trans
        (sizeReduce_blockSubspaceSpan stSw' (pos := pos) (bound := bound) (k := pos + m) (by omega) (by omega) hb2'),
    (TargetHermite.phase_fullDet _ (pos + m) hsw_bdry.valid).trans (TargetHermite.swap_fullDet _ (pos + m)),
    fun v => (Hex.Internal.LLLState.sizeReduce_memLattice_iff _ (pos + m) v).trans (Hex.Internal.LLLState.swapStep_memLattice_iff _ (pos + m) v),
    fun j hj => by
      dsimp only [stNext]
      rw [sizeReduce_D_eq_cb, swapStep_D_eq_of_ne_cb stH2 rFin (by dsimp [rFin]; omega) j (by dsimp [rFin]; rcases hj with hj | hj <;> omega)],
    sizeReduce_D_eq_cb stSw' (pos + m) ⟨pos + m, by omega⟩,
    by omega, by omega⟩

/-- Standalone induction body for `w6_sb_dm2_loop_at` on remaining swaps `rem = K_max - swaps`. -/
private theorem w6_sb_dm2_loop_aux {maxDim S a b p k n pos s_len b_prev m sp : Nat} {cfg : W6Config}
    {cBound : Nat → Nat} (isTop : Bool)
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 175) (hstop : pos + s_len ≤ n)
    (hb2 : 2 ≤ b_prev) (hm1 : 1 ≤ m) (hmb : m + b_prev = s_len) (hm_le_bp : m ≤ b_prev)
    (hbp126 : b_prev ≤ 132) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hChild : W6ChildSpec cfg maxDim S a b p k n sp b_prev cBound)
    (stPre : Core.State n n) (hbdry : TargetBounds.Boundary stPre)
    (hlllPre : ∀ i (_hi : i < s_len - 1),
      ((Hex.GramSchmidt.Int.gramDet stPre.b (pos + i + 1) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet stPre.b (pos + i) (by omega) : ℝ)) ≤
      ((50 : ℝ) / 37) *
      ((Hex.GramSchmidt.Int.gramDet stPre.b (pos + i + 2) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet stPre.b (pos + i + 1) (by omega) : ℝ)))
    (hpotPre : blockPot stPre pos s_len hstop m ≤ ((gsIterUQ24 s_len b_prev 25).getD m 0 : ℝ) / (D24 : ℝ))
    (rem swaps : Nat) (hsum : swaps + rem = if isTop then (67 * (m * b_prev)) / 64 else 30 * (m * b_prev))
    (stC : Core.State n n) (valsC : Heap) (sC : State)
    (hpcC : sC.pc = pcAt 6336)
    (hx28C : sC.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29C : sC.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hsl2C : sC.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hN_C : sC.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hspC : sC.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfrP : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfrS : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfrT : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 2) = if isTop then 1#64 else 0#64)
    (hfrM : sC.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 4) = BitVec.ofNat 64 m)
    (hrealC : Realizes sC (w6Heap cfg p k a b) valsC)
    (hviewC : Controller64.NativeView (project valsC) stC)
    (hbdryC : TargetBounds.Boundary stC)
    (hconstC : CellLovasz64.Constants valsC)
    (hredC : PrefixSizeReduced stC.b (pos + m))
    (hceC : W6CEValid sC (w6Heap cfg p k a b) b_prev)
    (hspanC : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stC.b pos (bound - pos))
    (hdetC : Hex.GramSchmidt.Int.gramDet stC.b n le_rfl = Hex.GramSchmidt.Int.gramDet stPre.b n le_rfl)
    (hlatC : ∀ v, Hex.Matrix.memLattice stC.b v ↔ Hex.Matrix.memLattice stPre.b v)
    (hDoutC : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stC j = D stPre j)
    (hdropC : ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) ≤
      ((if isTop then (3 : ℝ) / 4 else (99 : ℝ) / 100) ^ swaps) * ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ)) :
    let heap := w6Heap cfg p k a b
    let hkz1Cy := ((List.range' 2 (m - 1)).map cBound).sum
    let hkz2Cy := ((List.range' 2 (b_prev - 1)).map cBound).sum
    let iterCy := hkz1Cy + hkz2Cy + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) sC t stp cy ∧
      t.pc = pcAt 6438 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = sC.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet stPre.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice stPre.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D stPre j) ∧
      W6Dm2LogPost isTop stOut pos s_len b_prev m ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → t.getMem (w6StackAddr heap (sp - 1) f) = sC.getMem (w6StackAddr heap (sp - 1) f)) ∧
      W6FramePreserved heap (sp - 1) sC t ∧
      stp ≤ (rem + 1) * iterCy ∧ cy ≤ (rem + 1) * iterCy := by
  induction rem generalizing swaps stC valsC sC with
  | zero =>
    intro heap hkz1Cy hkz2Cy iterCy
    let regs := some (w6ExtRegs cfg p k S a b)
    let rFin : Fin n := ⟨pos + m, by omega⟩
    have hsmeq : s_len - m = b_prev := by omega
    obtain ⟨u7, u8, stP, cyP, vals2, stH2, cToU8, hu8_eq, hu7_28, hu7_29, hu7_30s, hu7_real, hpv, hpc3, hu3_bdry, hu3_red,
      hsvp1_H2, hu3_svp2, hspan_step, hdet_step, hlat_step, hDout_step, hD_H2_m, hu7_sp, hu7_fr, hfp_u7, hstP, hcyP⟩ :=
      w6_sb_dm2_iter_prefix_at hs hkp hp hn hs2 hs155 hstop hb2 hm1 hmb hm_le_bp hbp126 hsp1 hsp5 hChild
        stC valsC sC hpcC hx28C hx29C hsl2C hN_C hspC hfrP hfrS hfrM hrealC hviewC hbdryC hconstC hredC hceC
    let measured := CellLovasz64.state (CellReductionRow64.phase vals2 n (pos + m)) (pos + m)
    have hmv : Controller64.NativeView (project measured) stH2 := CellLovasz64.native_view _ (pos + m) _ hpv
    have hmc3 : CellLovasz64.Constants measured := CellPersistent64.lovasz_constants _ (pos + m) hpc3
    have hspan_H2 : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stH2.b pos (bound - pos) :=
      fun bound hb1 hb2' => (hspanC bound hb1 hb2').trans (hspan_step bound hb1 hb2')
    have hD_H2_out : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stH2 j = D stPre j := fun j hj =>
      (hDout_step j hj).trans (hDoutC j hj)
    have hD_le_pre : D stH2 ⟨pos + m, by omega⟩ ≤ D stPre ⟨pos + m, by omega⟩ := by
      rw [hD_H2_m]
      have hpow1 : ((if isTop then (3 : ℝ) / 4 else (99 : ℝ) / 100) ^ swaps) ≤ 1 := by
        split_ifs <;> exact pow_le_one₀ (by norm_num) (by norm_num)
      have hDpre_pos : (0 : ℝ) < ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨pos + m, by omega⟩).1
      have hR : ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) :=
        hdropC.trans (by nlinarith only [hpow1, hDpre_pos])
      exact_mod_cast hR
    by_cases hneg : CellOuter64.negative measured
    · have hgd := (CellLovasz64.negative_iff_swap (CellReductionRow64.phase vals2 n (pos + m)) (pos + m) hpc3).mp hneg
      rw [hpv.lovasz_classical _ _ rFin (by dsimp [rFin]; omega)] at hgd
      have hst99 : 100 * (D stH2 rFin.succ * D stH2 (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)).castSucc +
          Nu stH2 rFin (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)) ^ 2) < 99 * (D stH2 rFin.castSucc) ^ 2 :=
        lt_of_not_ge (decide_eq_false_iff_not.mp hgd)
      have cBr0 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _ (w6_code_solveBlock_p4_at cfg 6403 113 rfl (by decide) _ rfl) u8
        (by rw [hu8_eq]; rfl)
        (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; change (if CellOuter64.negative measured then 1#64 else 0#64) ≠ 0#64; rw [ite_eq_left hneg]; decide)
      cases isTop with
      | false =>
        exfalso
        have hsw_lt := swapStep_D_lt_of_fail99 stH2 hu3_bdry rFin (by dsimp [rFin]; omega) hst99
        have hsw_bdry := hu3_bdry.swap rFin (by dsimp [rFin]; omega) hst99
        have hsw_span : BlockSubspaceSpan stPre.b (stH2.swapStep (pos + m)).b pos s_len := by
          have h1 := hspan_H2 (pos + s_len) le_rfl hstop
          have h2 := swapStep_blockSubspaceSpan stH2 (pos := pos) (bound := pos + s_len) (k := pos + m) (by omega) (by omega) hstop
          simpa only [Nat.add_sub_cancel_left] using h1.trans h2
        have hdrop_next : (Hex.GramSchmidt.Int.gramDet (stH2.swapStep (pos + m)).b (pos + m) (by omega) : ℝ) ≤
            ((99 : ℝ) / 100) ^ (swaps + 1) * (Hex.GramSchmidt.Int.gramDet stPre.b (pos + m) (by omega) : ℝ) := by
          have hd_sw : (Hex.GramSchmidt.Int.gramDet (stH2.swapStep (pos + m)).b (pos + m) (by omega) : ℝ) = ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) := by
            have h := hsw_bdry.valid.d_eq (pos + m) (by omega); unfold D; exact_mod_cast h.symm
          have hd_pre : (Hex.GramSchmidt.Int.gramDet stPre.b (pos + m) (by omega) : ℝ) = ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := by
            have h := hbdry.valid.d_eq (pos + m) (by omega); unfold D; exact_mod_cast h.symm
          rw [hd_sw, hd_pre, pow_succ]
          have h1 : ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((99 : ℝ) / 100) * ((D stH2 ⟨pos + m, by omega⟩ : Int) : ℝ) := by
            have hR : (100 : ℝ) * ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) < 99 * ((D stH2 ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast hsw_lt
            linarith only [hR]
          rw [hD_H2_m] at h1
          have hdropC' : ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((99 : ℝ) / 100) ^ swaps * ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := hdropC
          nlinarith only [h1, hdropC']
        have hcap := dm2hkz_inner_swaps_le hbdry.independent hsw_bdry.independent hstop hm1 (by omega) hsw_span hlllPre hdrop_next
        rw [hsmeq] at hcap; simp only [Bool.false_eq_true, ↓reduceIte] at hsum; omega
      | true =>
        obtain ⟨v6, st34, cy34, vals34, c34, hv6_pc, hv6_10, hv6_28, hv6_29, hv6_30, hv6_real, hv6_view, hv6_const,
          hv6_sp, hv6_fr, hv6_fp, hst34, hcy34⟩ :=
          w6_sb_dm2_lovasz34_at hs hkp hp hn hstop hb2 hm1 hmb (by omega) (by omega) hsp1 hsp5 stH2 measured sC u7 (u8.setPC (pcAt 6404))
            rfl (by rw [hu8_eq]; simp only [mem_setPC, mem_setReg_eq])
            (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28])
            (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29])
            (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_30s])
            hu7_real hmv hu3_bdry hmc3 hu7_sp hu7_fr hfp_u7 hfrP hfrT hfrM
        by_cases hfail34 : 4 * (D stH2 rFin.succ * D stH2 (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)).castSucc +
            Nu stH2 rFin (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)) ^ 2) < 3 * (D stH2 rFin.castSucc) ^ 2
        · exfalso
          have hsw_lt := swapStep_D_lt_of_fail34 stH2 hu3_bdry rFin (by dsimp [rFin]; omega) hfail34
          have hsw_bdry := hu3_bdry.swap rFin (by dsimp [rFin]; omega) hst99
          have hsw_span : BlockSubspaceSpan stPre.b (stH2.swapStep (pos + m)).b pos s_len := by
            have h1 := hspan_H2 (pos + s_len) le_rfl hstop
            have h2 := swapStep_blockSubspaceSpan stH2 (pos := pos) (bound := pos + s_len) (k := pos + m) (by omega) (by omega) hstop
            simpa only [Nat.add_sub_cancel_left] using h1.trans h2
          have hdrop_next : (Hex.GramSchmidt.Int.gramDet (stH2.swapStep (pos + m)).b (pos + m) (by omega) : ℝ) ≤
              ((3 : ℝ) / 4) ^ (swaps + 1) * (Hex.GramSchmidt.Int.gramDet stPre.b (pos + m) (by omega) : ℝ) := by
            have hd_sw : (Hex.GramSchmidt.Int.gramDet (stH2.swapStep (pos + m)).b (pos + m) (by omega) : ℝ) = ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) := by
              have h := hsw_bdry.valid.d_eq (pos + m) (by omega); unfold D; exact_mod_cast h.symm
            have hd_pre : (Hex.GramSchmidt.Int.gramDet stPre.b (pos + m) (by omega) : ℝ) = ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := by
              have h := hbdry.valid.d_eq (pos + m) (by omega); unfold D; exact_mod_cast h.symm
            rw [hd_sw, hd_pre, pow_succ]
            have h1 : ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((3 : ℝ) / 4) * ((D stH2 ⟨pos + m, by omega⟩ : Int) : ℝ) := by
              have hR : (4 : ℝ) * ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) < 3 * ((D stH2 ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast hsw_lt
              linarith only [hR]
            rw [hD_H2_m] at h1
            have hdropC' : ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((3 : ℝ) / 4) ^ swaps * ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := hdropC
            nlinarith only [h1, hdropC']
          have hcap := dm2hkz_top34_swaps_le hbdry.independent hsw_bdry.independent hstop hm1 (by omega) hsw_span hlllPre hdrop_next
          rw [hsmeq] at hcap; simp only [↓reduceIte] at hsum; omega
        · have cEx34 := w6_step_beq_eq (regions := regs) (target := 6438) (by decide) .x10 .x0 _
            (w6_code_solveBlock_p4_at cfg 6416 126 rfl (by decide) _ rfl) v6 hv6_pc
            (by rw [hv6_10, ite_eq_right hfail34, getReg_x0]) (by decide)
          let t := v6.setPC (pcAt 6438)
          exact ⟨t, _, _, vals34, stH2, ((cToU8.trans cBr0).trans c34).trans cEx34, rfl,
            by rw [getReg_setPC, hv6_28], by rw [getReg_setPC, hv6_29], by rw [getReg_setPC, hv6_30],
            realizes_of_memory hv6_real (mem_setPC _ _), hv6_view, hu3_bdry, hv6_const, hu3_red,
            hspan_H2, hdet_step.trans hdetC, fun v => (hlat_step v).trans (hlatC v), hD_H2_out,
            w6_sb_dm2_mk_post true hs2 hstop hb2 hm1 hmb hm_le_bp hbp126 hbdry hpotPre hu3_bdry hu3_red
              (hD_H2_out ⟨pos, by omega⟩ (Or.inl le_rfl)) (hD_H2_out ⟨pos + s_len, by omega⟩ (Or.inr le_rfl))
              hD_le_pre hsvp1_H2 hu3_svp2 (fun h => by cases h) (fun _ => by simpa [rFin, Hex.GramSchmidt.prevRow] using hfail34),
            by rw [getMem_setPC, hv6_sp], fun f hf h7 => by rw [getMem_setPC]; exact hv6_fr f hf h7,
            hv6_fp.trans ⟨fun _ _ => getMem_setPC _ _ _, fun _ _ _ _ => getMem_setPC _ _ _⟩,
            by dsimp only [iterCy]; omega, by dsimp only [iterCy]; omega⟩
    · have hgd := mt (CellLovasz64.negative_iff_swap (CellReductionRow64.phase vals2 n (pos + m)) (pos + m) hpc3).mpr hneg
      rw [hpv.lovasz_classical _ _ rFin (by dsimp [rFin]; omega)] at hgd
      have hlov99 : LLLBounds.Lovasz stH2 rFin (by dsimp [rFin]; omega) := by
        by_contra hn99; exact hgd (decide_eq_false_iff_not.mpr hn99)
      have hnot34 : ¬ (4 * (D stH2 ⟨pos + m + 1, by omega⟩ * D stH2 ⟨pos + m - 1, by omega⟩ +
          Nu stH2 ⟨pos + m, by omega⟩ ⟨pos + m - 1, by omega⟩ ^ 2) < 3 * (D stH2 ⟨pos + m, by omega⟩) ^ 2) := by
        have h99 : 99 * (D stH2 ⟨pos + m, by omega⟩) ^ 2 ≤
            100 * (D stH2 ⟨pos + m + 1, by omega⟩ * D stH2 ⟨pos + m - 1, by omega⟩ +
              Nu stH2 ⟨pos + m, by omega⟩ ⟨pos + m - 1, by omega⟩ ^ 2) := hlov99
        have hsq_nn : 0 ≤ (D stH2 ⟨pos + m, by omega⟩) ^ 2 := sq_nonneg _
        omega
      have cEx := w6_step_beq_eq (regions := regs) (target := 6438) (by decide) .x2 .x0 _
        (w6_code_solveBlock_p4_at cfg 6403 113 rfl (by decide) _ rfl) u8 (by rw [hu8_eq]; rfl)
        (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; change (if CellOuter64.negative measured then 1#64 else 0#64) = 0#64; rw [ite_eq_right hneg]) (by decide)
      let t := u8.setPC (pcAt 6438)
      have ht_mem : t.mem = u7.mem := by simp only [t, hu8_eq, mem_setPC, mem_setReg_eq]
      exact ⟨t, _, _, measured, stH2, cToU8.trans cEx, rfl,
        by simp only [t, hu8_eq, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28]; rfl,
        by simp only [t, hu8_eq, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29]; rfl,
        by simp only [t, hu8_eq, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_30s],
        realizes_of_memory hu7_real ht_mem, hmv, hu3_bdry, hmc3, hu3_red,
        hspan_H2, hdet_step.trans hdetC, fun v => (hlat_step v).trans (hlatC v), hD_H2_out,
        w6_sb_dm2_mk_post isTop hs2 hstop hb2 hm1 hmb hm_le_bp hbp126 hbdry hpotPre hu3_bdry hu3_red
          (hD_H2_out ⟨pos, by omega⟩ (Or.inl le_rfl)) (hD_H2_out ⟨pos + s_len, by omega⟩ (Or.inr le_rfl))
          hD_le_pre hsvp1_H2 hu3_svp2 (fun _ => hlov99) (fun _ => hnot34),
        (enum_getMem_of_mem_eq ht_mem _).trans hu7_sp,
        fun f hf h7 => (enum_getMem_of_mem_eq ht_mem _).trans (hu7_fr f hf h7),
        hfp_u7.trans ⟨fun _ _ => enum_getMem_of_mem_eq ht_mem _, fun _ _ _ _ => enum_getMem_of_mem_eq ht_mem _⟩,
        by dsimp only [iterCy]; omega, by dsimp only [iterCy]; omega⟩
  | succ rem' ih =>
    intro heap hkz1Cy hkz2Cy iterCy
    let regs := some (w6ExtRegs cfg p k S a b)
    let rFin : Fin n := ⟨pos + m, by omega⟩
    have hfr_ok : ∀ f < 16, W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8 + 8 ≤ W6_EXTRA_BYTES ∧
        (W6_STACK_OFF + ((sp - 1) * W6_FRAME_WORDS + f) * 8) % 8 = 0 := fun f hf =>
      ca_stack_off_ok (sp1 := sp - 1) (field := f) (by omega) hf
    obtain ⟨u7, u8, stP, cyP, vals2, stH2, cToU8, hu8_eq, hu7_28, hu7_29, hu7_30s, hu7_real, hpv, hpc3, hu3_bdry, hu3_red,
      hsvp1_H2, hu3_svp2, hspan_step, hdet_step, hlat_step, hDout_step, hD_H2_m, hu7_sp, hu7_fr, hfp_u7, hstP, hcyP⟩ :=
      w6_sb_dm2_iter_prefix_at hs hkp hp hn hs2 hs155 hstop hb2 hm1 hmb hm_le_bp hbp126 hsp1 hsp5 hChild
        stC valsC sC hpcC hx28C hx29C hsl2C hN_C hspC hfrP hfrS hfrM hrealC hviewC hbdryC hconstC hredC hceC
    let measured := CellLovasz64.state (CellReductionRow64.phase vals2 n (pos + m)) (pos + m)
    have hmv : Controller64.NativeView (project measured) stH2 := CellLovasz64.native_view _ (pos + m) _ hpv
    have hmc3 : CellLovasz64.Constants measured := CellPersistent64.lovasz_constants _ (pos + m) hpc3
    have hspan_H2 : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stH2.b pos (bound - pos) :=
      fun bound hb1 hb2' => (hspanC bound hb1 hb2').trans (hspan_step bound hb1 hb2')
    have hD_H2_out : ∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stH2 j = D stPre j := fun j hj =>
      (hDout_step j hj).trans (hDoutC j hj)
    have hD_le_pre : D stH2 ⟨pos + m, by omega⟩ ≤ D stPre ⟨pos + m, by omega⟩ := by
      rw [hD_H2_m]
      have hpow1 : ((if isTop then (3 : ℝ) / 4 else (99 : ℝ) / 100) ^ swaps) ≤ 1 := by
        split_ifs <;> exact pow_le_one₀ (by norm_num) (by norm_num)
      have hDpre_pos : (0 : ℝ) < ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨pos + m, by omega⟩).1
      have hR : ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) :=
        hdropC.trans (by nlinarith only [hpow1, hDpre_pos])
      exact_mod_cast hR
    by_cases hneg : CellOuter64.negative measured
    · have hgd := (CellLovasz64.negative_iff_swap (CellReductionRow64.phase vals2 n (pos + m)) (pos + m) hpc3).mp hneg
      rw [hpv.lovasz_classical _ _ rFin (by dsimp [rFin]; omega)] at hgd
      have hst99 : 100 * (D stH2 rFin.succ * D stH2 (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)).castSucc +
          Nu stH2 rFin (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)) ^ 2) < 99 * (D stH2 rFin.castSucc) ^ 2 :=
        lt_of_not_ge (decide_eq_false_iff_not.mp hgd)
      have cBr0 := w6_step_beq_ne (regions := regs) (by decide) .x2 .x0 _ (w6_code_solveBlock_p4_at cfg 6403 113 rfl (by decide) _ rfl) u8
        (by rw [hu8_eq]; rfl)
        (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; change (if CellOuter64.negative measured then 1#64 else 0#64) ≠ 0#64; rw [ite_eq_left hneg]; decide)
      cases isTop with
      | false =>
        obtain ⟨v1, cFrT, hv1_pc, hv1_mem, hv1_4, hv1_keep⟩ :=
          w6_sb_load_frame_x4_at hs hkp hp hsp1 (by omega) (idx := 6404) (by rw [w6Image_code_length]; omega)
            (w6_code_solveBlock_p4_at cfg 6404 114 rfl (by decide) _ rfl)
            (w6_frame_x4_slice_p4 cfg 115 (by decide) rfl) (u8.setPC (pcAt 6404)) rfl
            (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28])
            (by rw [hu8_eq]; simp only [getMem_setPC, getMem_setReg]; exact hu7_sp)
        have cL7 := w6_step_ld (regions := regs) (by decide) .x7 .x4 _ (w6_code_solveBlock_p4_at cfg 6410 120 rfl (by decide) _ rfl) v1 hv1_pc
          (addr := w6StackAddr heap (sp - 1) 2) (val := 0#64)
          (by rw [hv1_4]; exact ca_stack_field_eq heap (sp - 1) 2 (by decide))
          (hs.w6_rw hkp hp (hfr_ok 2 (by decide)).1 (hfr_ok 2 (by decide)).2)
          ((enum_getMem_of_mem_eq hv1_mem _).trans (by rw [hu8_eq]; simp only [getMem_setPC, getMem_setReg]; exact (hu7_fr 2 (by decide) (by decide)).trans hfrT))
        let v2 := (v1.setReg .x7 0#64).setPC (pcAt 6411)
        have cBrT := w6_step_beq_eq (regions := regs) (target := 6417) (by decide) .x7 .x0 _
          (w6_code_solveBlock_p4_at cfg 6411 121 rfl (by decide) _ rfl) v2 rfl
          (by simp only [v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]) (by decide)
        let sSw := v2.setPC (pcAt 6417)
        have hsSw_mem : sSw.mem = u7.mem := by simp only [sSw, v2, mem_setPC, mem_setReg_eq, hv1_mem, hu8_eq]
        obtain ⟨sNext, stTail, cyTail, cTail, hsN_pc, hsN_28, hsN_29, hsN_30, hsN_real, hsN_view, hsN_bdry, hsN_const,
          hsN_red, hsN_sp, hsN_fr, hfp_next, hsN_span, hsN_det, hsN_lat, hsN_Dout, hsN_Dm, hstTail, hcyTail⟩ :=
          w6_sb_dm2_bdry_swap_at hs hkp hp hn hstop hb2 hm1 hmb hsp1 hsp5 stH2 measured sC sSw rfl
            (by simp only [sSw, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hv1_keep .x28 (by decide) (by decide) (by decide)).trans (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28]))
            (by simp only [sSw, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hv1_keep .x29 (by decide) (by decide) (by decide)).trans (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29]))
            (by simp only [sSw, v2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hv1_keep .x30 (by decide) (by decide) (by decide)).trans (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_30s]))
            hsl2C hfrP hfrM (realizes_of_memory hu7_real hsSw_mem) hmv hu3_bdry hmc3 hu3_red
            ((enum_getMem_of_mem_eq hsSw_mem _).trans hu7_sp)
            (fun f hf h7 => (enum_getMem_of_mem_eq hsSw_mem _).trans (hu7_fr f hf h7))
            (hfp_u7.trans ⟨fun _ _ => enum_getMem_of_mem_eq hsSw_mem _, fun _ _ _ _ => enum_getMem_of_mem_eq hsSw_mem _⟩)
            hst99
        have hdrop_next : ((D ((stH2.swapStep (pos + m)).sizeReduce (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) ≤
            (((99 : ℝ) / 100) ^ (swaps + 1)) * ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := by
          rw [hsN_Dm, pow_succ]
          have hsw_lt := swapStep_D_lt_of_fail99 stH2 hu3_bdry rFin (by dsimp [rFin]; omega) hst99
          have h1 : ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((99 : ℝ) / 100) * ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) := by
            have hR : (100 : ℝ) * ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) < 99 * ((D stH2 ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast hsw_lt
            rw [hD_H2_m] at hR; linarith only [hR]
          have hdropC' : ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((99 : ℝ) / 100) ^ swaps * ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := hdropC
          nlinarith only [h1, hdropC']
        obtain ⟨t, stRest, cyRest, valsOut, stOut, cRest, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
          ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_post, ht_sp, ht_fr, ht_fp, hstRest, hcyRest⟩ :=
          ih (swaps + 1) (by omega) _ _ sNext hsN_pc hsN_28 hsN_29
            ((hfp_next.1 2 (by simp)).trans hsl2C) ((hfp_next.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN_C)
            hsN_sp ((hsN_fr 0 (by decide) (by decide)).trans hfrP) ((hsN_fr 1 (by decide) (by decide)).trans hfrS)
            ((hsN_fr 2 (by decide) (by decide)).trans hfrT) ((hsN_fr 4 (by decide) (by decide)).trans hfrM)
            hsN_real hsN_view hsN_bdry hsN_const hsN_red (hfp_next.ceValid (by omega) hceC)
            (fun bound hb1 hb2' => (hspan_H2 bound hb1 hb2').trans (hsN_span bound hb1 hb2'))
            (hsN_det.trans (hdet_step.trans hdetC))
            (fun v => (hsN_lat v).trans ((hlat_step v).trans (hlatC v)))
            (fun j hj => (hsN_Dout j hj).trans (hD_H2_out j hj)) hdrop_next
        have h1st : stP + 1 + 6 + 1 + 1 + stTail ≤ iterCy := by dsimp only [iterCy]; omega
        have h1cy : cyP + 1 + 6 + 1 + 1 + cyTail ≤ iterCy := by dsimp only [iterCy]; omega
        exact ⟨t, _, _, valsOut, stOut, (((((cToU8.trans cBr0).trans cFrT).trans cL7).trans cBrT).trans cTail).trans cRest,
          ht_pc, ht_28, ht_29, ht_30.trans hsN_30, ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat,
          ht_Dout, ht_post, ht_sp, fun f hf h7 => (ht_fr f hf h7).trans (hsN_fr f hf h7), hfp_next.trans ht_fp,
          by rw [Nat.succ_mul, Nat.add_comm ((rem' + 1) * iterCy)]; exact Nat.add_le_add h1st hstRest,
          by rw [Nat.succ_mul, Nat.add_comm ((rem' + 1) * iterCy)]; exact Nat.add_le_add h1cy hcyRest⟩
      | true =>
        obtain ⟨v6, st34, cy34, vals34, c34, hv6_pc, hv6_10, hv6_28, hv6_29, hv6_30, hv6_real, hv6_view, hv6_const,
          hv6_sp, hv6_fr, hv6_fp, hst34, hcy34⟩ :=
          w6_sb_dm2_lovasz34_at hs hkp hp hn hstop hb2 hm1 hmb (by omega) (by omega) hsp1 hsp5 stH2 measured sC u7 (u8.setPC (pcAt 6404))
            rfl (by rw [hu8_eq]; simp only [mem_setPC, mem_setReg_eq])
            (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28])
            (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29])
            (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_30s])
            hu7_real hmv hu3_bdry hmc3 hu7_sp hu7_fr hfp_u7 hfrP hfrT hfrM
        have cToV6 := (cToU8.trans cBr0).trans c34
        by_cases hfail34 : 4 * (D stH2 rFin.succ * D stH2 (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)).castSucc +
            Nu stH2 rFin (Hex.GramSchmidt.prevRow rFin (by dsimp [rFin]; omega)) ^ 2) < 3 * (D stH2 rFin.castSucc) ^ 2
        · have cFall := w6_step_beq_ne (regions := regs) (by decide) .x10 .x0 _ (w6_code_solveBlock_p4_at cfg 6416 126 rfl (by decide) _ rfl) v6 hv6_pc
            (by rw [hv6_10, ite_eq_left hfail34, getReg_x0]; decide)
          obtain ⟨sNext, stTail, cyTail, cTail, hsN_pc, hsN_28, hsN_29, hsN_30, hsN_real, hsN_view, hsN_bdry, hsN_const,
            hsN_red, hsN_sp, hsN_fr, hfp_next, hsN_span, hsN_det, hsN_lat, hsN_Dout, hsN_Dm, hstTail, hcyTail⟩ :=
            w6_sb_dm2_bdry_swap_at hs hkp hp hn hstop hb2 hm1 hmb hsp1 hsp5 stH2 vals34 sC (v6.setPC (pcAt 6417)) rfl
              (by rw [getReg_setPC, hv6_28]) (by rw [getReg_setPC, hv6_29]) (by rw [getReg_setPC, hv6_30])
              hsl2C hfrP hfrM (realizes_of_memory hv6_real (mem_setPC _ _)) hv6_view hu3_bdry hv6_const hu3_red
              (by rw [getMem_setPC, hv6_sp]) (fun f hf h7 => by rw [getMem_setPC]; exact hv6_fr f hf h7)
              (hv6_fp.trans ⟨fun _ _ => getMem_setPC _ _ _, fun _ _ _ _ => getMem_setPC _ _ _⟩)
              hst99
          have hdrop_next : ((D ((stH2.swapStep (pos + m)).sizeReduce (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) ≤
              (((3 : ℝ) / 4) ^ (swaps + 1)) * ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := by
            rw [hsN_Dm, pow_succ]
            have hsw_lt := swapStep_D_lt_of_fail34 stH2 hu3_bdry rFin (by dsimp [rFin]; omega) hfail34
            have h1 : ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((3 : ℝ) / 4) * ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) := by
              have hR : (4 : ℝ) * ((D (stH2.swapStep (pos + m)) ⟨pos + m, by omega⟩ : Int) : ℝ) < 3 * ((D stH2 ⟨pos + m, by omega⟩ : Int) : ℝ) := by exact_mod_cast hsw_lt
              rw [hD_H2_m] at hR; linarith only [hR]
            have hdropC' : ((D stC ⟨pos + m, by omega⟩ : Int) : ℝ) ≤ ((3 : ℝ) / 4) ^ swaps * ((D stPre ⟨pos + m, by omega⟩ : Int) : ℝ) := hdropC
            nlinarith only [h1, hdropC']
          obtain ⟨t, stRest, cyRest, valsOut, stOut, cRest, ht_pc, ht_28, ht_29, ht_30, ht_real, ht_view, ht_bdry, ht_const,
            ht_red, ht_span, ht_det, ht_lat, ht_Dout, ht_post, ht_sp, ht_fr, ht_fp, hstRest, hcyRest⟩ :=
            ih (swaps + 1) (by omega) _ _ sNext hsN_pc hsN_28 hsN_29
              ((hfp_next.1 2 (by simp)).trans hsl2C) ((hfp_next.2 (CTRL_N * 8) (by decide) (by decide) (Or.inl (by simp))).trans hN_C)
              hsN_sp ((hsN_fr 0 (by decide) (by decide)).trans hfrP) ((hsN_fr 1 (by decide) (by decide)).trans hfrS)
              ((hsN_fr 2 (by decide) (by decide)).trans hfrT) ((hsN_fr 4 (by decide) (by decide)).trans hfrM)
              hsN_real hsN_view hsN_bdry hsN_const hsN_red (hfp_next.ceValid (by omega) hceC)
              (fun bound hb1 hb2' => (hspan_H2 bound hb1 hb2').trans (hsN_span bound hb1 hb2'))
              (hsN_det.trans (hdet_step.trans hdetC))
              (fun v => (hsN_lat v).trans ((hlat_step v).trans (hlatC v)))
              (fun j hj => (hsN_Dout j hj).trans (hD_H2_out j hj)) hdrop_next
          have h1st : stP + 1 + st34 + 1 + stTail ≤ iterCy := by dsimp only [iterCy]; omega
          have h1cy : cyP + 1 + cy34 + 1 + cyTail ≤ iterCy := by dsimp only [iterCy]; omega
          exact ⟨t, _, _, valsOut, stOut, ((cToV6.trans cFall).trans cTail).trans cRest,
            ht_pc, ht_28, ht_29, ht_30.trans hsN_30, ht_real, ht_view, ht_bdry, ht_const, ht_red, ht_span, ht_det, ht_lat,
            ht_Dout, ht_post, ht_sp, fun f hf h7 => (ht_fr f hf h7).trans (hsN_fr f hf h7), hfp_next.trans ht_fp,
            by rw [Nat.succ_mul, Nat.add_comm ((rem' + 1) * iterCy)]; exact Nat.add_le_add h1st hstRest,
          by rw [Nat.succ_mul, Nat.add_comm ((rem' + 1) * iterCy)]; exact Nat.add_le_add h1cy hcyRest⟩
        · have cEx34 := w6_step_beq_eq (regions := regs) (target := 6438) (by decide) .x10 .x0 _
            (w6_code_solveBlock_p4_at cfg 6416 126 rfl (by decide) _ rfl) v6 hv6_pc
            (by rw [hv6_10, ite_eq_right hfail34, getReg_x0]) (by decide)
          let t := v6.setPC (pcAt 6438)
          have h1st : stP + 1 + st34 + 1 ≤ iterCy := by dsimp only [iterCy]; omega
          have h1cy : cyP + 1 + cy34 + 1 ≤ iterCy := by dsimp only [iterCy]; omega
          exact ⟨t, _, _, vals34, stH2, cToV6.trans cEx34, rfl,
            by rw [getReg_setPC, hv6_28], by rw [getReg_setPC, hv6_29], by rw [getReg_setPC, hv6_30],
            realizes_of_memory hv6_real (mem_setPC _ _), hv6_view, hu3_bdry, hv6_const, hu3_red,
            hspan_H2, hdet_step.trans hdetC, fun v => (hlat_step v).trans (hlatC v), hD_H2_out,
            w6_sb_dm2_mk_post true hs2 hstop hb2 hm1 hmb hm_le_bp hbp126 hbdry hpotPre hu3_bdry hu3_red
              (hD_H2_out ⟨pos, by omega⟩ (Or.inl le_rfl)) (hD_H2_out ⟨pos + s_len, by omega⟩ (Or.inr le_rfl))
              hD_le_pre hsvp1_H2 hu3_svp2 (fun h => by cases h) (fun _ => by simpa [rFin, Hex.GramSchmidt.prevRow] using hfail34),
            by rw [getMem_setPC, hv6_sp], fun f hf h7 => by rw [getMem_setPC]; exact hv6_fr f hf h7,
            hv6_fp.trans ⟨fun _ _ => getMem_setPC _ _ _, fun _ _ _ _ => getMem_setPC _ _ _⟩,
            by rw [Nat.succ_mul]; exact Nat.le_add_left_of_le h1st,
            by rw [Nat.succ_mul]; exact Nat.le_add_left_of_le h1cy⟩
    · have hgd := mt (CellLovasz64.negative_iff_swap (CellReductionRow64.phase vals2 n (pos + m)) (pos + m) hpc3).mpr hneg
      rw [hpv.lovasz_classical _ _ rFin (by dsimp [rFin]; omega)] at hgd
      have hlov99 : LLLBounds.Lovasz stH2 rFin (by dsimp [rFin]; omega) := by
        by_contra hn99; exact hgd (decide_eq_false_iff_not.mpr hn99)
      have hnot34 : ¬ (4 * (D stH2 ⟨pos + m + 1, by omega⟩ * D stH2 ⟨pos + m - 1, by omega⟩ +
          Nu stH2 ⟨pos + m, by omega⟩ ⟨pos + m - 1, by omega⟩ ^ 2) < 3 * (D stH2 ⟨pos + m, by omega⟩) ^ 2) := by
        have h99 : 99 * (D stH2 ⟨pos + m, by omega⟩) ^ 2 ≤
            100 * (D stH2 ⟨pos + m + 1, by omega⟩ * D stH2 ⟨pos + m - 1, by omega⟩ +
              Nu stH2 ⟨pos + m, by omega⟩ ⟨pos + m - 1, by omega⟩ ^ 2) := hlov99
        have hsq_nn : 0 ≤ (D stH2 ⟨pos + m, by omega⟩) ^ 2 := sq_nonneg _
        omega
      have cEx := w6_step_beq_eq (regions := regs) (target := 6438) (by decide) .x2 .x0 _
        (w6_code_solveBlock_p4_at cfg 6403 113 rfl (by decide) _ rfl) u8 (by rw [hu8_eq]; rfl)
        (by rw [hu8_eq]; simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; change (if CellOuter64.negative measured then 1#64 else 0#64) = 0#64; rw [ite_eq_right hneg]) (by decide)
      let t := u8.setPC (pcAt 6438)
      have ht_mem : t.mem = u7.mem := by simp only [t, hu8_eq, mem_setPC, mem_setReg_eq]
      have h1st : stP + 1 ≤ iterCy := by dsimp only [iterCy]; omega
      have h1cy : cyP + 1 ≤ iterCy := by dsimp only [iterCy]; omega
      exact ⟨t, _, _, measured, stH2, cToU8.trans cEx, rfl,
        by simp only [t, hu8_eq, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28]; rfl,
        by simp only [t, hu8_eq, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29]; rfl,
        by simp only [t, hu8_eq, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_30s],
        realizes_of_memory hu7_real ht_mem, hmv, hu3_bdry, hmc3, hu3_red,
        hspan_H2, hdet_step.trans hdetC, fun v => (hlat_step v).trans (hlatC v), hD_H2_out,
        w6_sb_dm2_mk_post isTop hs2 hstop hb2 hm1 hmb hm_le_bp hbp126 hbdry hpotPre hu3_bdry hu3_red
          (hD_H2_out ⟨pos, by omega⟩ (Or.inl le_rfl)) (hD_H2_out ⟨pos + s_len, by omega⟩ (Or.inr le_rfl))
          hD_le_pre hsvp1_H2 hu3_svp2 (fun _ => hlov99) (fun _ => hnot34),
        (enum_getMem_of_mem_eq ht_mem _).trans hu7_sp,
        fun f hf h7 => (enum_getMem_of_mem_eq ht_mem _).trans (hu7_fr f hf h7),
        hfp_u7.trans ⟨fun _ _ => enum_getMem_of_mem_eq ht_mem _, fun _ _ _ _ => enum_getMem_of_mem_eq ht_mem _⟩,
        by rw [Nat.succ_mul]; exact Nat.le_add_left_of_le h1st,
        by rw [Nat.succ_mul]; exact Nat.le_add_left_of_le h1cy⟩

/-- Complete execution & termination proof of `sb_dm2_loop` (`6336..6437 → 6438`):
alternates `sb_hkz1` + `sb_hkz2` + boundary check (`δ = 99/100` for `isTop = false`, `δ = 3/4` for `isTop = true`)
+ `sb_bdry_swap` until the boundary Lovász check passes!
Terminates in at most `K_max = if isTop then (21 * (m * b_prev)) / 20 else 30 * (m * b_prev)` swaps via
`dm2hkz_inner_swaps_le` / `dm2hkz_top34_swaps_le`, outputting EVERY hypothesis required by
`inner_build_W6BlockHyp`, `top_build_W6Top34BlockHyp`, `drop_2p19_of_dm2`, and `w6_sb_enum_tail_at`! -/
theorem w6_sb_dm2_loop_at {maxDim S a b p k n pos s_len b_prev m sp : Nat} {cfg : W6Config}
    {cBound : Nat → Nat} (isTop : Bool)
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_len) (hs155 : s_len ≤ 175) (hstop : pos + s_len ≤ n)
    (hb2 : 2 ≤ b_prev) (hm1 : 1 ≤ m) (hmb : m + b_prev = s_len) (hm_le_bp : m ≤ b_prev)
    (hbp126 : b_prev ≤ 132) (hsp1 : 1 ≤ sp) (hsp5 : sp ≤ 5)
    (hChild : W6ChildSpec cfg maxDim S a b p k n sp b_prev cBound)
    (stPre : Core.State n n) (valsPre : Heap) (sPre : State)
    (hpc : sPre.pc = pcAt 6336)
    (hx28 : sPre.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : sPre.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hslot2 : sPre.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : sPre.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hsp_m : sPre.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hfr_pos : sPre.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 0) = BitVec.ofNat 64 pos)
    (hfr_s : sPre.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 1) = BitVec.ofNat 64 s_len)
    (hfr_top : sPre.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 2) = if isTop then 1#64 else 0#64)
    (hfr_m : sPre.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 4) = BitVec.ofNat 64 m)
    (hreal : Realizes sPre (w6Heap cfg p k a b) valsPre)
    (hview : Controller64.NativeView (project valsPre) stPre)
    (hbdry : TargetBounds.Boundary stPre)
    (hconst : CellLovasz64.Constants valsPre)
    (hredPre : PrefixSizeReduced stPre.b (pos + s_len))
    (hlovPre : ∀ r (hr1 : pos < r) (hr2 : r < pos + s_len) (hrn : r < n), LLLBounds.Lovasz stPre ⟨r, hrn⟩ (by dsimp; omega))
    (hpotPre : blockPot stPre pos s_len hstop m ≤ ((gsIterUQ24 s_len b_prev 25).getD m 0 : ℝ) / (D24 : ℝ))
    (hce : W6CEValid sPre (w6Heap cfg p k a b) b_prev) :
    let heap := w6Heap cfg p k a b
    let K_max := if isTop then (67 * (m * b_prev)) / 64 else 30 * (m * b_prev)
    let hkz1Cy := ((List.range' 2 (m - 1)).map cBound).sum
    let hkz2Cy := ((List.range' 2 (b_prev - 1)).map cBound).sum
    let iterCy := hkz1Cy + hkz2Cy + W6_C_RED_TEST + W6_C_LOV34 + W6_C_SWAP + W6_C_RED_TEST + 10000
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) sPre t stp cy ∧
      t.pc = pcAt 6438 ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = sPre.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2' : bound ≤ n), BlockSubspaceSpan stPre.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet stPre.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice stPre.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D stPre j) ∧
      (let Df (q : Nat) : ℝ := if hq : pos + q ≤ n then ((D stOut ⟨pos + q, by omega⟩ : Int) : ℝ) else 1
       ((s_len - m : Nat) : ℝ) * Real.log (Df m / Df 0) - (m : ℝ) * Real.log (Df s_len / Df m) ≤
         ((s_len : Int) * ((gsIterUQ24 s_len b_prev 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) ∧
       (∀ i < m - 1, Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
       (∀ i, m ≤ i → i < s_len - 1 → Real.log (Df (i + 1) / Df i) - Real.log (Df (i + 2) / Df (i + 1)) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) ∧
       (∀ i < m - 1, ∀ k', 2 ≤ k' → i + k' ≤ m →
         ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
           ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) ∧
       (∀ i, m ≤ i → i < s_len - 1 → ∀ k', 2 ≤ k' → i + k' ≤ s_len →
         ((k' - 1 : Nat) : ℝ) * Real.log (Df (i + 1) / Df i) - ∑ j ∈ Finset.Ico (i + 1) (i + k'), Real.log (Df (j + 1) / Df j) ≤
           ((k' : Int) * ((lnGbCENat160 k' : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) ∧
       (isTop = false → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)) ∧
       (isTop = true → Real.log (Df m / Df (m - 1)) - Real.log (Df (m + 1) / Df m) ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ))) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp ∧
      (∀ f < 16, f ≠ 7 → t.getMem (w6StackAddr heap (sp - 1) f) = sPre.getMem (w6StackAddr heap (sp - 1) f)) ∧
      W6FramePreserved heap (sp - 1) sPre t ∧
      stp ≤ (K_max + 1) * iterCy ∧ cy ≤ (K_max + 1) * iterCy := by
  intro heap K_max hkz1Cy hkz2Cy iterCy
  have hlllPre : ∀ i (_hi : i < s_len - 1),
      ((Hex.GramSchmidt.Int.gramDet stPre.b (pos + i + 1) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet stPre.b (pos + i) (by omega) : ℝ)) ≤
      ((50 : ℝ) / 37) *
      ((Hex.GramSchmidt.Int.gramDet stPre.b (pos + i + 2) (by omega) : ℝ) /
       (Hex.GramSchmidt.Int.gramDet stPre.b (pos + i + 1) (by omega) : ℝ)) := by
    intro i hi
    have h1 := (lovasz_to_50_37_and_log hbdry (by omega : 1 ≤ pos + i + 1) (by omega : pos + i + 1 < n)
      (hredPre.mono (by omega)) (hlovPre (pos + i + 1) (by omega) (by omega) (by omega))).1
    have hdeq : ∀ q (hq : q ≤ n), ((D stPre ⟨q, by omega⟩ : Int) : ℝ) = (Hex.GramSchmidt.Int.gramDet stPre.b q hq : ℝ) := fun q hq => by
      have h := hbdry.valid.d_eq q (by omega); unfold D; exact_mod_cast h
    have h1' : ((D stPre ⟨pos + i + 1, by omega⟩ : Int) : ℝ) / ((D stPre ⟨pos + i, by omega⟩ : Int) : ℝ) ≤
        ((50 : ℝ) / 37) * (((D stPre ⟨pos + i + 2, by omega⟩ : Int) : ℝ) / ((D stPre ⟨pos + i + 1, by omega⟩ : Int) : ℝ)) := by
      simpa only [show pos + i + 1 - 1 = pos + i by omega, show pos + i + 1 + 1 = pos + i + 2 by omega] using h1
    rw [← hdeq (pos + i + 1) (by omega), ← hdeq (pos + i) (by omega), ← hdeq (pos + i + 2) (by omega)]; exact h1'
  exact w6_sb_dm2_loop_aux isTop hs hkp hp hn hs2 hs155 hstop hb2 hm1 hmb hm_le_bp hbp126 hsp1 hsp5
    hChild stPre hbdry hlllPre hpotPre K_max 0 (Nat.zero_add _) stPre valsPre sPre
    hpc hx28 hx29 hslot2 hctrlN hsp_m hfr_pos hfr_s hfr_top hfr_m
    hreal hview hbdry hconst (hredPre.mono (by omega)) hce
    (fun bound hb1 hb2' => BlockSubspaceSpan.refl stPre.b pos (bound - pos) (by omega))
    rfl (fun _ => Iff.rfl) (fun _ _ => rfl) (by simp)

#print axioms w6_sb_dm2_loop_at

end HermiteSVP.W6.CoroutineB
