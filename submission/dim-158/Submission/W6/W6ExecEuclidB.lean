import Submission.W6.W6ExecEuclidB2

/-!
# Wave-6 Step-Reduced Euclid Insertion — Part B: `rrz_j_loop`, Commit Loops & `w6_reduce_row_with_z_at`
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecEuclid

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell HermiteSVP.W6.ExecLocal
open NormalizedQuotientSafety (ReadWrite)


/-- Pure-ALU slices for `rrz_cb_loop` and `rrz_cn_loop`. -/
private def rrz_cb_p0 : List Instr := [.LUI .x5 (BitVec.ofNat 20 34), .ADDI .x5 .x5 (BitVec.ofNat 12 1696), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17642), .ADDI .x6 .x6 (BitVec.ofNat 12 2048), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4]
private theorem rrz_cb_p0_eq : (blkEuclid128.drop 1341).take 8 = rrz_cb_p0 := rfl
private def rrz_cb_p1 : List Instr := [.SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168), .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672), .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4]
private theorem rrz_cb_p1_eq : (blkEuclid128.drop 1353).take 8 = rrz_cb_p1 := rfl
private def rrz_cn_p0 : List Instr := [.LUI .x5 (BitVec.ofNat 20 103), .ADDI .x5 .x5 (BitVec.ofNat 12 24), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17650), .ADDI .x6 .x6 (BitVec.ofNat 12 512), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4]
private theorem rrz_cn_p0_eq : (blkEuclid128.drop 1385).take 8 = rrz_cn_p0 := rfl
private def rrz_cn_p1 : List Instr := [.SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672), .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4]
private theorem rrz_cn_p1_eq : (blkEuclid128.drop 1397).take 9 = rrz_cn_p1 := rfl

/-! ## Section 5B.5: Backward Reduction Loop (`rrz_j_loop_at`, `5539..5978`) -/

private theorem rrz_j_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (n pos g_val cnt : Nat) (hn : n ≤ 1024) (hpos : pos < 1024) (hg_lt : g_val < 2 ^ 63) (hcnt : cnt ≤ 1024)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5539)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hPos : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hG : s.getMem (w6EuScrAddr (w6Heap p k a b) ES_GVAL) = BitVec.ofNat 64 g_val)
    (hJ : s.getMem (w6EuScrAddr (w6Heap p k a b) ES_J) = BitVec.ofInt 64 ((cnt : Int) - 1))
    (hSafe : RrzLoopSafe n pos g_val cnt vals (readEuZ128 s (w6Heap p k a b))) :
    let heap := w6Heap p k a b
    let res := rrzLoopState n pos g_val cnt (vals, readEuZ128 s heap)
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5978 ∧
      Realizes t heap vals' ∧
      RrzHeapEq vals' res.1 ∧
      ControlFrame s t heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ idx < 160, readEuZ128 t heap idx = res.2 idx) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES →
        off ≠ W6_EU_SCR + ES_J → off ≠ W6_EU_SCR + ES_K2 →
        (off < W6_EUCLID_OFF ∨ W6_EUCLID_OFF + 160 * 16 ≤ off) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 100000000000 * cnt + 5 ∧ cy ≤ 100000000000 * cnt + 5 := by
  intro heap res
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  induction cnt generalizing s vals with
  | zero =>
    have cJ := w6_eu_ld_es hs hkp hp 5539 ES_J .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5539 892 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5540 893 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5541 894 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5542 895 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofInt 64 (-1)) (by simpa using hJ)
    let u1 := (s.setReg .x2 (BitVec.ofInt 64 (-1))).setPC (pcAt 5543)
    have cBr := w6_step_blt_lt (regions := regs) (target := 5978) (by decide) .x2 .x0 _
      (w6_code_euclid128_at cfg 5543 896 rfl (by decide) _ rfl) u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; decide) (by decide)
    refine ⟨u1.setPC (pcAt 5978), 5, 5, vals, cJ.trans cBr, rfl,
      realizes_of_memory hreal (by simp only [u1, mem_setPC, mem_setReg_eq]),
      fun _ _ _ => rfl,
      fun slot _ => by simp only [u1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl|rfl|rfl <;> simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun idx _ => by unfold readEuZ128; simp only [u1, getMem_setPC, getMem_setReg, res, rrzLoopState]; rfl,
      fun off _ _ _ _ => by simp only [u1, getMem_setPC, getMem_setReg], by omega, by omega⟩
  | succ j ih =>
    have hj : j < 1024 := by omega
    have hJnat : s.getMem (w6EuScrAddr heap ES_J) = BitVec.ofNat 64 j := by
      rw [hJ, show ((j + 1 : Nat) : Int) - 1 = (j : Int) by omega, BitVec.ofInt_natCast]
    simp only [RrzLoopSafe] at hSafe
    obtain ⟨hDpos, hnu_bd, hD_bd, hq_bd, hnz_safe, hnext_safe⟩ := hSafe
    have cJ := w6_eu_ld_es hs hkp hp 5539 ES_J .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5539 892 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5540 893 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5541 894 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5542 895 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 j) hJnat
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 5543)
    have cBr := w6_step_blt_ge (regions := regs) (by decide) .x2 .x0 _
      (w6_code_euclid128_at cfg 5543 896 rfl (by decide) _ rfl) u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]
          rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, rrz_slt_small (by omega) (by decide)]; exact decide_eq_false (by omega))
    let u2 := u1.setPC (pcAt 5544)
    obtain ⟨uQ, stQ, cyQ, vQ, cQ, huQ_pc, huQ_real, hvQ_eq, hvQ_q, huQ_ctrl, huQ_28, huQ_29, huQ_30, huQ_nz, huQ_w6, hstQ, hcyQ⟩ :=
      rrz_quot_at hs hkp hp j hj u2 vals rfl
        (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
        (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap])
        (realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]))
        (by simp only [u2, u1, getMem_setPC, getMem_setReg]; exact hJnat) hDpos hnu_bd hD_bd hq_bd
    have huQ_w6s : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → uQ.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (huQ_w6 off hoff).trans (by simp only [u2, u1, getMem_setPC, getMem_setReg, heap])
    have huQ_30s : uQ.getReg .x30 = s.getReg .x30 := huQ_30.trans (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    -- Reach pcAt 5968 in both q = 0 and q ≠ 0 cases!
    set q := rrzQuot vals j
    let zNext : Nat → Int :=
      if q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j then Function.update (readEuZ128 s heap) (j - pos) (readEuZ128 s heap (j - pos) + (g_val : Int) * q)
      else readEuZ128 s heap
    have hBody : ∃ uB stB cyB vB,
        Cps (w6Image cfg) regs uQ uB stB cyB ∧ uB.pc = pcAt 5968 ∧
        Realizes uB heap vB ∧ RrzHeapEq vB (rrzStepHeap vals j n) ∧
        ControlFrame uQ uB heap ∧
        uB.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
        uB.getReg .x29 = BitVec.ofNat 64 heap ∧
        uB.getReg .x30 = s.getReg .x30 ∧
        (∀ idx < 160, readEuZ128 uB heap idx = zNext idx) ∧
        (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
          (off < W6_EUCLID_OFF ∨ W6_EUCLID_OFF + 160 * 16 ≤ off) →
          uB.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
        stB ≤ 39000000000 ∧ cyB ≤ 39000000000 := by
      by_cases hqz : q = 0
      · have hz_eq : zNext = readEuZ128 s heap := if_neg (by tauto)
        have hs_eq : rrzStepHeap vals j n = vals := by unfold rrzStepHeap; exact if_pos hqz
        refine ⟨uQ, 0, 0, vQ, fun fuel => by rw [Nat.zero_add, charge_zero], by rwa [if_pos hqz] at huQ_pc, huQ_real,
          by rw [hs_eq]; exact hvQ_eq, fun _ _ => rfl, huQ_28, huQ_29, huQ_30s,
          fun idx hidx => by
            rw [hz_eq]; unfold readEuZ128 w6EuZAddr
            rw [huQ_w6s _ (rrz_eu_z_ok hidx (by decide)).1, huQ_w6s _ (rrz_eu_z_ok hidx (by decide)).1],
          fun off hoff _ _ => huQ_w6s off hoff, by decide, by decide⟩
      · obtain ⟨hz_safe, hub_safe, hun_safe, hpiv_safe⟩ := hnz_safe hqz
        obtain ⟨hx7, hx3, hx5⟩ := huQ_nz hqz
        have huQ_z : ∀ idx < 160, readEuZ128 uQ heap idx = readEuZ128 s heap idx := fun idx hidx => by
          unfold readEuZ128 w6EuZAddr
          rw [huQ_w6s _ (rrz_eu_z_ok hidx (by decide)).1, huQ_w6s _ (rrz_eu_z_ok hidx (by decide)).1]
        obtain ⟨uZ, stZ, cyZ, cZ, huZ_pc, huZ_real, huZ_ctrl, huZ_reg, huZ_z, huZ_w6, hstZ, hcyZ⟩ :=
          rrz_z_upd_at hs hkp hp pos j g_val hpos hj hg_lt uQ vQ (by rwa [if_neg hqz] at huQ_pc)
            huQ_28 huQ_29 hx7 hx3 hx5 huQ_real
            ((huQ_w6s (CTRL_CUR_POS * 8) (by decide)).trans hPos)
            ((huQ_w6s (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide))).trans hJnat)
            ((huQ_w6s (W6_EU_SCR + ES_GVAL) (rrz_eu_scr_ok (by decide))).trans hG)
            (fun hg hle => by
              obtain ⟨h1, h2, h3, h4⟩ := hz_safe hg hle
              rw [hvQ_q, huQ_z (j - pos) h1]; exact ⟨h1, h2, h3, h4⟩)
        have huZ_28 : uZ.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (huZ_reg .x28 (Or.inl rfl)).trans huQ_28
        have huZ_29 : uZ.getReg .x29 = BitVec.ofNat 64 heap := (huZ_reg .x29 (Or.inr (Or.inl rfl))).trans huQ_29
        have huZ_30 : uZ.getReg .x30 = s.getReg .x30 := (huZ_reg .x30 (Or.inr (Or.inr rfl))).trans huQ_30s
        have huZ_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES →
            (off < W6_EUCLID_OFF ∨ W6_EUCLID_OFF + 160 * 16 ≤ off) →
            uZ.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hout =>
          (huZ_w6 off hoff (fun ⟨hg, hle⟩ => by have hlt := (hz_safe hg hle).1; omega)).trans (huQ_w6s off hoff)
        have hscr_out : ∀ es, es ≤ 200 → W6_EUCLID_OFF + 160 * 16 ≤ W6_EU_SCR + es := fun es _ => by
          have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; omega
        have hctrl_out : ∀ slot, slot < 32 → slot * 8 < W6_EUCLID_OFF := fun slot hsl => by
          have : W6_EUCLID_OFF = 434456 := rfl; omega
        -- 5708..5711: sd_es x0, ES_K2
        have cK0 := w6_eu_sd_es hs hkp hp 5708 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
          (w6_code_euclid128_at cfg 5708 1061 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5709 1062 rfl (by decide) _ rfl)
          (w6_code_euclid128_at cfg 5710 1063 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5711 1064 rfl (by decide) _ rfl)
          uZ huZ_pc huZ_28 0#64 (getReg_x0 _)
        let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
        let uZ1 := ((uZ.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) 0#64).setPC (pcAt 5712)
        have huZ1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uZ1.getMem (w6Addr heap off) = uZ.getMem (w6Addr heap off) := fun off hoff hne => by
          simp only [uZ1, getMem_setPC, w6EuScrAddr]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
        -- 5712..5801: rrz_ub_loop_at
        obtain ⟨uB1, stUb, cyUb, vB1, cUb, huB1_pc, huB1_real, hvB1_eq, hvB1_q, huB1_ctrl, huB1_reg, huB1_w6, hstUb, hcyUb⟩ :=
          rrz_ub_loop_at hs hkp hp j n 0 hj hn (Nat.zero_le n) uZ1 vQ rfl
            (by simp only [uZ1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huZ_28, heap])
            (by simp only [uZ1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huZ_29, heap])
            (realizes_of_memory (rrz_realizes_of_setMem_euScr (s := uZ.setReg .x31 baseAddr) (v := 0#64) ES_K2 hsp (by decide) (realizes_of_memory huZ_real (by simp only [mem_setReg_eq]))) (by simp only [uZ1, mem_setPC, heap]))
            ((huZ1_w6 (CTRL_N * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_K2; omega)).trans ((huZ_out _ (by decide) (Or.inl (hctrl_out CTRL_N (by decide)))).trans hctrlN))
            ((huZ1_w6 (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide)) (by unfold ES_J ES_K2; omega)).trans ((huZ_out _ (rrz_eu_scr_ok (by decide)) (Or.inr (hscr_out ES_J (by decide)))).trans hJnat))
            (by simp only [uZ1, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
            (by rw [hvQ_q]; exact hq_bd)
            (fun idx _ hi => by
              rw [hvQ_q, hvQ_eq (CellStaging64.activeBasis idx) (by simp [CellStaging64.activeBasis]) (by simp [CellStaging64.activeBasis]),
                hvQ_eq (CellStaging64.basis j idx) (by simp [CellStaging64.basis]) (by simp [CellStaging64.basis])]
              exact hub_safe idx hi)
        have huB1_28 : uB1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
          (huB1_reg .x28 (Or.inl rfl)).trans (by simp only [uZ1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huZ_28])
        have huB1_29 : uB1.getReg .x29 = BitVec.ofNat 64 heap :=
          (huB1_reg .x29 (Or.inr (Or.inl rfl))).trans (by simp only [uZ1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huZ_29])
        have huB1_30 : uB1.getReg .x30 = s.getReg .x30 :=
          (huB1_reg .x30 (Or.inr (Or.inr rfl))).trans (by simp only [uZ1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huZ_30])
        -- 5801..5804: sd_es x0, ES_K2
        have cK1 := w6_eu_sd_es hs hkp hp 5801 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
          (w6_code_euclid128_at cfg 5801 1154 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5802 1155 rfl (by decide) _ rfl)
          (w6_code_euclid128_at cfg 5803 1156 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5804 1157 rfl (by decide) _ rfl)
          uB1 huB1_pc huB1_28 0#64 (getReg_x0 _)
        let uB1z := ((uB1.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) 0#64).setPC (pcAt 5805)
        have huB1z_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uB1z.getMem (w6Addr heap off) = uZ.getMem (w6Addr heap off) := fun off hoff hne => by
          simp only [uB1z, getMem_setPC, w6EuScrAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
          exact (huB1_w6 off hoff hne).trans (huZ1_w6 off hoff hne)
        -- 5805..5894: rrz_un_loop_at
        have hvB1_an : ∀ idx, vB1 (CellStaging64.activeNu idx) = vals (CellStaging64.activeNu idx) := fun idx => by
          rw [hvB1_eq _ (by simp [CellStaging64.activeNu]) (by simp [CellStaging64.activeNu])]
          exact hvQ_eq _ (by simp [CellStaging64.activeNu]) (by simp [CellStaging64.activeNu])
        have hvB1_nu : ∀ idx, vB1 (CellStaging64.nu j idx) = vals (CellStaging64.nu j idx) := fun idx => by
          rw [hvB1_eq _ (by simp [CellStaging64.nu]) (by simp [CellStaging64.nu])]
          exact hvQ_eq _ (by simp [CellStaging64.nu]) (by simp [CellStaging64.nu])
        obtain ⟨uN1, stUn, cyUn, vN1, cUn, huN1_pc, huN1_real, hvN1_eq, hvN1_q, huN1_ctrl, huN1_reg, huN1_w6, hstUn, hcyUn⟩ :=
          rrz_un_loop_at hs hkp hp j 0 hj (Nat.zero_le j) uB1z vB1 rfl
            (by simp only [uB1z, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huB1_28, heap])
            (by simp only [uB1z, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huB1_29, heap])
            (realizes_of_memory (rrz_realizes_of_setMem_euScr (s := uB1.setReg .x31 baseAddr) (v := 0#64) ES_K2 hsp (by decide) (realizes_of_memory huB1_real (by simp only [mem_setReg_eq]))) (by simp only [uB1z, mem_setPC, heap]))
            ((huB1z_w6 (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide)) (by unfold ES_J ES_K2; omega)).trans ((huZ_out _ (rrz_eu_scr_ok (by decide)) (Or.inr (hscr_out ES_J (by decide)))).trans hJnat))
            (by simp only [uB1z, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
            (by rw [hvB1_q, hvQ_q]; exact hq_bd)
            (fun idx _ hi => by rw [hvB1_q, hvQ_q, hvB1_an idx, hvB1_nu idx]; exact hun_safe idx hi)
        have huN1_28 : uN1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
          (huN1_reg .x28 (Or.inl rfl)).trans (by simp only [uB1z, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huB1_28])
        have huN1_29 : uN1.getReg .x29 = BitVec.ofNat 64 heap :=
          (huN1_reg .x29 (Or.inr (Or.inl rfl))).trans (by simp only [uB1z, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huB1_29])
        have huN1_30 : uN1.getReg .x30 = s.getReg .x30 :=
          (huN1_reg .x30 (Or.inr (Or.inr rfl))).trans (by simp only [uB1z, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huB1_30])
        have huN1_w6z : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uN1.getMem (w6Addr heap off) = uZ.getMem (w6Addr heap off) := fun off hoff hne =>
          (huN1_w6 off hoff hne).trans (huB1z_w6 off hoff hne)
        -- 5894..5968: rrz_piv_at
        have hvN1_det : vN1 (CellReduction64.determinant (j + 1)) = vals (CellReduction64.determinant (j + 1)) := by
          rw [hvN1_eq _ (by simp [CellReduction64.determinant]) (by simp [CellReduction64.determinant])]
          simp only [rrzUpdNuFrom]
          rw [hvB1_eq _ (by simp [CellReduction64.determinant]) (by simp [CellReduction64.determinant])]
          exact hvQ_eq _ (by simp [CellReduction64.determinant]) (by simp [CellReduction64.determinant])
        have hvN1_anj : vN1 (CellStaging64.activeNu j) = vals (CellStaging64.activeNu j) := by
          rw [hvN1_eq _ (by simp [CellStaging64.activeNu]) (by simp [CellStaging64.activeNu])]
          simp only [rrzUpdNuFrom, CellStaging64.activeNu]
          rw [if_neg (by omega : ¬ (0 ≤ j ∧ j < j))]; exact hvB1_an j
        obtain ⟨uP, stP, cyP, vP, cPiv, huP_pc, huP_real, hvP_eq, huP_ctrl, huP_reg, huP_w6, hstP, hcyP⟩ :=
          rrz_piv_at hs hkp hp j hj uN1 vN1 huN1_pc huN1_28 huN1_29 huN1_real
            ((huN1_w6z (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide)) (by unfold ES_J ES_K2; omega)).trans ((huZ_out _ (rrz_eu_scr_ok (by decide)) (Or.inr (hscr_out ES_J (by decide)))).trans hJnat))
            (by rw [hvN1_q, hvB1_q, hvQ_q]; exact hq_bd)
            (by rw [hvN1_det]; exact hD_bd)
            (by rw [hvN1_q, hvB1_q, hvQ_q, hvN1_anj, hvN1_det]; exact hpiv_safe)
        have huP_w6z : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uP.getMem (w6Addr heap off) = uZ.getMem (w6Addr heap off) := fun off hoff hne =>
          (huP_w6 off hoff).trans (huN1_w6z off hoff hne)
        have hvP_step : RrzHeapEq vP (rrzStepHeap vals j n) := fun cell hw hq => by
          rw [hvP_eq cell hw hq]; unfold rrzStepHeap; rw [if_neg hqz]
          unfold CellHeap64.assign
          split_ifs with h1
          · subst h1; rw [hvN1_q, hvB1_q, hvQ_q, hvN1_anj, hvN1_det]
            simp only [rrzUpdNuFrom, rrzUpdBasisFrom, CellStaging64.activeNu, CellReduction64.determinant]
            rw [if_neg (by omega : ¬ (0 ≤ j ∧ j < j))]
          · rw [hvN1_eq cell hw hq, hvB1_q, hvQ_q]
            cases cell with
            | mk kd idx =>
              cases kd <;> simp only [rrzUpdNuFrom, rrzUpdBasisFrom]
              · exact (hvB1_eq _ (by simp) (by simp)).trans (hvQ_eq _ (by simp) (by simp))
              · exact (hvB1_eq _ (by simp) (by simp)).trans (hvQ_eq _ (by simp) (by simp))
              · exact (hvB1_eq _ (by simp) (by simp)).trans (hvQ_eq _ (by simp) (by simp))
              · exact (hvB1_eq _ (by simp) (by simp)).trans (hvQ_eq _ (by simp) (by simp))
              · rw [hvB1_eq _ (by simp) (by simp), hvQ_q]
                simp only [rrzUpdBasisFrom]
                split_ifs
                · rw [hvQ_eq ⟨.activeBasis, idx⟩ (by simp) (by simp), hvQ_eq (CellStaging64.basis j idx) (by simp [CellStaging64.basis]) (by simp [CellStaging64.basis])]
                · exact hvQ_eq ⟨.activeBasis, idx⟩ (by simp) (by simp)
              · split_ifs
                · change vB1 (CellStaging64.activeNu idx) - q * vB1 (CellStaging64.nu j idx) = _
                  rw [hvB1_an idx, hvB1_nu idx]
                  dsimp only [CellStaging64.nu]; rfl
                · exact hvB1_an idx
              · exact absurd rfl hw
              · exact absurd rfl hq
              · exact (hvB1_eq _ (by simp) (by simp)).trans (hvQ_eq _ (by simp) (by simp))
              · exact (hvB1_eq _ (by simp) (by simp)).trans (hvQ_eq _ (by simp) (by simp))
        refine ⟨uP, _, _, vP, (((((cZ.trans cK0).trans cUb).trans cK1).trans cUn).trans cPiv),
          huP_pc, huP_real, hvP_step,
          fun slot hsl => (huP_ctrl slot hsl).trans ((huN1_ctrl slot hsl).trans (by
            simp only [uB1z, getMem_setPC, w6EuScrAddr]
            rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
              huB1_ctrl slot hsl]
            simp only [uZ1, getMem_setPC, w6EuScrAddr]
            rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
              huZ_ctrl slot hsl])),
          (huP_reg .x28 (Or.inl rfl)).trans huN1_28,
          (huP_reg .x29 (Or.inr (Or.inl rfl))).trans huN1_29,
          (huP_reg .x30 (Or.inr (Or.inr rfl))).trans huN1_30,
          fun idx hidx => by
            have hne0 : W6_EUCLID_OFF + idx * 16 + 0 * 8 ≠ W6_EU_SCR + ES_K2 := by
              have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; unfold ES_K2; omega
            have hne1 : W6_EUCLID_OFF + idx * 16 + 1 * 8 ≠ W6_EU_SCR + ES_K2 := by
              have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; unfold ES_K2; omega
            have heqZ : readEuZ128 uP heap idx = readEuZ128 uZ heap idx := by
              unfold readEuZ128 w6EuZAddr
              rw [huP_w6z _ (rrz_eu_z_ok hidx (by decide)).1 hne1, huP_w6z _ (rrz_eu_z_ok hidx (by decide)).1 hne0]
            rw [heqZ, huZ_z idx hidx, hvQ_q, huQ_z idx hidx]
            dsimp only [zNext]
            by_cases hcond : g_val ≠ 0 ∧ pos ≤ j
            · by_cases hi : idx = j - pos
              · simp [hqz, hcond.1, hcond.2, hi, Function.update]
              · simp [hqz, hcond.1, hcond.2, hi, Function.update]
            · simp [hqz, hcond]; exact fun hg hp _ => absurd ⟨hg, hp⟩ hcond,
          fun off hoff hneK hout => (huP_w6z off hoff hneK).trans (huZ_out off hoff hout),
          by omega, by omega⟩
    obtain ⟨uB, stB, cyB, vB, cBody, huB_pc, huB_real, hvB_eq, huB_ctrl, huB_28, huB_29, huB_30, huB_z, huB_w6, hstB, hcyB⟩ := hBody
    -- 5968..5977: j -= 1, store ES_J, jump to 5539
    have hJ_out : W6_EUCLID_OFF + 160 * 16 ≤ W6_EU_SCR + ES_J := by
      have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; omega
    have cJd := w6_eu_ld_es hs hkp hp 5968 ES_J .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5968 1321 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5969 1322 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5970 1323 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5971 1324 rfl (by decide) _ rfl)
      uB huB_pc huB_28 (BitVec.ofNat 64 j)
      ((huB_w6 (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide)) (by unfold ES_J ES_K2; omega) (Or.inr hJ_out)).trans hJnat)
    let uB2 := (uB.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 5972)
    have cDec := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (w6_code_euclid128_at cfg 5972 1325 rfl (by decide) _ rfl) uB2 rfl
      (val := BitVec.ofInt 64 ((j : Int) - 1))
      (by simp only [uB2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_sub1_bv (by omega))
    let uB3 := (uB2.setReg .x2 (BitVec.ofInt 64 ((j : Int) - 1))).setPC (pcAt 5973)
    have cSdJ := w6_eu_sd_es hs hkp hp 5973 ES_J .x2 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5973 1326 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5974 1327 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5975 1328 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5976 1329 rfl (by decide) _ rfl)
      uB3 rfl (by simp only [uB3, uB2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huB_28, heap])
      (BitVec.ofInt 64 ((j : Int) - 1)) (by simp only [uB3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
    let uB4 := ((uB3.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_J) (BitVec.ofInt 64 ((j : Int) - 1))).setPC (pcAt 5977)
    have cJmp := w6_step_jal_x0 (regions := regs) (target := 5539) (by decide) (BitVec.ofNat 21 2095400)
      (w6_code_euclid128_at cfg 5977 1330 rfl (by decide) _ rfl) uB4 rfl (by decide)
    let uNext := uB4.setPC (pcAt 5539)
    have huN_w6B : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_J → uNext.getMem (w6Addr heap off) = uB.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uNext, uB4, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
      simp only [uB3, uB2, getMem_setPC, getMem_setReg]
    have huN_z : ∀ idx < 160, readEuZ128 uNext heap idx = zNext idx := fun idx hidx => by
      have hne0 : W6_EUCLID_OFF + idx * 16 + 0 * 8 ≠ W6_EU_SCR + ES_J := by
        have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; unfold ES_J; omega
      have hne1 : W6_EUCLID_OFF + idx * 16 + 1 * 8 ≠ W6_EU_SCR + ES_J := by
        have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; unfold ES_J; omega
      have heqB : readEuZ128 uNext heap idx = readEuZ128 uB heap idx := by
        unfold readEuZ128 w6EuZAddr
        rw [huN_w6B _ (rrz_eu_z_ok hidx (by decide)).1 hne1, huN_w6B _ (rrz_eu_z_ok hidx (by decide)).1 hne0]
      rw [heqB, huB_z idx hidx]
    -- Show RrzLoopSafe / rrzLoopState depend on z only at indices < 160 (via zNext = readEuZ128 uNext on < 160)
    have hSafe_uN : RrzLoopSafe n pos g_val j vB (readEuZ128 uNext heap) :=
      rrzLoopSafe_congr_z (fun idx hidx => (huN_z idx hidx).symm)
        (rrzLoopSafe_congr (fun c hw hq => (hvB_eq c hw hq).symm) hnext_safe)
    obtain ⟨t, stR, cyR, vFin, cRest, ht_pc, ht_real, ht_heq, ht_ctrl, ht_reg, ht_z, ht_w6, hstR, hcyR⟩ :=
      ih (by omega) uNext vB rfl
        (by simp only [uNext, uB4, uB3, uB2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huB_28, heap])
        (by simp only [uNext, uB4, uB3, uB2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huB_29, heap])
        (realizes_of_memory (rrz_realizes_of_setMem_euScr (s := uB3.setReg .x31 baseAddr) (v := BitVec.ofInt 64 ((j : Int) - 1)) ES_J hsp (by decide)
          (realizes_of_memory huB_real (by simp only [uB3, uB2, mem_setPC, mem_setReg_eq]))) (by simp only [uNext, uB4, mem_setPC, heap]))
        ((huN_w6B (CTRL_N * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_J; omega)).trans
          ((huB_w6 _ (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_K2; omega) (Or.inl (by have : W6_EUCLID_OFF = 434456 := rfl; unfold CTRL_N; omega))).trans hctrlN))
        ((huN_w6B (CTRL_CUR_POS * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_CUR_POS ES_J; omega)).trans
          ((huB_w6 _ (by decide) (by have := w6_eu_scr_val; unfold CTRL_CUR_POS ES_K2; omega) (Or.inl (by have : W6_EUCLID_OFF = 434456 := rfl; unfold CTRL_CUR_POS; omega))).trans hPos))
        ((huN_w6B (W6_EU_SCR + ES_GVAL) (rrz_eu_scr_ok (by decide)) (by unfold ES_GVAL ES_J; omega)).trans
          ((huB_w6 _ (rrz_eu_scr_ok (by decide)) (by unfold ES_GVAL ES_K2; omega) (Or.inr (by have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; omega))).trans hG))
        (by simp only [uNext, uB4, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
        hSafe_uN
    have hst_congr := rrzLoopState_congr (n := n) (pos := pos) (g_val := g_val) (cnt := j) (z := zNext) hvB_eq
    have hz_congr := rrzLoopState_congr_z (n := n) (pos := pos) (g_val := g_val) (cnt := j) (h := vB) huN_z
    refine ⟨t, _, _, vFin,
      (((((((cJ.trans cBr).trans cQ).trans cBody).trans cJd).trans cDec).trans (cSdJ.trans cJmp)).trans cRest),
      ht_pc, ht_real,
      fun c hw hq => (ht_heq c hw hq).trans ((congrArg (fun f => f c) hz_congr.1).trans (hst_congr.1 c hw hq)),
      fun slot hsl => (ht_ctrl slot hsl).trans (by
        simp only [uNext, uB4, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg]
        simp only [uB3, uB2, getMem_setPC, getMem_setReg]
        rw [huB_ctrl slot hsl, huQ_ctrl slot hsl]; simp only [u2, u1, getMem_setPC, getMem_setReg, heap]),
      fun r hr => (ht_reg r hr).trans (by
        rcases hr with rfl|rfl|rfl <;> simp only [uNext, uB4, uB3, uB2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · exact huB_28.trans hx28.symm
        · exact huB_29.trans hx29.symm
        · exact huB_30),
      fun idx hidx => (ht_z idx hidx).trans ((hz_congr.2 idx hidx).trans (congrArg (fun f => f idx) hst_congr.2)),
      fun off hoff hneJ hneK hout => (ht_w6 off hoff hneJ hneK hout).trans ((huN_w6B off hoff hneJ).trans (huB_w6 off hoff hneK hout)),
      by omega, by omega⟩

/-! ## Section 5B.6: Commit Loops (`rrz_cb_loop`, `rrz_cn_loop`) -/

private theorem rrz_cb_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (row n c : Nat) (hrow : row < n) (hn : n ≤ 1024) (hc : c ≤ n)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5982)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hRow : s.getMem (w6EuScrAddr (w6Heap p k a b) ES_ROW) = BitVec.ofNat 64 row)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap p k a b) ES_K2) = BitVec.ofNat 64 c)
    (hFits : ∀ idx, c ≤ idx → idx < n → |vals (CellStaging64.activeBasis idx)| < (2 : Int) ^ (32 * 19)) :
    let heap := w6Heap p k a b
    let vals' : Heap := fun cell => match cell with
      | ⟨.basis, idx⟩ => if idx / 1024 = row ∧ c ≤ idx % 1024 ∧ idx % 1024 < n then vals (CellStaging64.activeBasis (idx % 1024)) else vals cell
      | _ => vals cell
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6019 ∧
      Realizes t heap vals' ∧
      ControlFrame s t heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 200 * (n - c) + 6 ∧ cy ≤ 200 * (n - c) + 6 := by
  intro heap vals'
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  generalize hrem : n - c = rem
  induction rem generalizing c s vals with
  | zero =>
    have hcn : c = n := by omega
    have cK := w6_eu_ld_es hs hkp hp 5982 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5982 1335 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5983 1336 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5984 1337 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5985 1338 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 c) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5986)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_euclid128_at cfg 5986 1339 rfl (by decide) _ rfl) u1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
      (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hctrlN)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 5987)
    have cBr := w6_step_bge_ge (regions := regs) (target := 6019) (by decide) .x2 .x3 _
      (w6_code_euclid128_at cfg 5987 1340 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega))
      (by decide)
    have hveq : vals' = vals := by
      funext cell; cases cell with
      | mk kd idx => cases kd <;> simp only [vals']; split_ifs <;> omega
    refine ⟨u2.setPC (pcAt 6019), 6, 6, (cK.trans cN).trans cBr, rfl,
      by rw [hveq]; exact realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]),
      fun slot _ => by simp only [u2, u1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl|rfl|rfl <;> simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], le_rfl, le_rfl⟩
  | succ rem' ih =>
    have hclt : c < n := by omega
    have cK := w6_eu_ld_es hs hkp hp 5982 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5982 1335 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5983 1336 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5984 1337 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5985 1338 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 c) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5986)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (w6_code_euclid128_at cfg 5986 1339 rfl (by decide) _ rfl) u1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
      (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hctrlN)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 5987)
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (w6_code_euclid128_at cfg 5987 1340 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_true hclt)
    have cP0 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5988)
      rrz_cb_p0 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1341 8 (by decide) _ rrz_cb_p0_eq) (by decide) (u2.setPC (pcAt 5988)) rfl
    obtain ⟨u3, hu3_def⟩ : ∃ u3 : State, u3 = (AluFast.execAluList (u2.setPC (pcAt 5988)) rrz_cb_p0).setPC (pcAt 5996) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList (u2.setPC (pcAt 5988)) rrz_cb_p0).setPC (pcAt 5996)) _ _ at cP0; rw [← hu3_def] at cP0
    have hu3_mem : u3.mem = s.mem := by rw [hu3_def, mem_setPC, AluFast.mem_execAluList]; simp only [u2, u1, mem_setPC, mem_setReg_eq]
    have hu3_2 : u3.getReg .x2 = BitVec.ofNat 64 c := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu3_18 : u3.getReg .x18 = (CellStaging64.activeBasis c).pointer heap := by
      rw [hu3_def]; simp only [rrz_cb_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_basis_stride_const, act_basis_base_const]
      simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]; exact eu_ptr_act_basis_bv heap c
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]
    have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]
    have hu3_30 : u3.getReg .x30 = s.getReg .x30 := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have cR := w6_eu_ld_es hs hkp hp 5996 ES_ROW .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5996 1349 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5997 1350 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5998 1351 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5999 1352 rfl (by decide) _ rfl)
      u3 (by rw [hu3_def, pc_setPC]) hu3_28 (BitVec.ofNat 64 row) ((rrz_getMem_of_mem_eq hu3_mem _).trans hRow)
    let u3b := (u3.setReg .x4 (BitVec.ofNat 64 row)).setPC (pcAt 6000)
    have cP1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6000)
      rrz_cb_p1 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1353 8 (by decide) _ rrz_cb_p1_eq) (by decide) u3b rfl
    obtain ⟨u4, hu4_def⟩ : ∃ u4 : State, u4 = (AluFast.execAluList u3b rrz_cb_p1).setPC (pcAt 6008) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u3b rrz_cb_p1).setPC (pcAt 6008)) _ _ at cP1; rw [← hu4_def] at cP1
    have hu4_mem : u4.mem = s.mem := by rw [hu4_def, mem_setPC, AluFast.mem_execAluList]; simp only [u3b, mem_setPC, mem_setReg_eq, hu3_mem]
    have hu4_18 : u4.getReg .x18 = (CellStaging64.activeBasis c).pointer heap := by
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x18 (by decide)]
      simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_18]
    have hu4_20 : u4.getReg .x20 = (CellStaging64.basis row c).pointer heap := by
      rw [hu4_def]; simp only [rrz_cb_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        getReg_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 168 < 2048), basis_base_const]
      simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_2, hu3_29]
      rw [show (BitVec.ofNat 6 10).toNat = 10 from rfl]; exact eu_ptr_basis_bv heap row c (by omega) (by omega)
    have hu4_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u4.getReg r = u3b.getReg r := fun r hr => by
      rw [hu4_def, getReg_setPC]; exact AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)
    have ha_pl : (CellStaging64.activeBasis c).placed := by change c < 1024; omega
    have hb_pl : (CellStaging64.basis row c).placed := by change 1024 * row + c < 1024 * 1024; omega
    have hu4_real : Realizes u4 heap vals := realizes_of_memory hreal hu4_mem
    have hlen_le : Digit32Cell.usedLength u4 ((CellStaging64.activeBasis c).pointer heap) ≤ 19 :=
      eu_usedLength_le_of_abs hu4_real ha_pl (by decide) (hFits c le_rfl hclt)
    obtain ⟨u5, stCp, cyCp, cCp, hu5_pc, hu5_real, hu5_ctrl, hu5_reg, hu5_fr, hstCp, hcyCp⟩ :=
      w6_eu_copy hs hkp hp 6008 (BitVec.ofNat 21 2085328) u4 vals (CellStaging64.activeBasis c) (CellStaging64.basis row c)
        (by decide) (w6_code_euclid128_at cfg 6008 1361 rfl (by decide) _ rfl) (by rw [hu4_def, pc_setPC]) (by decide)
        hu4_real ha_pl hb_pl hu4_18 hu4_20 hlen_le
    have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (hu5_reg .x28 (Or.inl rfl)).trans ((hu4_keep .x28 (Or.inl rfl)).trans (by simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_28]))
    have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 heap :=
      (hu5_reg .x29 (Or.inr (Or.inl rfl))).trans ((hu4_keep .x29 (Or.inr (Or.inl rfl))).trans (by simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_29]))
    have hu5_30 : u5.getReg .x30 = s.getReg .x30 :=
      (hu5_reg .x30 (Or.inr (Or.inr rfl))).trans ((hu4_keep .x30 (Or.inr (Or.inr rfl))).trans (by simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_30]))
    have hu5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu5_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (rrz_getMem_of_mem_eq hu4_mem _)
    have cK2 := w6_eu_ld_es hs hkp hp 6009 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6009 1362 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6010 1363 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6011 1364 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6012 1365 rfl (by decide) _ rfl)
      u5 hu5_pc hu5_28 (BitVec.ofNat 64 c) ((hu5_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u6 := (u5.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 6013)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (w6_code_euclid128_at cfg 6013 1366 rfl (by decide) _ rfl) u6 rfl
      (val := BitVec.ofNat 64 (c + 1)) (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_add1_bv (by omega))
    let u7 := (u6.setReg .x2 (BitVec.ofNat 64 (c + 1))).setPC (pcAt 6014)
    have cSd := w6_eu_sd_es hs hkp hp 6014 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6014 1367 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6015 1368 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6016 1369 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6017 1370 rfl (by decide) _ rfl)
      u7 rfl (by simp only [u7, u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_28, heap])
      (BitVec.ofNat 64 (c + 1)) (by simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
    let u8 := ((u7.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (c + 1))).setPC (pcAt 6018)
    have cJ := w6_step_jal_x0 (regions := regs) (target := 5982) (by decide) (BitVec.ofNat 21 2097008)
      (w6_code_euclid128_at cfg 6018 1371 rfl (by decide) _ rfl) u8 rfl (by decide)
    let uNext := u8.setPC (pcAt 5982)
    let vals1 := CellHeap64.assign vals (CellStaging64.basis row c) (vals (CellStaging64.activeBasis c))
    have huN_real : Realizes uNext heap vals1 :=
      realizes_of_memory (rrz_realizes_of_setMem_euScr (s := u7.setReg .x31 baseAddr) (v := BitVec.ofNat 64 (c + 1)) ES_K2 hsp (by decide)
        (realizes_of_memory hu5_real (by simp only [u7, u6, mem_setPC, mem_setReg_eq]))) (by simp only [uNext, u8, mem_setPC])
    have huN_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uNext, u8, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
      simp only [u7, u6, getMem_setPC, getMem_setReg]; exact hu5_w6 off hoff
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht_real, ht_ctrl, ht_reg, ht_w6, hstR, hcyR⟩ :=
      ih (c + 1) (by omega) uNext vals1 rfl
        (by simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_28, heap])
        (by simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_29, heap])
        huN_real
        ((huN_w6 (CTRL_N * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_K2; omega)).trans hctrlN)
        ((huN_w6 (W6_EU_SCR + ES_ROW) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_K2; omega)).trans hRow)
        (by simp only [uNext, u8, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
        (fun idx hi1 hi2 => by
          have : vals1 (CellStaging64.activeBasis idx) = vals (CellStaging64.activeBasis idx) := by
            simp only [vals1, CellHeap64.assign, CellStaging64.activeBasis, CellStaging64.basis, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
          rw [this]; exact hFits idx (by omega) hi2) (by omega)
    have hveq : (fun cell => match cell with
        | ⟨.basis, idx⟩ => if idx / 1024 = row ∧ c + 1 ≤ idx % 1024 ∧ idx % 1024 < n then vals1 (CellStaging64.activeBasis (idx % 1024)) else vals1 cell
        | _ => vals1 cell) = vals' := by
      funext cell; cases cell with
      | mk kd idx =>
        cases kd <;> simp only [vals', vals1, CellHeap64.assign, CellStaging64.activeBasis, CellStaging64.basis,
          Cell.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
        · have hdm := Nat.div_add_mod idx 1024
          by_cases h1 : idx / 1024 = row ∧ c + 1 ≤ idx % 1024 ∧ idx % 1024 < n
          · rw [if_pos h1, if_pos ⟨h1.1, by omega, h1.2.2⟩]
          · rw [if_neg h1]
            by_cases h2 : idx = 1024 * row + c
            · have hdiv : idx / 1024 = row := by omega
              have hmod : idx % 1024 = c := by omega
              rw [if_pos h2, if_pos ⟨hdiv, by omega, by omega⟩, hmod]
            · rw [if_neg h2, if_neg (by intro ⟨hd, hge, hlt⟩; apply h1; refine ⟨hd, ?_, hlt⟩; have : idx % 1024 ≠ c := fun hm => h2 (by omega); omega)]
    have hcy_all : AluFast.aluCycles rrz_cb_p0 = 9 ∧ AluFast.aluCycles rrz_cb_p1 = 9 := ⟨by decide, by decide⟩
    have hlen_all : rrz_cb_p0.length = 8 ∧ rrz_cb_p1.length = 8 := ⟨rfl, rfl⟩
    dsimp only [heap] at hlen_le
    refine ⟨t, _, _, (((((((((cK.trans cN).trans cBr).trans cP0).trans cR).trans cP1).trans cCp).trans cK2).trans cInc).trans (cSd.trans cJ)).trans cRest,
      ht_pc, by rwa [hveq] at ht_real,
      fun slot hsl => (ht_ctrl slot hsl).trans (by
        simp only [uNext, u8, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg]
        simp only [u7, u6, getMem_setPC, getMem_setReg]; exact (hu5_ctrl slot hsl).trans (rrz_getMem_of_mem_eq hu4_mem _)),
      fun r hr => (ht_reg r hr).trans (by
        rcases hr with rfl|rfl|rfl <;> simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · exact hu5_28.trans hx28.symm
        · exact hu5_29.trans hx29.symm
        · exact hu5_30),
      fun off hoff hne => (ht_w6 off hoff hne).trans (huN_w6 off hoff hne),
      by omega, by omega⟩

private theorem rrz_cn_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (row k_lim r : Nat) (hrow : row < 1024) (hk : k_lim ≤ row) (hr : r ≤ k_lim)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 6023)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hRow : s.getMem (w6EuScrAddr (w6Heap p k a b) ES_ROW) = BitVec.ofNat 64 row)
    (hKlim : s.getMem (w6EuScrAddr (w6Heap p k a b) ES_KLIM) = BitVec.ofNat 64 k_lim)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap p k a b) ES_K2) = BitVec.ofNat 64 r)
    (hFits : ∀ idx, r ≤ idx → idx < k_lim → |vals (CellStaging64.activeNu idx)| < (2 : Int) ^ (32 * 35137)) :
    let heap := w6Heap p k a b
    let vals' : Heap := fun cell => match cell with
      | ⟨.nu, idx⟩ => if idx / 1024 = row ∧ r ≤ idx % 1024 ∧ idx % 1024 < k_lim then vals (CellStaging64.activeNu (idx % 1024)) else vals cell
      | _ => vals cell
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6064 ∧
      Realizes t heap vals' ∧
      ControlFrame s t heap ∧
      (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → t.getReg reg = s.getReg reg) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 220000 * (k_lim - r) + 9 ∧ cy ≤ 220000 * (k_lim - r) + 9 := by
  intro heap vals'
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  generalize hrem : k_lim - r = rem
  induction rem generalizing r s vals with
  | zero =>
    have hrk : r = k_lim := by omega
    have cK := w6_eu_ld_es hs hkp hp 6023 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6023 1376 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6024 1377 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6025 1378 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6026 1379 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 r) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 6027)
    have cKl := w6_eu_ld_es hs hkp hp 6027 ES_KLIM .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6027 1380 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6028 1381 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6029 1382 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6030 1383 rfl (by decide) _ rfl)
      u1 rfl (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 k_lim) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hKlim)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 k_lim)).setPC (pcAt 6031)
    have cBr := w6_step_bge_ge (regions := regs) (target := 6064) (by decide) .x2 .x3 _
      (w6_code_euclid128_at cfg 6031 1384 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega))
      (by decide)
    have hveq : vals' = vals := by
      funext cell; cases cell with
      | mk kd idx => cases kd <;> simp only [vals']; split_ifs <;> omega
    refine ⟨u2.setPC (pcAt 6064), 9, 9, (cK.trans cKl).trans cBr, rfl,
      by rw [hveq]; exact realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]),
      fun slot _ => by simp only [u2, u1, getMem_setPC, getMem_setReg],
      fun reg hreg => by rcases hreg with rfl|rfl|rfl <;> simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], le_rfl, le_rfl⟩
  | succ rem' ih =>
    have hrlt : r < k_lim := by omega
    have cK := w6_eu_ld_es hs hkp hp 6023 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6023 1376 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6024 1377 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6025 1378 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6026 1379 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 r) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 6027)
    have cKl := w6_eu_ld_es hs hkp hp 6027 ES_KLIM .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6027 1380 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6028 1381 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6029 1382 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6030 1383 rfl (by decide) _ rfl)
      u1 rfl (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 k_lim) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hKlim)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 k_lim)).setPC (pcAt 6031)
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (w6_code_euclid128_at cfg 6031 1384 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_true hrlt)
    have cP0 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6032)
      rrz_cn_p0 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1385 8 (by decide) _ rrz_cn_p0_eq) (by decide) (u2.setPC (pcAt 6032)) rfl
    obtain ⟨u3, hu3_def⟩ : ∃ u3 : State, u3 = (AluFast.execAluList (u2.setPC (pcAt 6032)) rrz_cn_p0).setPC (pcAt 6040) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList (u2.setPC (pcAt 6032)) rrz_cn_p0).setPC (pcAt 6040)) _ _ at cP0; rw [← hu3_def] at cP0
    have hu3_mem : u3.mem = s.mem := by rw [hu3_def, mem_setPC, AluFast.mem_execAluList]; simp only [u2, u1, mem_setPC, mem_setReg_eq]
    have hu3_2 : u3.getReg .x2 = BitVec.ofNat 64 r := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu3_18 : u3.getReg .x18 = (CellStaging64.activeNu r).pointer heap := by
      rw [hu3_def]; simp only [rrz_cn_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_nu_stride_const, act_nu_base_const]
      simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]; exact eu_ptr_act_nu_bv heap r
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]
    have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]
    have hu3_30 : u3.getReg .x30 = s.getReg .x30 := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have cR := w6_eu_ld_es hs hkp hp 6040 ES_ROW .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6040 1393 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6041 1394 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6042 1395 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6043 1396 rfl (by decide) _ rfl)
      u3 (by rw [hu3_def, pc_setPC]) hu3_28 (BitVec.ofNat 64 row) ((rrz_getMem_of_mem_eq hu3_mem _).trans hRow)
    let u3b := (u3.setReg .x4 (BitVec.ofNat 64 row)).setPC (pcAt 6044)
    have cP1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6044)
      rrz_cn_p1 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1397 9 (by decide) _ rrz_cn_p1_eq) (by decide) u3b rfl
    obtain ⟨u4, hu4_def⟩ : ∃ u4 : State, u4 = (AluFast.execAluList u3b rrz_cn_p1).setPC (pcAt 6053) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u3b rrz_cn_p1).setPC (pcAt 6053)) _ _ at cP1; rw [← hu4_def] at cP1
    have hu4_mem : u4.mem = s.mem := by rw [hu4_def, mem_setPC, AluFast.mem_execAluList]; simp only [u3b, mem_setPC, mem_setReg_eq, hu3_mem]
    have hu4_18 : u4.getReg .x18 = (CellStaging64.activeNu r).pointer heap := by
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x18 (by decide)]
      simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_18]
    have hu4_20 : u4.getReg .x20 = (CellStaging64.nu row r).pointer heap := by
      rw [hu4_def]; simp only [rrz_cn_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, det_stride_const, nu_base_const]
      simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_2, hu3_29]
      rw [show (BitVec.ofNat 6 10).toNat = 10 from rfl]; exact eu_ptr_nu_bv heap row r hrow (by omega)
    have hu4_keep : ∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → u4.getReg reg = u3b.getReg reg := fun reg hreg => by
      rw [hu4_def, getReg_setPC]; exact AluFast.getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl|rfl|rfl <;> decide)
    have ha_pl : (CellStaging64.activeNu r).placed := by change r < 1024; omega
    have hn_pl : (CellStaging64.nu row r).placed := by change 1024 * row + r < 1024 * 1024; omega
    have hu4_real : Realizes u4 heap vals := realizes_of_memory hreal hu4_mem
    have hlen_le : Digit32Cell.usedLength u4 ((CellStaging64.activeNu r).pointer heap) ≤ 35137 :=
      eu_usedLength_le_of_abs hu4_real ha_pl (by decide) (hFits r le_rfl hrlt)
    obtain ⟨u5, stCp, cyCp, cCp, hu5_pc, hu5_real, hu5_ctrl, hu5_reg, hu5_fr, hstCp, hcyCp⟩ :=
      w6_eu_copy hs hkp hp 6053 (BitVec.ofNat 21 2085148) u4 vals (CellStaging64.activeNu r) (CellStaging64.nu row r)
        (by decide) (w6_code_euclid128_at cfg 6053 1406 rfl (by decide) _ rfl) (by rw [hu4_def, pc_setPC]) (by decide)
        hu4_real ha_pl hn_pl hu4_18 hu4_20 hlen_le
    have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (hu5_reg .x28 (Or.inl rfl)).trans ((hu4_keep .x28 (Or.inl rfl)).trans (by simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_28]))
    have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 heap :=
      (hu5_reg .x29 (Or.inr (Or.inl rfl))).trans ((hu4_keep .x29 (Or.inr (Or.inl rfl))).trans (by simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_29]))
    have hu5_30 : u5.getReg .x30 = s.getReg .x30 :=
      (hu5_reg .x30 (Or.inr (Or.inr rfl))).trans ((hu4_keep .x30 (Or.inr (Or.inr rfl))).trans (by simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_30]))
    have hu5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu5_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (rrz_getMem_of_mem_eq hu4_mem _)
    have cK2 := w6_eu_ld_es hs hkp hp 6054 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6054 1407 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6055 1408 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6056 1409 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6057 1410 rfl (by decide) _ rfl)
      u5 hu5_pc hu5_28 (BitVec.ofNat 64 r) ((hu5_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u6 := (u5.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 6058)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (w6_code_euclid128_at cfg 6058 1411 rfl (by decide) _ rfl) u6 rfl
      (val := BitVec.ofNat 64 (r + 1)) (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_add1_bv (by omega))
    let u7 := (u6.setReg .x2 (BitVec.ofNat 64 (r + 1))).setPC (pcAt 6059)
    have cSd := w6_eu_sd_es hs hkp hp 6059 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6059 1412 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6060 1413 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6061 1414 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6062 1415 rfl (by decide) _ rfl)
      u7 rfl (by simp only [u7, u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_28, heap])
      (BitVec.ofNat 64 (r + 1)) (by simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
    let u8 := ((u7.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (r + 1))).setPC (pcAt 6063)
    have cJ := w6_step_jal_x0 (regions := regs) (target := 6023) (by decide) (BitVec.ofNat 21 2096992)
      (w6_code_euclid128_at cfg 6063 1416 rfl (by decide) _ rfl) u8 rfl (by decide)
    let uNext := u8.setPC (pcAt 6023)
    let vals1 := CellHeap64.assign vals (CellStaging64.nu row r) (vals (CellStaging64.activeNu r))
    have huN_real : Realizes uNext heap vals1 :=
      realizes_of_memory (rrz_realizes_of_setMem_euScr (s := u7.setReg .x31 baseAddr) (v := BitVec.ofNat 64 (r + 1)) ES_K2 hsp (by decide)
        (realizes_of_memory hu5_real (by simp only [u7, u6, mem_setPC, mem_setReg_eq]))) (by simp only [uNext, u8, mem_setPC])
    have huN_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uNext, u8, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
      simp only [u7, u6, getMem_setPC, getMem_setReg]; exact hu5_w6 off hoff
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht_real, ht_ctrl, ht_reg, ht_w6, hstR, hcyR⟩ :=
      ih (r + 1) (by omega) uNext vals1 rfl
        (by simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_28, heap])
        (by simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_29, heap])
        huN_real
        ((huN_w6 (W6_EU_SCR + ES_ROW) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_K2; omega)).trans hRow)
        ((huN_w6 (W6_EU_SCR + ES_KLIM) (rrz_eu_scr_ok (by decide)) (by unfold ES_KLIM ES_K2; omega)).trans hKlim)
        (by simp only [uNext, u8, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
        (fun idx hi1 hi2 => by
          have : vals1 (CellStaging64.activeNu idx) = vals (CellStaging64.activeNu idx) := by
            simp only [vals1, CellHeap64.assign, CellStaging64.activeNu, CellStaging64.nu, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
          rw [this]; exact hFits idx (by omega) hi2) (by omega)
    have hveq : (fun cell => match cell with
        | ⟨.nu, idx⟩ => if idx / 1024 = row ∧ r + 1 ≤ idx % 1024 ∧ idx % 1024 < k_lim then vals1 (CellStaging64.activeNu (idx % 1024)) else vals1 cell
        | _ => vals1 cell) = vals' := by
      funext cell; cases cell with
      | mk kd idx =>
        cases kd <;> simp only [vals', vals1, CellHeap64.assign, CellStaging64.activeNu, CellStaging64.nu,
          Cell.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
        · have hdm := Nat.div_add_mod idx 1024
          by_cases h1 : idx / 1024 = row ∧ r + 1 ≤ idx % 1024 ∧ idx % 1024 < k_lim
          · rw [if_pos h1, if_pos ⟨h1.1, by omega, h1.2.2⟩]
          · rw [if_neg h1]
            by_cases h2 : idx = 1024 * row + r
            · have hdiv : idx / 1024 = row := by omega
              have hmod : idx % 1024 = r := by omega
              rw [if_pos h2, if_pos ⟨hdiv, by omega, by omega⟩, hmod]
            · rw [if_neg h2, if_neg (by intro ⟨hd, hge, hlt⟩; apply h1; refine ⟨hd, ?_, hlt⟩; have : idx % 1024 ≠ r := fun hm => h2 (by omega); omega)]
    have hcy_all : AluFast.aluCycles rrz_cn_p0 = 9 ∧ AluFast.aluCycles rrz_cn_p1 = 10 := ⟨by decide, by decide⟩
    have hlen_all : rrz_cn_p0.length = 8 ∧ rrz_cn_p1.length = 9 := ⟨rfl, rfl⟩
    dsimp only [heap] at hlen_le
    refine ⟨t, _, _, (((((((((cK.trans cKl).trans cBr).trans cP0).trans cR).trans cP1).trans cCp).trans cK2).trans cInc).trans (cSd.trans cJ)).trans cRest,
      ht_pc, by rwa [hveq] at ht_real,
      fun slot hsl => (ht_ctrl slot hsl).trans (by
        simp only [uNext, u8, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg]
        simp only [u7, u6, getMem_setPC, getMem_setReg]; exact (hu5_ctrl slot hsl).trans (rrz_getMem_of_mem_eq hu4_mem _)),
      fun reg hreg => (ht_reg reg hreg).trans (by
        rcases hreg with rfl|rfl|rfl <;> simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · exact hu5_28.trans hx28.symm
        · exact hu5_29.trans hx29.symm
        · exact hu5_30),
      fun off hoff hne => (ht_w6 off hoff hne).trans (huN_w6 off hoff hne),
      by omega, by omega⟩

/-! ## Section 5B.7: Master Theorem `w6_reduce_row_with_z_at` (`5426..6068`) -/

/-- Staged heap before `rrz_j_loop`: `activeBasis[0..n-1] = basis[row, 0..n-1]`, `activeNu[0..k_lim-1] = nu[row, 0..k_lim-1]`. -/
def rrzStagedHeap (vals : Heap) (row n k_lim : Nat) : Heap :=
  fun cell => match cell with
    | ⟨.activeBasis, idx⟩ => if idx < n then vals (CellStaging64.basis row idx) else vals cell
    | ⟨.activeNu, idx⟩ => if idx < k_lim then vals (CellStaging64.nu row idx) else vals cell
    | _ => vals cell

/-- Complete execution proof of `fn_reduce_row_with_z` (`5426..6068`):
size-reduces row `row` against `0..k_lim-1` in `basis` and `nu`, simultaneously updating 128-bit
`z[j - pos] += g_val * q_j` whenever `g_val ≠ 0 ∧ pos ≤ j`. -/
theorem w6_reduce_row_with_z_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (row k_lim g_val n pos : Nat)
    (hrow : row < n) (hk : k_lim ≤ row) (hn : n ≤ 1024) (hpos : pos < 1024) (hg_lt : g_val < 2 ^ 63)
    (s : State) (vals : Heap) (retPC : Word)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hpc : s.pc = pcAt 5426)
    (hx1 : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 row)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 k_lim)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 g_val)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap p k a b))
    (hreal : Realizes s (w6Heap p k a b) vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hPos : s.getMem (w6CtrlAddr (w6Heap p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hSafe : RrzLoopSafe n pos g_val k_lim (rrzStagedHeap vals row n k_lim) (readEuZ128 s (w6Heap p k a b)))
    (hFinB : ∀ c < n, |(rrzLoopState n pos g_val k_lim (rrzStagedHeap vals row n k_lim, readEuZ128 s (w6Heap p k a b))).1 (CellStaging64.activeBasis c)| < (2 : Int) ^ (32 * 19))
    (hFinN : ∀ r < k_lim, |(rrzLoopState n pos g_val k_lim (rrzStagedHeap vals row n k_lim, readEuZ128 s (w6Heap p k a b))).1 (CellStaging64.activeNu r)| < (2 : Int) ^ (32 * 35137)) :
    let heap := w6Heap p k a b
    let res := rrzLoopState n pos g_val k_lim (rrzStagedHeap vals row n k_lim, readEuZ128 s heap)
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = retPC ∧
      Realizes t heap vals' ∧
      (∀ r c, r < 1024 → c < 1024 → vals' (CellStaging64.basis r c) =
        if r = row ∧ c < n then res.1 (CellStaging64.activeBasis c) else vals (CellStaging64.basis r c)) ∧
      (∀ r c, r < 1024 → c < 1024 → vals' (CellStaging64.nu r c) =
        if r = row ∧ c < k_lim then res.1 (CellStaging64.activeNu c) else vals (CellStaging64.nu r c)) ∧
      (∀ idx, vals' (CellReduction64.determinant idx) = vals (CellReduction64.determinant idx)) ∧
      (∀ idx, vals' ⟨.constant, idx⟩ = vals ⟨.constant, idx⟩) ∧
      ControlFrame s t heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ idx < 160, readEuZ128 t heap idx = res.2 idx) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES →
        off ≠ W6_EU_SCR + ES_RA1 → off ≠ W6_EU_SCR + ES_ROW → off ≠ W6_EU_SCR + ES_KLIM →
        off ≠ W6_EU_SCR + ES_GVAL → off ≠ W6_EU_SCR + ES_J → off ≠ W6_EU_SCR + ES_K2 →
        (off < W6_EUCLID_OFF ∨ W6_EUCLID_OFF + 160 * 16 ≤ off) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 100000000000 * k_lim + 500000000 ∧ cy ≤ 100000000000 * k_lim + 500000000 := by
  intro heap res
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  by_cases hk0 : k_lim = 0
  · subst hk0
    have cB := w6_step_bne_eq (regions := regs) (by decide) .x11 .x0 _
      (w6_code_euclid128_at cfg 5426 779 rfl (by decide) _ rfl) s hpc (by rw [hx11, getReg_x0])
    have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
      (w6_code_euclid128_at cfg 5427 780 rfl (by decide) _ rfl) (s.setPC (pcAt 5427)) rfl
      (by rw [getReg_setPC, hx1]) hret_even
    refine ⟨(s.setPC (pcAt 5427)).setPC retPC, 2, 2, vals, cB.trans cRet, rfl,
      realizes_of_memory hreal (by simp only [mem_setPC]),
      fun r c _ _ => by
        simp only [res, rrzLoopState, rrzStagedHeap, CellStaging64.activeBasis]
        by_cases h1 : r = row ∧ c < n
        · rw [if_pos h1, if_pos h1.2, h1.1]
        · rw [if_neg h1],
      fun r c _ _ => by simp only [res, rrzLoopState, rrzStagedHeap]; rw [if_neg (by omega)],
      fun _ => rfl,
      fun _ => rfl,
      fun _ _ => by simp only [getMem_setPC],
      fun _ _ => by simp only [getReg_setPC],
      fun idx _ => by unfold readEuZ128; simp only [getMem_setPC, res, rrzLoopState]; rfl,
      fun _ _ _ _ _ _ _ _ _ => by simp only [getMem_setPC], by decide, by decide⟩
  · have hk_bv_ne : BitVec.ofNat 64 k_lim ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
    have cB0 := w6_step_bne_ne (regions := regs) (target := 5428) (by decide) .x11 .x0 _
      (w6_code_euclid128_at cfg 5426 779 rfl (by decide) _ rfl) s hpc
      (by rw [hx11, getReg_x0]; exact hk_bv_ne) (by decide)
    let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
    -- 5428..5447: store ES_RA1, ES_ROW, ES_KLIM, ES_GVAL, ES_K2=0
    have cS1 := w6_eu_sd_es hs hkp hp 5428 ES_RA1 .x1 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5428 781 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5429 782 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5430 783 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5431 784 rfl (by decide) _ rfl)
      (s.setPC (pcAt 5428)) rfl (by rw [getReg_setPC]; exact hx28) retPC (by rw [getReg_setPC]; exact hx1)
    let u1 := (((s.setPC (pcAt 5428)).setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_RA1) retPC).setPC (pcAt 5432)
    have cS2 := w6_eu_sd_es hs hkp hp 5432 ES_ROW .x10 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5432 785 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5433 786 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5434 787 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5435 788 rfl (by decide) _ rfl)
      u1 rfl (by simp only [u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 row) (by simp only [u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx10])
    let u2 := ((u1.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_ROW) (BitVec.ofNat 64 row)).setPC (pcAt 5436)
    have cS3 := w6_eu_sd_es hs hkp hp 5436 ES_KLIM .x11 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5436 789 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5437 790 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5438 791 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5439 792 rfl (by decide) _ rfl)
      u2 rfl (by simp only [u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 k_lim) (by simp only [u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx11])
    let u3 := ((u2.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_KLIM) (BitVec.ofNat 64 k_lim)).setPC (pcAt 5440)
    have cS4 := w6_eu_sd_es hs hkp hp 5440 ES_GVAL .x12 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5440 793 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5441 794 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5442 795 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5443 796 rfl (by decide) _ rfl)
      u3 rfl (by simp only [u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 g_val) (by simp only [u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx12])
    let u4 := ((u3.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_GVAL) (BitVec.ofNat 64 g_val)).setPC (pcAt 5444)
    have cS5 := w6_eu_sd_es hs hkp hp 5444 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5444 797 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5445 798 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5446 799 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5447 800 rfl (by decide) _ rfl)
      u4 rfl (by simp only [u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      0#64 (getReg_x0 _)
    let u5 := ((u4.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) 0#64).setPC (pcAt 5448)
    have hu5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES →
        off ≠ W6_EU_SCR + ES_RA1 → off ≠ W6_EU_SCR + ES_ROW → off ≠ W6_EU_SCR + ES_KLIM →
        off ≠ W6_EU_SCR + ES_GVAL → off ≠ W6_EU_SCR + ES_K2 →
        u5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff h1 h2 h3 h4 h5 => by
      simp only [u5, u4, u3, u2, u1, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) h5), getMem_setReg,
        getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) h4), getMem_setReg,
        getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) h3), getMem_setReg,
        getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) h2), getMem_setReg,
        getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) h1), getMem_setReg,
        getMem_setPC]
    have hu5_es : u5.getMem (w6EuScrAddr heap ES_RA1) = retPC ∧
        u5.getMem (w6EuScrAddr heap ES_ROW) = BitVec.ofNat 64 row ∧
        u5.getMem (w6EuScrAddr heap ES_KLIM) = BitVec.ofNat 64 k_lim ∧
        u5.getMem (w6EuScrAddr heap ES_GVAL) = BitVec.ofNat 64 g_val ∧
        u5.getMem (w6EuScrAddr heap ES_K2) = 0#64 := by
      refine ⟨?_, ?_, ?_, ?_, by simp only [u5, getMem_setPC]; exact MachineState.getMem_setMem_eq⟩
      · simp only [u5, u4, u3, u2, u1, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_K2; omega)), getMem_setReg,
          getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_GVAL; omega)), getMem_setReg,
          getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_KLIM; omega)), getMem_setReg,
          getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_ROW; omega)), getMem_setReg,
          getMem_setPC, MachineState.getMem_setMem_eq]
      · simp only [u5, u4, u3, u2, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_K2; omega)), getMem_setReg,
          getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_GVAL; omega)), getMem_setReg,
          getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_KLIM; omega)), getMem_setReg,
          getMem_setPC, MachineState.getMem_setMem_eq]
      · simp only [u5, u4, u3, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_KLIM ES_K2; omega)), getMem_setReg,
          getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_KLIM ES_GVAL; omega)), getMem_setReg,
          getMem_setPC, MachineState.getMem_setMem_eq]
      · simp only [u5, u4, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp (rrz_eu_scr_ok (by decide)) (rrz_eu_scr_ok (by decide)) (by unfold ES_GVAL ES_K2; omega)), getMem_setReg,
          getMem_setPC, MachineState.getMem_setMem_eq]
    have hu5_real : Realizes u5 heap vals :=
      realizes_of_memory (rrz_realizes_of_setMem_euScr (s := u4.setReg .x31 baseAddr) (v := 0#64) ES_K2 hsp (by decide) (realizes_of_memory
        (rrz_realizes_of_setMem_euScr (s := u3.setReg .x31 baseAddr) (v := BitVec.ofNat 64 g_val) ES_GVAL hsp (by decide) (realizes_of_memory
          (rrz_realizes_of_setMem_euScr (s := u2.setReg .x31 baseAddr) (v := BitVec.ofNat 64 k_lim) ES_KLIM hsp (by decide) (realizes_of_memory
            (rrz_realizes_of_setMem_euScr (s := u1.setReg .x31 baseAddr) (v := BitVec.ofNat 64 row) ES_ROW hsp (by decide) (realizes_of_memory
              (rrz_realizes_of_setMem_euScr (s := (s.setPC (pcAt 5428)).setReg .x31 baseAddr) (v := retPC) ES_RA1 hsp (by decide) (realizes_of_memory hreal (by simp only [mem_setPC, mem_setReg_eq])))
              (by simp only [u1, mem_setPC, mem_setReg_eq])))
            (by simp only [u2, mem_setPC, mem_setReg_eq])))
          (by simp only [u3, mem_setPC, mem_setReg_eq])))
        (by simp only [u4, mem_setPC, mem_setReg_eq]))) (by simp only [u5, mem_setPC])
    have hu5_ctrl : ControlFrame s u5 heap := fun slot hsl => by
      simp only [u5, u4, u3, u2, u1, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
        getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
        getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
        getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
        getMem_setPC, getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
        getMem_setPC]
    have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by simp only [u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]
    have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]
    have hu5_30 : u5.getReg .x30 = s.getReg .x30 := by simp only [u5, u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hne_ctrl_es : ∀ sl es, sl < 32 → es ≤ 200 → sl * 8 ≠ W6_EU_SCR + es := fun sl es hsl _ => by
      have := w6_eu_scr_val; omega
    -- Stage basis (5448..5485)
    obtain ⟨uSb, stSb, cySb, cSb, huSb_pc, huSb_real, huSb_ctrl, huSb_reg, huSb_w6, hstSb, hcySb⟩ :=
      rrz_sb_loop_at hs hkp hp row n 0 hrow hn (Nat.zero_le n) u5 vals rfl hu5_28 hu5_29 hu5_real
        ((hu5_w6 (CTRL_N * 8) (by decide) (hne_ctrl_es CTRL_N ES_RA1 (by decide) (by decide))
          (hne_ctrl_es CTRL_N ES_ROW (by decide) (by decide)) (hne_ctrl_es CTRL_N ES_KLIM (by decide) (by decide))
          (hne_ctrl_es CTRL_N ES_GVAL (by decide) (by decide)) (hne_ctrl_es CTRL_N ES_K2 (by decide) (by decide))).trans hctrlN)
        hu5_es.2.1 hu5_es.2.2.2.2
    have huSb_28 : uSb.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (huSb_reg .x28 (Or.inl rfl)).trans hu5_28
    have huSb_29 : uSb.getReg .x29 = BitVec.ofNat 64 heap := (huSb_reg .x29 (Or.inr (Or.inl rfl))).trans hu5_29
    have huSb_30 : uSb.getReg .x30 = s.getReg .x30 := (huSb_reg .x30 (Or.inr (Or.inr rfl))).trans hu5_30
    -- 5485..5488: sd_es x0, ES_K2
    have cK0 := w6_eu_sd_es hs hkp hp 5485 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5485 838 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5486 839 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5487 840 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5488 841 rfl (by decide) _ rfl)
      uSb huSb_pc huSb_28 0#64 (getReg_x0 _)
    let uSb1 := ((uSb.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) 0#64).setPC (pcAt 5489)
    have huSb1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uSb1.getMem (w6Addr heap off) = u5.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uSb1, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
      exact huSb_w6 off hoff hne
    -- Stage nu (5489..5530)
    obtain ⟨uSn, stSn, cySn, cSn, huSn_pc, huSn_real, huSn_ctrl, huSn_reg, huSn_w6, hstSn, hcySn⟩ :=
      rrz_sn_loop_at hs hkp hp row k_lim 0 (by omega) hk (Nat.zero_le k_lim) uSb1 _ rfl
        (by simp only [uSb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSb_28, heap])
        (by simp only [uSb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSb_29, heap])
        (realizes_of_memory (rrz_realizes_of_setMem_euScr (s := uSb.setReg .x31 baseAddr) (v := 0#64) ES_K2 hsp (by decide) (realizes_of_memory huSb_real (by simp only [mem_setReg_eq]))) (by simp only [uSb1, mem_setPC, heap]))
        ((huSb1_w6 (W6_EU_SCR + ES_ROW) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_K2; omega)).trans hu5_es.2.1)
        ((huSb1_w6 (W6_EU_SCR + ES_KLIM) (rrz_eu_scr_ok (by decide)) (by unfold ES_KLIM ES_K2; omega)).trans hu5_es.2.2.1)
        (by simp only [uSb1, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
    have huSn_28 : uSn.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (huSn_reg .x28 (Or.inl rfl)).trans (by simp only [uSb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSb_28])
    have huSn_29 : uSn.getReg .x29 = BitVec.ofNat 64 heap :=
      (huSn_reg .x29 (Or.inr (Or.inl rfl))).trans (by simp only [uSb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSb_29])
    have huSn_30 : uSn.getReg .x30 = s.getReg .x30 :=
      (huSn_reg .x30 (Or.inr (Or.inr rfl))).trans (by simp only [uSb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSb_30])
    have huSn_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uSn.getMem (w6Addr heap off) = u5.getMem (w6Addr heap off) := fun off hoff hne =>
      (huSn_w6 off hoff hne).trans (huSb1_w6 off hoff hne)
    have huSn_real' : Realizes uSn heap (rrzStagedHeap vals row n k_lim) := by
      convert huSn_real using 1
      funext cell; cases cell with
      | mk kd idx => cases kd <;> simp only [rrzStagedHeap, CellStaging64.nu, Nat.zero_le, true_and]
    -- 5530..5538: ES_J := k_lim - 1
    have cKl := w6_eu_ld_es hs hkp hp 5530 ES_KLIM .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5530 883 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5531 884 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5532 885 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5533 886 rfl (by decide) _ rfl)
      uSn huSn_pc huSn_28 (BitVec.ofNat 64 k_lim)
      ((huSn_w6 (W6_EU_SCR + ES_KLIM) (rrz_eu_scr_ok (by decide)) (by unfold ES_KLIM ES_K2; omega)).trans hu5_es.2.2.1)
    let uSn1 := (uSn.setReg .x2 (BitVec.ofNat 64 k_lim)).setPC (pcAt 5534)
    have cSub1 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (w6_code_euclid128_at cfg 5534 887 rfl (by decide) _ rfl) uSn1 rfl
      (val := BitVec.ofInt 64 ((k_lim : Int) - 1))
      (by simp only [uSn1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_sub1_bv (by omega))
    let uSn2 := (uSn1.setReg .x2 (BitVec.ofInt 64 ((k_lim : Int) - 1))).setPC (pcAt 5535)
    have cSdJ := w6_eu_sd_es hs hkp hp 5535 ES_J .x2 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5535 888 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5536 889 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5537 890 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5538 891 rfl (by decide) _ rfl)
      uSn2 rfl (by simp only [uSn2, uSn1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSn_28, heap])
      (BitVec.ofInt 64 ((k_lim : Int) - 1)) (by simp only [uSn2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let uJ0 := ((uSn2.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_J) (BitVec.ofInt 64 ((k_lim : Int) - 1))).setPC (pcAt 5539)
    have huJ0_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_J → off ≠ W6_EU_SCR + ES_K2 →
        uJ0.getMem (w6Addr heap off) = u5.getMem (w6Addr heap off) := fun off hoff hJ hK => by
      simp only [uJ0, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hJ), getMem_setReg]
      simp only [uSn2, uSn1, getMem_setPC, getMem_setReg]; exact huSn_w6 off hoff hK
    have huJ0_z : ∀ idx < 160, readEuZ128 uJ0 heap idx = readEuZ128 s heap idx := fun idx hidx => by
      have hne : ∀ es, es ≤ 200 → ∀ w < 2, W6_EUCLID_OFF + idx * 16 + w * 8 ≠ W6_EU_SCR + es := fun es _ w hw => by
        have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; omega
      unfold readEuZ128 w6EuZAddr
      rw [huJ0_w6 _ (rrz_eu_z_ok hidx (by decide)).1 (hne ES_J (by decide) 1 (by decide)) (hne ES_K2 (by decide) 1 (by decide)),
        huJ0_w6 _ (rrz_eu_z_ok hidx (by decide)).1 (hne ES_J (by decide) 0 (by decide)) (hne ES_K2 (by decide) 0 (by decide)),
        hu5_w6 _ (rrz_eu_z_ok hidx (by decide)).1 (hne ES_RA1 (by decide) 1 (by decide)) (hne ES_ROW (by decide) 1 (by decide))
          (hne ES_KLIM (by decide) 1 (by decide)) (hne ES_GVAL (by decide) 1 (by decide)) (hne ES_K2 (by decide) 1 (by decide)),
        hu5_w6 _ (rrz_eu_z_ok hidx (by decide)).1 (hne ES_RA1 (by decide) 0 (by decide)) (hne ES_ROW (by decide) 0 (by decide))
          (hne ES_KLIM (by decide) 0 (by decide)) (hne ES_GVAL (by decide) 0 (by decide)) (hne ES_K2 (by decide) 0 (by decide))]
    have hloop_uJ0 := rrzLoopState_congr_z (n := n) (pos := pos) (g_val := g_val) (cnt := k_lim)
      (h := rrzStagedHeap vals row n k_lim) huJ0_z
    -- Backward reduction loop (5539..5978)
    obtain ⟨uJL, stJL, cyJL, vJL, cJL, huJL_pc, huJL_real, hvJL_eq0, huJL_ctrl, huJL_reg, huJL_z0, huJL_w6, hstJL, hcyJL⟩ :=
      rrz_j_loop_at hs hkp hp n pos g_val k_lim hn hpos hg_lt (by omega) uJ0 (rrzStagedHeap vals row n k_lim) rfl
        (by simp only [uJ0, uSn2, uSn1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSn_28, heap])
        (by simp only [uJ0, uSn2, uSn1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSn_29, heap])
        (realizes_of_memory (rrz_realizes_of_setMem_euScr (s := uSn2.setReg .x31 baseAddr) (v := BitVec.ofInt 64 ((k_lim : Int) - 1)) ES_J hsp (by decide)
          (realizes_of_memory huSn_real' (by simp only [uSn2, uSn1, mem_setPC, mem_setReg_eq]))) (by simp only [uJ0, mem_setPC, heap]))
        ((huJ0_w6 (CTRL_N * 8) (by decide) (hne_ctrl_es CTRL_N ES_J (by decide) (by decide)) (hne_ctrl_es CTRL_N ES_K2 (by decide) (by decide))).trans
          ((hu5_w6 _ (by decide) (hne_ctrl_es CTRL_N ES_RA1 (by decide) (by decide)) (hne_ctrl_es CTRL_N ES_ROW (by decide) (by decide))
            (hne_ctrl_es CTRL_N ES_KLIM (by decide) (by decide)) (hne_ctrl_es CTRL_N ES_GVAL (by decide) (by decide))
            (hne_ctrl_es CTRL_N ES_K2 (by decide) (by decide))).trans hctrlN))
        ((huJ0_w6 (CTRL_CUR_POS * 8) (by decide) (hne_ctrl_es CTRL_CUR_POS ES_J (by decide) (by decide)) (hne_ctrl_es CTRL_CUR_POS ES_K2 (by decide) (by decide))).trans
          ((hu5_w6 _ (by decide) (hne_ctrl_es CTRL_CUR_POS ES_RA1 (by decide) (by decide)) (hne_ctrl_es CTRL_CUR_POS ES_ROW (by decide) (by decide))
            (hne_ctrl_es CTRL_CUR_POS ES_KLIM (by decide) (by decide)) (hne_ctrl_es CTRL_CUR_POS ES_GVAL (by decide) (by decide))
            (hne_ctrl_es CTRL_CUR_POS ES_K2 (by decide) (by decide))).trans hPos))
        ((huJ0_w6 (W6_EU_SCR + ES_GVAL) (rrz_eu_scr_ok (by decide)) (by unfold ES_GVAL ES_J; omega) (by unfold ES_GVAL ES_K2; omega)).trans hu5_es.2.2.2.1)
        (by simp only [uJ0, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
        (rrzLoopSafe_congr_z (fun idx hidx => (huJ0_z idx hidx).symm) hSafe)
    have hvJL_eq : RrzHeapEq vJL res.1 := fun cell hw hq => (hvJL_eq0 cell hw hq).trans (congrArg (fun f => f cell) hloop_uJ0.1)
    have huJL_z : ∀ idx < 160, readEuZ128 uJL heap idx = res.2 idx := fun idx hidx => (huJL_z0 idx hidx).trans (hloop_uJ0.2 idx hidx)
    have huJL_28 : uJL.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (huJL_reg .x28 (Or.inl rfl)).trans (by simp only [uJ0, uSn2, uSn1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSn_28])
    have huJL_29 : uJL.getReg .x29 = BitVec.ofNat 64 heap :=
      (huJL_reg .x29 (Or.inr (Or.inl rfl))).trans (by simp only [uJ0, uSn2, uSn1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSn_29])
    have huJL_30 : uJL.getReg .x30 = s.getReg .x30 :=
      (huJL_reg .x30 (Or.inr (Or.inr rfl))).trans (by simp only [uJ0, uSn2, uSn1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huSn_30])
    have huJL_w6_5 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_J → off ≠ W6_EU_SCR + ES_K2 →
        (off < W6_EUCLID_OFF ∨ W6_EUCLID_OFF + 160 * 16 ≤ off) →
        uJL.getMem (w6Addr heap off) = u5.getMem (w6Addr heap off) := fun off hoff hJ hK hout =>
      (huJL_w6 off hoff hJ hK hout).trans (huJ0_w6 off hoff hJ hK)
    -- 5978..5981: sd_es x0, ES_K2
    have cK1 := w6_eu_sd_es hs hkp hp 5978 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 5978 1331 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5979 1332 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 5980 1333 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 5981 1334 rfl (by decide) _ rfl)
      uJL huJL_pc huJL_28 0#64 (getReg_x0 _)
    let uJL1 := ((uJL.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) 0#64).setPC (pcAt 5982)
    have huJL1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uJL1.getMem (w6Addr heap off) = uJL.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uJL1, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
    have hscr_out : ∀ es, W6_EUCLID_OFF + 160 * 16 ≤ W6_EU_SCR + es := fun _ => by
      have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; omega
    -- Commit basis (5982..6019)
    obtain ⟨uCb, stCb, cyCb, cCb, huCb_pc, huCb_real, huCb_ctrl, huCb_reg, huCb_w6, hstCb, hcyCb⟩ :=
      rrz_cb_loop_at hs hkp hp row n 0 hrow hn (Nat.zero_le n) uJL1 vJL rfl
        (by simp only [uJL1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huJL_28, heap])
        (by simp only [uJL1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huJL_29, heap])
        (realizes_of_memory (rrz_realizes_of_setMem_euScr (s := uJL.setReg .x31 baseAddr) (v := 0#64) ES_K2 hsp (by decide) (realizes_of_memory huJL_real (by simp only [mem_setReg_eq]))) (by simp only [uJL1, mem_setPC, heap]))
        ((huJL1_w6 (CTRL_N * 8) (by decide) (hne_ctrl_es CTRL_N ES_K2 (by decide) (by decide))).trans
          ((huJL_w6_5 _ (by decide) (hne_ctrl_es CTRL_N ES_J (by decide) (by decide)) (hne_ctrl_es CTRL_N ES_K2 (by decide) (by decide)) (Or.inl (by have : W6_EUCLID_OFF = 434456 := rfl; unfold CTRL_N; omega))).trans
            ((hu5_w6 _ (by decide) (hne_ctrl_es CTRL_N ES_RA1 (by decide) (by decide)) (hne_ctrl_es CTRL_N ES_ROW (by decide) (by decide))
              (hne_ctrl_es CTRL_N ES_KLIM (by decide) (by decide)) (hne_ctrl_es CTRL_N ES_GVAL (by decide) (by decide))
              (hne_ctrl_es CTRL_N ES_K2 (by decide) (by decide))).trans hctrlN)))
        ((huJL1_w6 (W6_EU_SCR + ES_ROW) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_K2; omega)).trans
          ((huJL_w6_5 _ (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_J; omega) (by unfold ES_ROW ES_K2; omega) (Or.inr (hscr_out ES_ROW))).trans hu5_es.2.1))
        (by simp only [uJL1, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
        (fun idx _ hi => by rw [hvJL_eq (CellStaging64.activeBasis idx) (by simp [CellStaging64.activeBasis]) (by simp [CellStaging64.activeBasis])]; exact hFinB idx hi)
    have huCb_28 : uCb.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (huCb_reg .x28 (Or.inl rfl)).trans (by simp only [uJL1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huJL_28])
    have huCb_29 : uCb.getReg .x29 = BitVec.ofNat 64 heap :=
      (huCb_reg .x29 (Or.inr (Or.inl rfl))).trans (by simp only [uJL1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huJL_29])
    have huCb_30 : uCb.getReg .x30 = s.getReg .x30 :=
      (huCb_reg .x30 (Or.inr (Or.inr rfl))).trans (by simp only [uJL1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huJL_30])
    -- 6019..6022: sd_es x0, ES_K2
    have cK2 := w6_eu_sd_es hs hkp hp 6019 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6019 1372 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6020 1373 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6021 1374 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6022 1375 rfl (by decide) _ rfl)
      uCb huCb_pc huCb_28 0#64 (getReg_x0 _)
    let uCb1 := ((uCb.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) 0#64).setPC (pcAt 6023)
    have huCb1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uCb1.getMem (w6Addr heap off) = uJL.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uCb1, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
      exact (huCb_w6 off hoff hne).trans (huJL1_w6 off hoff hne)
    -- Commit nu (6023..6064)
    obtain ⟨uCn, stCn, cyCn, cCn, huCn_pc, huCn_real, huCn_ctrl, huCn_reg, huCn_w6, hstCn, hcyCn⟩ :=
      rrz_cn_loop_at hs hkp hp row k_lim 0 (by omega) hk (Nat.zero_le k_lim) uCb1 _ rfl
        (by simp only [uCb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huCb_28, heap])
        (by simp only [uCb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huCb_29, heap])
        (realizes_of_memory (rrz_realizes_of_setMem_euScr (s := uCb.setReg .x31 baseAddr) (v := 0#64) ES_K2 hsp (by decide) (realizes_of_memory huCb_real (by simp only [mem_setReg_eq]))) (by simp only [uCb1, mem_setPC, heap]))
        ((huCb1_w6 (W6_EU_SCR + ES_ROW) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_K2; omega)).trans
          ((huJL_w6_5 _ (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_J; omega) (by unfold ES_ROW ES_K2; omega) (Or.inr (hscr_out ES_ROW))).trans hu5_es.2.1))
        ((huCb1_w6 (W6_EU_SCR + ES_KLIM) (rrz_eu_scr_ok (by decide)) (by unfold ES_KLIM ES_K2; omega)).trans
          ((huJL_w6_5 _ (rrz_eu_scr_ok (by decide)) (by unfold ES_KLIM ES_J; omega) (by unfold ES_KLIM ES_K2; omega) (Or.inr (hscr_out ES_KLIM))).trans hu5_es.2.2.1))
        (by simp only [uCb1, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
        (fun idx _ hi => by rw [hvJL_eq (CellStaging64.activeNu idx) (by simp [CellStaging64.activeNu]) (by simp [CellStaging64.activeNu])]; exact hFinN idx hi)
    have huCn_28 : uCn.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (huCn_reg .x28 (Or.inl rfl)).trans (by simp only [uCb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huCb_28])
    have huCn_29 : uCn.getReg .x29 = BitVec.ofNat 64 heap :=
      (huCn_reg .x29 (Or.inr (Or.inl rfl))).trans (by simp only [uCb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huCb_29])
    have huCn_30 : uCn.getReg .x30 = s.getReg .x30 :=
      (huCn_reg .x30 (Or.inr (Or.inr rfl))).trans (by simp only [uCb1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, huCb_30])
    have huCn_w6_JL : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uCn.getMem (w6Addr heap off) = uJL.getMem (w6Addr heap off) := fun off hoff hne =>
      (huCn_w6 off hoff hne).trans (huCb1_w6 off hoff hne)
    -- 6064..6068: ld_es x1, ES_RA1; JALR x0, x1, 0
    have cRa := w6_eu_ld_es hs hkp hp 6064 ES_RA1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (w6_code_euclid128_at cfg 6064 1417 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6065 1418 rfl (by decide) _ rfl)
      (w6_code_euclid128_at cfg 6066 1419 rfl (by decide) _ rfl) (w6_code_euclid128_at cfg 6067 1420 rfl (by decide) _ rfl)
      uCn huCn_pc huCn_28 retPC
      ((huCn_w6_JL (W6_EU_SCR + ES_RA1) (rrz_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_K2; omega)).trans
        ((huJL_w6_5 _ (rrz_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_J; omega) (by unfold ES_RA1 ES_K2; omega) (Or.inr (hscr_out ES_RA1))).trans hu5_es.1))
    let uRet0 := (uCn.setReg .x1 retPC).setPC (pcAt 6068)
    have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
      (w6_code_euclid128_at cfg 6068 1421 rfl (by decide) _ rfl) uRet0 rfl
      (by simp only [uRet0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) hret_even
    let uFin := uRet0.setPC retPC
    -- Show rrzLoopState preserves basis, nu, determinant, constant!
    have hloop_pres : ∀ (m : Nat) (h : Heap) (z : Nat → Int) (cell : Cell),
        (cell.kind = .basis ∨ cell.kind = .nu ∨ cell.kind = .determinant ∨ cell.kind = .constant) →
        (rrzLoopState n pos g_val m (h, z)).1 cell = h cell := by
      intro m; induction m with
      | zero => intro _ _ _ _; rfl
      | succ m' ihm =>
        intro h z cell hkd
        simp only [rrzLoopState]
        rw [ihm _ _ cell hkd]; unfold rrzStepHeap
        split_ifs
        · rfl
        · cases cell with
          | mk kd idx =>
            rcases hkd with rfl | rfl | rfl | rfl <;>
              simp only [CellHeap64.assign, CellStaging64.activeNu, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, rrzUpdNuFrom, rrzUpdBasisFrom]
    refine ⟨uFin, _, _, _,
      (((((((((((((cB0.trans cS1).trans cS2).trans cS3).trans cS4).trans cS5).trans cSb).trans cK0).trans cSn).trans
        ((cKl.trans cSub1).trans cSdJ)).trans cJL).trans (cK1.trans cCb)).trans (cK2.trans cCn)).trans (cRa.trans cRet)),
      rfl, realizes_of_memory huCn_real (by simp only [uFin, uRet0, mem_setPC, mem_setReg_eq]),
      fun r c hr hc => by
        have hdiv : (1024 * r + c) / 1024 = r := by omega
        have hmod : (1024 * r + c) % 1024 = c := by omega
        simp only [CellStaging64.basis, hdiv, hmod, Nat.zero_le, true_and]
        split_ifs with h1
        · exact hvJL_eq (CellStaging64.activeBasis c) (by simp [CellStaging64.activeBasis]) (by simp [CellStaging64.activeBasis])
        · rw [hvJL_eq ⟨.basis, 1024 * r + c⟩ (by simp) (by simp),
            hloop_pres k_lim _ _ ⟨.basis, 1024 * r + c⟩ (Or.inl rfl)]; rfl,
      fun r c hr hc => by
        have hdiv : (1024 * r + c) / 1024 = r := by omega
        have hmod : (1024 * r + c) % 1024 = c := by omega
        simp only [CellStaging64.nu, hdiv, hmod, Nat.zero_le, true_and]
        split_ifs with h1
        · exact hvJL_eq (CellStaging64.activeNu c) (by simp [CellStaging64.activeNu]) (by simp [CellStaging64.activeNu])
        · rw [hvJL_eq ⟨.nu, 1024 * r + c⟩ (by simp) (by simp),
            hloop_pres k_lim _ _ ⟨.nu, 1024 * r + c⟩ (Or.inr (Or.inl rfl))]; rfl,
      fun idx => by
        simp only [CellReduction64.determinant]
        rw [hvJL_eq ⟨.determinant, idx⟩ (by simp) (by simp),
          hloop_pres k_lim _ _ ⟨.determinant, idx⟩ (Or.inr (Or.inr (Or.inl rfl)))]; rfl,
      fun idx => by
        rw [hvJL_eq ⟨.constant, idx⟩ (by simp) (by simp),
          hloop_pres k_lim _ _ ⟨.constant, idx⟩ (Or.inr (Or.inr (Or.inr rfl)))]; rfl,
      fun slot hsl => by
        simp only [uFin, uRet0, getMem_setPC, getMem_setReg]
        rw [huCn_ctrl slot hsl]
        simp only [uCb1, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
          huCb_ctrl slot hsl]
        simp only [uJL1, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
          huJL_ctrl slot hsl]
        simp only [uJ0, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg]
        simp only [uSn2, uSn1, getMem_setPC, getMem_setReg]
        rw [huSn_ctrl slot hsl]
        simp only [uSb1, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg,
          huSb_ctrl slot hsl, hu5_ctrl slot hsl],
      fun r hr => by
        rcases hr with rfl|rfl|rfl <;> simp only [uFin, uRet0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · exact huCn_28.trans hx28.symm
        · exact huCn_29.trans hx29.symm
        · exact huCn_30,
      fun idx hidx => by
        have hne0 : W6_EUCLID_OFF + idx * 16 + 0 * 8 ≠ W6_EU_SCR + ES_K2 := by
          have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; unfold ES_K2; omega
        have hne1 : W6_EUCLID_OFF + idx * 16 + 1 * 8 ≠ W6_EU_SCR + ES_K2 := by
          have : W6_EU_SCR = W6_EUCLID_OFF + 160 * 16 := rfl; unfold ES_K2; omega
        unfold readEuZ128 w6EuZAddr
        simp only [uFin, uRet0, getMem_setPC, getMem_setReg]
        rw [huCn_w6_JL _ (rrz_eu_z_ok hidx (by decide)).1 hne1, huCn_w6_JL _ (rrz_eu_z_ok hidx (by decide)).1 hne0]
        exact huJL_z idx hidx,
      fun off hoff h1 h2 h3 h4 h5 h6 hout => by
        simp only [uFin, uRet0, getMem_setPC, getMem_setReg]
        exact (huCn_w6_JL off hoff h6).trans ((huJL_w6_5 off hoff h5 h6 hout).trans (hu5_w6 off hoff h1 h2 h3 h4 h6)),
      by omega, by omega⟩

#print axioms w6_reduce_row_with_z_at

end HermiteSVP.W6.ExecEuclid
