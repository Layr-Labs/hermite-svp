import Submission.W6.W6CoroutineA1
import Submission.W6.W6ExecEuclid

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.CoroutineA

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellReduction64 LLLBounds
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Chernoff
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell
open HermiteSVP.W6.ExecPrep HermiteSVP.W6.ExecEnum
open HermiteSVP.W6.ExecEuclid hiding w6BestXAddr readBestX128
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.BlockMath

theorem ca_bestx_addr_eq (heap idx w : Nat) : euBestXAddr heap idx w = w6BestXAddr heap idx w := by
  unfold euBestXAddr w6BestXAddr w6Addr; congr 1; omega

theorem ca_readBestX_eq (s : State) (heap idx : Nat) :
    euReadBestX128 s heap idx = readBestX128 s heap idx := by
  unfold euReadBestX128 readBestX128; rw [ca_bestx_addr_eq, ca_bestx_addr_eq]

private theorem ca_toInt_one : (1#64).toInt = 1 := by
  rw [BitVec.toInt_eq_toNat_cond]; norm_num

private theorem ca_toInt_m56 : (signExtend12 (BitVec.ofNat 12 4040)).toInt = -56 := by
  unfold signExtend12
  rw [BitVec.toInt_signExtend_of_le (by decide : 12 ≤ 64), BitVec.toInt_eq_toNat_cond]
  norm_num

private theorem ca_bge_slt_false {x : Word} {e : Int} (he : x.toInt = e) (h1 : 1 ≤ e) :
    x.slt 1#64 = false := by
  rw [BitVec.slt, he, ca_toInt_one]; exact decide_eq_false (not_lt.mpr h1)

private theorem ca_bge_slt_true {x : Word} {e : Int} (he : x.toInt = e) (h0 : e ≤ 0) :
    x.slt 1#64 = true := by
  rw [BitVec.slt, he, ca_toInt_one]; exact decide_eq_true (Int.lt_of_le_of_lt h0 zero_lt_one)

private theorem ca_blt_m56_false {x : Word} {e : Int} (he : x.toInt = e) (hlo : -25 ≤ e) :
    x.slt (signExtend12 (BitVec.ofNat 12 4040)) = false := by
  rw [BitVec.slt, he, ca_toInt_m56]; exact decide_eq_false (by omega)

private theorem ca_sh_lt64 (w : Word) (hlo : -25 ≤ unpackB56Exp w) (hhi : unpackB56Exp w ≤ 0) :
    (0#64 - ((w &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968))).toNat < 64 := by
  set eWord : Word := (w &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968)
  have he_int : eWord.toInt = unpackB56Exp w := rfl
  have htoInt : (0#64 - eWord).toInt = -unpackB56Exp w := by
    rw [BitVec.toInt_sub, BitVec.toInt_zero, he_int, zero_sub,
      Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  have hlt := (0#64 - eWord).isLt
  split_ifs at htoInt <;> omega

private theorem ca_bn_add_tol_lt {s_eff bestNorm : Nat} (isTop : Bool)
    (h : bestNorm ≤ enumBestInit s_eff) :
    bestNorm + enumTolNat isTop s_eff < 2 ^ 64 := by
  have hle := h.trans (enumBestInit_le_2p56_p49 s_eff)
  unfold enumTolNat; split_ifs <;> omega

private theorem ca_cyc_ins1 {s_eff stTr stI : Nat}
    (hs : s_eff ≤ 175) (h1 : stTr ≤ 9 * (s_eff - 1) + 1) (h2 : stI ≤ W6_C_EUCLID + 20) :
    1 + 4 + stTr + 3 + 1 + 3 + 1 + stI ≤ W6_C_EUCLID + 2000 := by omega

private theorem ca_cyc_skip2 {s_eff stTr stT : Nat}
    (hs : s_eff ≤ 175) (h1 : stTr ≤ 9 * (s_eff - 1) + 1) (ht : stT ≤ 12) :
    1 + 4 + stTr + 3 + 1 + 3 + 1 + 1 + 1 + 4 + 1 + stT + 1 + 9 ≤ W6_C_EUCLID + 2000 := by
  unfold W6_C_EUCLID; omega

private theorem ca_cyc_ins2 {s_eff stTr stT stI : Nat}
    (hs : s_eff ≤ 175) (h1 : stTr ≤ 9 * (s_eff - 1) + 1) (ht : stT ≤ 12) (h2 : stI ≤ W6_C_EUCLID + 20) :
    1 + 4 + stTr + 3 + 1 + 3 + 1 + 1 + 1 + 4 + 1 + stT + 1 + stI ≤ W6_C_EUCLID + 2000 := by omega

/-- Wave-14 T1 Site-2 2-tier tolerance stub (`6533..6535`, calling `LBL_w8_stub_tol = 6553..6572`, `≤ 12` steps/cycles):
adds `enumTolNat isTop s_eff` (`2^36` INNER, `70 * 2^40` TOP `s_eff ≤ 172`, `2^49` TOP `s_eff ≥ 173`) to `x4`
while preserving `mem`, `x6`, `x28`, `x29`, `x30`! -/
private theorem w6_sb_add_tol_at {maxDim S a b p k bestNorm s_eff : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hs175 : s_eff ≤ 175) (isTop : Bool) (s : State) (hpc : s.pc = pcAt 6533)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 bestNorm)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (htop : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_IS_TOP) = if isTop then 1#64 else 0#64)
    (hseff : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff) :
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 6536 ∧
      t.mem = s.mem ∧
      t.getReg .x4 = BitVec.ofNat 64 (bestNorm + enumTolNat isTop s_eff) ∧
      (∀ r, r = .x6 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      st ≤ 12 ∧ cy ≤ 12 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have c0 := w6_step_addi (regions := regs) (by decide) .x7 .x0 _
    (w6_code_solveBlock_p4_at cfg 6533 243 rfl (by decide) _ rfl) s hpc
    (val := 1#64) (by rw [getReg_x0, BitVec.zero_add]; decide)
  let u1 := (s.setReg .x7 1#64).setPC (pcAt 6534)
  have c1 := w6_step_jal_x2 (regions := regs) (target := 6553) (by decide) (BitVec.ofNat 21 76)
    (w6_code_solveBlock_p4_at cfg 6534 244 rfl (by decide) _ rfl) u1 rfl (by decide)
  let u2 := (u1.setReg .x2 (pcAt 6535)).setPC (pcAt 6553)
  have c2 := w6_step_ld (regions := regs) (by decide) .x5 .x28 _
    (w6_code_w8Stubs_at cfg 6553 6 rfl (by decide) _ rfl) u2 rfl
    (addr := w6CtrlAddr heap CTRL_CUR_IS_TOP) (val := if isTop then 1#64 else 0#64)
    (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]
        exact w6_ctrl_addr_eq heap CTRL_CUR_IS_TOP (by decide))
    (hs.w6_rw hkp hp (off := CTRL_CUR_IS_TOP * 8) (by decide) (by decide))
    (by simp only [u2, u1, getMem_setPC, getMem_setReg]; exact htop)
  let u3 := (u2.setReg .x5 (if isTop then 1#64 else 0#64)).setPC (pcAt 6554)
  have hu3_keep : ∀ r, r = .x4 ∨ r = .x6 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u3.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl|rfl|rfl <;>
      simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu3_2 : u3.getReg .x2 = pcAt 6535 := by
    simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu3_7 : u3.getReg .x7 = 1#64 := by
    simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu3_mem : u3.mem = s.mem := by simp only [u3, u2, u1, mem_setPC, mem_setReg_eq]
  have hstub : ∃ u5 stS cyS,
      Cps (w6Image cfg) regs u3 u5 stS cyS ∧
      u5.pc = pcAt 6535 ∧ u5.mem = s.mem ∧
      u5.getReg .x7 = BitVec.ofNat 64 (enumTolNat isTop s_eff) ∧
      (∀ r, r = .x4 ∨ r = .x6 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u5.getReg r = s.getReg r) ∧
      stS ≤ 8 ∧ cyS ≤ 8 := by
    cases isTop with
    | true =>
      have cBr := w6_step_beq_ne (regions := regs) (by decide) .x5 .x0 _
        (w6_code_w8Stubs_at cfg 6554 7 rfl (by decide) _ rfl) u3 rfl
        (by simp only [u3, ↓reduceIte, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq]; decide)
      let u4 := u3.setPC (pcAt 6555)
      have cJ := w6_step_jal_x0 (regions := regs) (target := 6565) (by decide) (BitVec.ofNat 21 40)
        (w6_code_w8Stubs_at cfg 6555 8 rfl (by decide) _ rfl) u4 rfl (by decide)
      let u4a := u4.setPC (pcAt 6565)
      have cLdS := w6_step_ld (regions := regs) (by decide) .x5 .x28 _
        (w6_code_w8Stubs_at cfg 6565 18 rfl (by decide) _ rfl) u4a rfl
        (addr := w6CtrlAddr heap CTRL_S_EFF) (val := BitVec.ofNat 64 s_eff)
        (by simp only [u4a, u4, getReg_setPC]; rw [hu3_keep .x28 (by simp), hx28]
            exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
        (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide))
        (by simp only [u4a, u4, getMem_setPC]; rw [enum_getMem_of_mem_eq hu3_mem]; exact hseff)
      let u4b := (u4a.setReg .x5 (BitVec.ofNat 64 s_eff)).setPC (pcAt 6566)
      have c173 := w6_step_addi (regions := regs) (by decide) .x3 .x0 _
        (w6_code_w8Stubs_at cfg 6566 19 rfl (by decide) _ rfl) u4b rfl
        (val := BitVec.ofNat 64 173) (by rw [getReg_x0, BitVec.zero_add]; decide)
      let u4c := (u4b.setReg .x3 (BitVec.ofNat 64 173)).setPC (pcAt 6567)
      have hu4c_keep : ∀ r, r = .x4 ∨ r = .x6 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u4c.getReg r = s.getReg r := fun r hr => by
        have hr3 : r ≠ .x3 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
        have hr5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
        simp only [u4c, u4b, u4a, u4, getReg_setPC, getReg_setReg_ne _ _ _ hr3.symm, getReg_setReg_ne _ _ _ hr5.symm]
        exact hu3_keep r hr
      have hu4c_2 : u4c.getReg .x2 = pcAt 6535 := by
        simp only [u4c, u4b, u4a, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_2]
      have hu4c_7 : u4c.getReg .x7 = 1#64 := by
        simp only [u4c, u4b, u4a, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_7]
      have hu4c_mem : u4c.mem = s.mem := by simp only [u4c, u4b, u4a, u4, mem_setPC, mem_setReg_eq, hu3_mem]
      have hslt_173 : (BitVec.ofNat 64 s_eff).slt (BitVec.ofNat 64 173) = decide (s_eff < 173) :=
        ca_slt_small (by omega) (by decide)
      by_cases h172 : s_eff ≤ 172
      · have cBlt := w6_step_blt_lt (regions := regs) (target := 6570) (by decide) .x5 .x3 _
          (w6_code_w8Stubs_at cfg 6567 20 rfl (by decide) _ rfl) u4c rfl
          (by simp only [u4c, u4b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hslt_173]
              exact decide_eq_true (by omega)) (by decide)
        let u4d := u4c.setPC (pcAt 6570)
        have cAdd70 := w6_step_addi (regions := regs) (by decide) .x7 .x0 _
          (w6_code_w8Stubs_at cfg 6570 23 rfl (by decide) _ rfl) u4d rfl
          (val := BitVec.ofNat 64 70) (by rw [getReg_x0, BitVec.zero_add]; decide)
        let u4e := (u4d.setReg .x7 (BitVec.ofNat 64 70)).setPC (pcAt 6571)
        have cSh := w6_step_slli (regions := regs) (by decide) .x7 .x7 _
          (w6_code_w8Stubs_at cfg 6571 24 rfl (by decide) _ rfl) u4e rfl
          (val := BitVec.ofNat 64 (70 * 2 ^ 40)) (by simp only [u4e, getReg_setPC, getReg_setReg_ite, ↓reduceIte]; decide)
        let u5 := (u4e.setReg .x7 (BitVec.ofNat 64 (70 * 2 ^ 40))).setPC (pcAt 6572)
        have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x2
          (w6_code_w8Stubs_at cfg 6572 25 rfl (by decide) _ rfl) u5 rfl
          (by simp only [u5, u4e, u4d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu4c_2]) (pcAt_even 6535)
        refine ⟨u5.setPC (pcAt 6535), _, _, ((((((cBr.trans cJ).trans cLdS).trans c173).trans cBlt).trans cAdd70).trans cSh).trans cRet, rfl,
          by simp only [u5, u4e, u4d, mem_setPC, mem_setReg_eq, hu4c_mem],
          by simp only [u5, enumTolNat, ↓reduceIte, h172, getReg_setPC, getReg_setReg_ite, reduceCtorEq],
          fun r hr => by
            have hr7 : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
            simp only [u5, u4e, u4d, getReg_setPC, getReg_setReg_ne _ _ _ hr7.symm]; exact hu4c_keep r hr,
          by omega, by omega⟩
      · have cBlt := w6_step_blt_ge (regions := regs) (by decide) .x5 .x3 _
          (w6_code_w8Stubs_at cfg 6567 20 rfl (by decide) _ rfl) u4c rfl
          (by simp only [u4c, u4b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hslt_173]
              exact decide_eq_false (by omega))
        let u4d := u4c.setPC (pcAt 6568)
        have cSh := w6_step_slli (regions := regs) (by decide) .x7 .x7 _
          (w6_code_w8Stubs_at cfg 6568 21 rfl (by decide) _ rfl) u4d rfl
          (val := BitVec.ofNat 64 (2 ^ 49)) (by rw [getReg_setPC, hu4c_7]; decide)
        let u5 := (u4d.setReg .x7 (BitVec.ofNat 64 (2 ^ 49))).setPC (pcAt 6569)
        have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x2
          (w6_code_w8Stubs_at cfg 6569 22 rfl (by decide) _ rfl) u5 rfl
          (by simp only [u5, u4d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu4c_2]) (pcAt_even 6535)
        refine ⟨u5.setPC (pcAt 6535), _, _, (((((cBr.trans cJ).trans cLdS).trans c173).trans cBlt).trans cSh).trans cRet, rfl,
          by simp only [u5, u4d, mem_setPC, mem_setReg_eq, hu4c_mem],
          by simp only [u5, enumTolNat, ↓reduceIte, h172, getReg_setPC, getReg_setReg_ite, reduceCtorEq],
          fun r hr => by
            have hr7 : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
            simp only [u5, u4d, getReg_setPC, getReg_setReg_ne _ _ _ hr7.symm]; exact hu4c_keep r hr,
          by omega, by omega⟩
    | false =>
      have cBr := w6_step_beq_eq (regions := regs) (target := 6557) (by decide) .x5 .x0 _
        (w6_code_w8Stubs_at cfg 6554 7 rfl (by decide) _ rfl) u3 rfl
        (by simp only [u3, Bool.false_eq_true, ↓reduceIte, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq]) (by decide)
      let u4 := u3.setPC (pcAt 6557)
      have cSh := w6_step_slli (regions := regs) (by decide) .x7 .x7 _
        (w6_code_w8Stubs_at cfg 6557 10 rfl (by decide) _ rfl) u4 rfl
        (val := BitVec.ofNat 64 (2 ^ 36)) (by rw [getReg_setPC, hu3_7]; decide)
      let u5 := (u4.setReg .x7 (BitVec.ofNat 64 (2 ^ 36))).setPC (pcAt 6558)
      have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x2
        (w6_code_w8Stubs_at cfg 6558 11 rfl (by decide) _ rfl) u5 rfl
        (by simp only [u5, u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_2]) (pcAt_even 6535)
      refine ⟨u5.setPC (pcAt 6535), _, _, (cBr.trans cSh).trans cRet, rfl,
        by simp only [u5, u4, mem_setPC, mem_setReg_eq, hu3_mem],
        by simp only [u5, enumTolNat, Bool.false_eq_true, ↓reduceIte, getReg_setPC, getReg_setReg_ite, reduceCtorEq],
        fun r hr => by
          have hr7 : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
          simp only [u5, u4, getReg_setPC, getReg_setReg_ne _ _ _ hr7.symm]; exact hu3_keep r hr,
        by omega, by omega⟩
  obtain ⟨u5, stS, cyS, cStub, hu5_pc, hu5_mem, hu5_7, hu5_keep, hstS, hcyS⟩ := hstub
  have cAdd := w6_step_add (regions := regs) (by decide) .x4 .x4 .x7
    (w6_code_solveBlock_p4_at cfg 6535 245 rfl (by decide) _ rfl) u5 hu5_pc
    (val := BitVec.ofNat 64 (bestNorm + enumTolNat isTop s_eff))
    (by rw [hu5_keep .x4 (Or.inl rfl), hx4, hu5_7, ← BitVec.ofNat_add])
  let t := (u5.setReg .x4 (BitVec.ofNat 64 (bestNorm + enumTolNat isTop s_eff))).setPC (pcAt 6536)
  exact ⟨t, _, _, (((c0.trans c1).trans c2).trans cStub).trans cAdd, rfl,
    by simp only [t, mem_setPC, mem_setReg_eq, hu5_mem],
    by simp only [t, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    fun r hr => by
      have hr4 : r ≠ .x4 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      simp only [t, getReg_setPC, getReg_setReg_ne _ _ _ hr4.symm]; exact hu5_keep r (Or.inr hr),
    by omega, by omega⟩

private theorem ca_decR_of_exp_ge1 {s_eff : Nat} {w : Word} {tVal b0Rp : ℝ}
    (hne : w ≠ 0#64) (hm : 2 ^ 63 ≤ ((w >>> 8) <<< 8).toNat) (he1 : 1 ≤ unpackB56Exp w)
    (htrue : tVal ≤ 1 + enumEllipSlack s_eff)
    (hhi : unpackB56Val w ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * b0Rp) :
    tVal < b0Rp := by
  have hsl : enumEllipSlack s_eff ≤ 7 * (2 : ℝ) ^ (-9 : Int) := by
    unfold enumEllipSlack; split_ifs <;> norm_num
  have hval_ge2 : (2 : ℝ) ≤ unpackB56Val w := by
    unfold unpackB56Val; rw [if_neg hne]
    have hmR : (2 : ℝ) ^ (63 : Int) ≤ (((w >>> 8) <<< 8).toNat : ℝ) := by
      have : ((2 ^ 63 : Nat) : ℝ) ≤ (((w >>> 8) <<< 8).toNat : ℝ) := by exact_mod_cast hm
      simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using this
    have hp : (2 : ℝ) ^ (-62 : Int) ≤ (2 : ℝ) ^ (unpackB56Exp w - 63) :=
      zpow_le_zpow_right₀ (by norm_num) (by linarith only [he1])
    have hmul := mul_le_mul hmR hp (by positivity) (by positivity)
    have h2 : (2 : ℝ) ^ (63 : Int) * (2 : ℝ) ^ (-62 : Int) = 2 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith only [hmul, h2]
  have hlt : (1 + 7 * (2 : ℝ) ^ (-9 : Int)) * (1 + (2 : ℝ) ^ (-54 : Int)) < 2 := by norm_num
  have h1p : (0 : ℝ) < 1 + (2 : ℝ) ^ (-54 : Int) := by positivity
  nlinarith only [htrue, hsl, hval_ge2, hhi, hlt, h1p]

private theorem ca_skip_ineq_of_le (isTop : Bool) (s_eff : Nat) {w b0Scaled : Word} {b0Rp : ℝ} {bestNorm : Nat}
    (hlo : (1 - (2 : ℝ) ^ (-54 : Int)) * b0Rp ≤ unpackB56Val w)
    (hsc1 : unpackB56Val w - (2 : ℝ) ^ (-56 : Int) ≤ (b0Scaled.toNat : ℝ) / (2 : ℝ) ^ (56 : Int))
    (hle : b0Scaled.toNat ≤ bestNorm + enumTolNat isTop s_eff) :
    (1 - (2 : ℝ) ^ (-54 : Int)) * b0Rp - (2 : ℝ) ^ (-56 : Int) ≤
      (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) +
      (if isTop then (if s_eff ≤ 172 then 70 * (2 : ℝ) ^ (-16 : Int) else (2 : ℝ) ^ (-7 : Int)) else (2 : ℝ) ^ (-20 : Int)) := by
  have h1 : (b0Scaled.toNat : ℝ) / (2 : ℝ) ^ (56 : Int) ≤
      (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) +
      (if isTop then (if s_eff ≤ 172 then 70 * (2 : ℝ) ^ (-16 : Int) else (2 : ℝ) ^ (-7 : Int)) else (2 : ℝ) ^ (-20 : Int)) := by
    cases isTop with
    | true =>
      by_cases h172 : s_eff ≤ 172
      · simp only [enumTolNat, ↓reduceIte, h172] at hle ⊢
        have hnat : (b0Scaled.toNat : ℝ) ≤ (bestNorm : ℝ) + ((70 * 2 ^ 40 : Nat) : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hle; simpa only [Nat.cast_add] using h
        have hdiv := div_le_div_of_nonneg_right hnat (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (56 : Int))
        rwa [add_div, show ((70 * 2 ^ 40 : Nat) : ℝ) / (2 : ℝ) ^ (56 : Int) = 70 * (2 : ℝ) ^ (-16 : Int) by norm_num] at hdiv
      · simp only [enumTolNat, ↓reduceIte, h172] at hle ⊢
        have hnat : (b0Scaled.toNat : ℝ) ≤ (bestNorm : ℝ) + ((2 ^ 49 : Nat) : ℝ) := by
          have h := (Nat.cast_le (α := ℝ)).mpr hle; simpa only [Nat.cast_add] using h
        have hdiv := div_le_div_of_nonneg_right hnat (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (56 : Int))
        rwa [add_div, show ((2 ^ 49 : Nat) : ℝ) / (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (-7 : Int) by norm_num] at hdiv
    | false =>
      simp only [enumTolNat, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      have hnat : (b0Scaled.toNat : ℝ) ≤ (bestNorm : ℝ) + ((2 ^ 36 : Nat) : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hle; simpa only [Nat.cast_add] using h
      have hdiv := div_le_div_of_nonneg_right hnat (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (56 : Int))
      rwa [add_div, show ((2 ^ 36 : Nat) : ℝ) / (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (-20 : Int) by norm_num] at hdiv
  calc (1 - (2 : ℝ) ^ (-54 : Int)) * b0Rp - (2 : ℝ) ^ (-56 : Int)
      ≤ unpackB56Val w - (2 : ℝ) ^ (-56 : Int) := sub_le_sub_right hlo _
    _ ≤ (b0Scaled.toNat : ℝ) / (2 : ℝ) ^ (56 : Int) := hsc1
    _ ≤ (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) +
          (if isTop then (if s_eff ≤ 172 then 70 * (2 : ℝ) ^ (-16 : Int) else (2 : ℝ) ^ (-7 : Int)) else (2 : ℝ) ^ (-20 : Int)) := h1

private theorem ca_skip_top_of_ineq {s_eff : Nat} {b0 R0 : ℝ} {bestNorm : Nat}
    (hR0 : 0 < R0)
    (hbn_lt : bestNorm ≤ enumBestInit s_eff)
    (hskip : (1 - (2 : ℝ) ^ (-54 : Int)) * (b0 / R0) - (2 : ℝ) ^ (-56 : Int) ≤
      (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) + (if s_eff ≤ 172 then 70 * (2 : ℝ) ^ (-16 : Int) else (2 : ℝ) ^ (-7 : Int))) :
    b0 ≤ enumTopFactor s_eff * R0 := by
  have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-54 : Int) := by norm_num
  by_cases h172 : s_eff ≤ 172
  · rw [if_pos h172] at hskip
    have hbn_n : bestNorm ≤ 2 ^ 56 + 70 * 2 ^ 40 := hbn_lt.trans (by unfold enumBestInit; split_ifs <;> omega)
    have hbn_le : (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 1 + 70 * (2 : ℝ) ^ (-16 : Int) := by
      have hnat : (bestNorm : ℝ) ≤ ((2 ^ 56 + 70 * 2 ^ 40 : Nat) : ℝ) := by exact_mod_cast hbn_n
      have hdiv := div_le_div_of_nonneg_right hnat (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (56 : Int))
      refine hdiv.trans_eq ?_; norm_num
    have hcoef : (1 + 70 * (2 : ℝ) ^ (-16 : Int) + 70 * (2 : ℝ) ^ (-16 : Int) + (2 : ℝ) ^ (-56 : Int)) /
        (1 - (2 : ℝ) ^ (-54 : Int)) ≤ enumTopFactor s_eff := by
      unfold enumTopFactor; rw [if_pos h172]; norm_num
    have hbr : b0 / R0 ≤ enumTopFactor s_eff := by
      have hmul : (b0 / R0) * (1 - (2 : ℝ) ^ (-54 : Int)) ≤
          1 + 70 * (2 : ℝ) ^ (-16 : Int) + 70 * (2 : ℝ) ^ (-16 : Int) + (2 : ℝ) ^ (-56 : Int) := by
        rw [mul_comm]; linarith only [hskip, hbn_le]
      exact ((le_div_iff₀ h1m).mpr hmul).trans hcoef
    exact (div_le_iff₀ hR0).mp hbr
  · rw [if_neg h172] at hskip
    have hbn_n : bestNorm ≤ 2 ^ 56 + 2 ^ 49 := hbn_lt.trans (enumBestInit_le_2p56_p49 s_eff)
    have hbn_le : (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 1 + (2 : ℝ) ^ (-7 : Int) := by
      have hnat : (bestNorm : ℝ) ≤ ((2 ^ 56 + 2 ^ 49 : Nat) : ℝ) := by exact_mod_cast hbn_n
      have hdiv := div_le_div_of_nonneg_right hnat (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (56 : Int))
      refine hdiv.trans_eq ?_; norm_num
    have hcoef : (1 + (2 : ℝ) ^ (-7 : Int) + (2 : ℝ) ^ (-7 : Int) + (2 : ℝ) ^ (-56 : Int)) /
        (1 - (2 : ℝ) ^ (-54 : Int)) ≤ enumTopFactor s_eff := by
      unfold enumTopFactor; rw [if_neg h172]; norm_num
    have hbr : b0 / R0 ≤ enumTopFactor s_eff := by
      have hmul : (b0 / R0) * (1 - (2 : ℝ) ^ (-54 : Int)) ≤
          1 + (2 : ℝ) ^ (-7 : Int) + (2 : ℝ) ^ (-7 : Int) + (2 : ℝ) ^ (-56 : Int) := by
        rw [mul_comm]; linarith only [hskip, hbn_le]
      exact ((le_div_iff₀ h1m).mpr hmul).trans hcoef
    exact (div_le_iff₀ hR0).mp hbr

private theorem ca_decR_of_exp_le0 (isTop : Bool) {s_eff : Nat} (hinner_125 : isTop = false → s_eff ≤ 125)
    {w b0Scaled : Word} {tVal b0Rp : ℝ} {bestNorm : Nat}
    (hne : w ≠ 0#64) (he0 : unpackB56Exp w ≤ 0) (hb0_nn : 0 ≤ b0Rp)
    (hlo : (1 - (2 : ℝ) ^ (-54 : Int)) * b0Rp ≤ unpackB56Val w)
    (hhi : unpackB56Val w ≤ (1 + (2 : ℝ) ^ (-54 : Int)) * b0Rp)
    (herr : |tVal - (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ enumErrBound s_eff)
    (hsc2 : (b0Scaled.toNat : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ unpackB56Val w)
    (hlt : bestNorm + enumTolNat isTop s_eff < b0Scaled.toNat) :
    tVal < b0Rp := by
  have hval_lt2 : unpackB56Val w ≤ 2 := by
    unfold unpackB56Val; rw [if_neg hne]
    have hmR : (((w >>> 8) <<< 8).toNat : ℝ) ≤ (2 : ℝ) ^ (64 : Int) := by
      have : (((w >>> 8) <<< 8).toNat : ℝ) ≤ ((2 ^ 64 : Nat) : ℝ) := by exact_mod_cast ((w >>> 8) <<< 8).isLt.le
      simpa only [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast] using this
    have hp : (2 : ℝ) ^ (unpackB56Exp w - 63) ≤ (2 : ℝ) ^ (-63 : Int) :=
      zpow_le_zpow_right₀ (by norm_num) (by linarith only [he0])
    have hmul := mul_le_mul hmR hp (by positivity) (by positivity)
    have h2 : (2 : ℝ) ^ (64 : Int) * (2 : ℝ) ^ (-63 : Int) = 2 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith only [hmul, h2]
  have hb_le3 : b0Rp ≤ 3 := by
    have h1m : (2 : ℝ) / 3 ≤ 1 - (2 : ℝ) ^ (-54 : Int) := by norm_num
    have hm : (2 : ℝ) / 3 * b0Rp ≤ 2 :=
      (mul_le_mul_of_nonneg_right h1m hb0_nn).trans (hlo.trans hval_lt2)
    linarith only [hm]
  have hhi_err := (abs_le.mp herr).2
  have h3 : (2 : ℝ) ^ (-54 : Int) * b0Rp ≤ 3 * (2 : ℝ) ^ (-54 : Int) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb_le3 (by positivity)
  have hhi' : unpackB56Val w ≤ b0Rp + 3 * (2 : ℝ) ^ (-54 : Int) := by
    rw [add_mul, one_mul] at hhi; exact hhi.trans (add_le_add le_rfl h3)
  cases isTop with
  | true =>
    by_cases h172 : s_eff ≤ 172
    · simp only [enumTolNat, ↓reduceIte, h172] at hlt
      have h1 : (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) + 70 * (2 : ℝ) ^ (-16 : Int) < (b0Scaled.toNat : ℝ) / (2 : ℝ) ^ (56 : Int) := by
        have hnat : (bestNorm : ℝ) + ((70 * 2 ^ 40 : Nat) : ℝ) < (b0Scaled.toNat : ℝ) := by
          have h := (Nat.cast_lt (α := ℝ)).mpr hlt; simpa only [Nat.cast_add] using h
        have hdiv := div_lt_div_of_pos_right hnat (by positivity : (0 : ℝ) < (2 : ℝ) ^ (56 : Int))
        rwa [add_div, show ((70 * 2 ^ 40 : Nat) : ℝ) / (2 : ℝ) ^ (56 : Int) = 70 * (2 : ℝ) ^ (-16 : Int) by norm_num] at hdiv
      have herr_ub : enumErrBound s_eff ≤ 2221 * (2 : ℝ) ^ (-21 : Int) := by unfold enumErrBound; split_ifs <;> first | omega | norm_num
      have hgap : 2221 * (2 : ℝ) ^ (-21 : Int) + 3 * (2 : ℝ) ^ (-54 : Int) < 70 * (2 : ℝ) ^ (-16 : Int) := by norm_num
      norm_num at h1 hhi_err herr_ub hhi' hgap ⊢
      linarith only [h1, hsc2, hhi_err, herr_ub, hhi', hgap]
    · simp only [enumTolNat, ↓reduceIte, h172] at hlt
      have h1 : (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (-7 : Int) < (b0Scaled.toNat : ℝ) / (2 : ℝ) ^ (56 : Int) := by
        have hnat : (bestNorm : ℝ) + ((2 ^ 49 : Nat) : ℝ) < (b0Scaled.toNat : ℝ) := by
          have h := (Nat.cast_lt (α := ℝ)).mpr hlt; simpa only [Nat.cast_add] using h
        have hdiv := div_lt_div_of_pos_right hnat (by positivity : (0 : ℝ) < (2 : ℝ) ^ (56 : Int))
        rwa [add_div, show ((2 ^ 49 : Nat) : ℝ) / (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (-7 : Int) by norm_num] at hdiv
      have herr_ub : enumErrBound s_eff ≤ 6 * (2 : ℝ) ^ (-10 : Int) := by unfold enumErrBound; split_ifs <;> norm_num
      have hgap : 6 * (2 : ℝ) ^ (-10 : Int) + 3 * (2 : ℝ) ^ (-54 : Int) < (2 : ℝ) ^ (-7 : Int) := by norm_num
      norm_num at h1 hhi_err herr_ub hhi' hgap ⊢
      linarith only [h1, hsc2, hhi_err, herr_ub, hhi', hgap]
  | false =>
    simp only [enumTolNat, Bool.false_eq_true, ↓reduceIte] at hlt
    have hs132 := hinner_125 rfl
    have herr_eq : enumErrBound s_eff = 7 * (2 : ℝ) ^ (-23 : Int) := by unfold enumErrBound; rw [if_pos hs132]
    have h1 : (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (-20 : Int) < (b0Scaled.toNat : ℝ) / (2 : ℝ) ^ (56 : Int) := by
      have hnat : (bestNorm : ℝ) + ((2 ^ 36 : Nat) : ℝ) < (b0Scaled.toNat : ℝ) := by
        have h := (Nat.cast_lt (α := ℝ)).mpr hlt; simpa only [Nat.cast_add] using h
      have hdiv := div_lt_div_of_pos_right hnat (by positivity : (0 : ℝ) < (2 : ℝ) ^ (56 : Int))
      rwa [add_div, show ((2 ^ 36 : Nat) : ℝ) / (2 : ℝ) ^ (56 : Int) = (2 : ℝ) ^ (-20 : Int) by norm_num] at hdiv
    have hgap : 7 * (2 : ℝ) ^ (-23 : Int) + 3 * (2 : ℝ) ^ (-54 : Int) < (2 : ℝ) ^ (-20 : Int) := by norm_num
    rw [herr_eq] at hhi_err
    norm_num at h1 hhi_err hhi' hgap ⊢
    linarith only [h1, hsc2, hhi_err, hhi', hgap]

/-- `sb_chk_triv` (`6509..6517`): scans `bestX[idx..s_eff-1]` for any nonzero entry (`1 ≤ idx ≤ s_eff`),
exiting either at `6518` (`sb_do_insert`) or at `6538` (`sb_ret`, when all `bestX[idx..s_eff-1] = 0`)! -/
private theorem w6_sb_chk_triv_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s_eff idx : Nat) (hs160 : s_eff ≤ 180) (hidx : idx ≤ s_eff)
    (bestX : Nat → Int) (s : State) (hpc : s.pc = pcAt 6509)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 s_eff)
    (hx3 : s.getReg .x3 = w6BestXAddr (w6Heap cfg p k a b) 0 0)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 idx)
    (hbx : ∀ l < s_eff, readBestX128 s (w6Heap cfg p k a b) l = bestX l) :
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.mem = s.mem ∧
      t.getReg .x28 = s.getReg .x28 ∧ t.getReg .x29 = s.getReg .x29 ∧ t.getReg .x30 = s.getReg .x30 ∧
      ((t.pc = pcAt 6538 ∧ ∀ l, idx ≤ l → l < s_eff → bestX l = 0) ∨
       (t.pc = pcAt 6518 ∧ ∃ l, idx ≤ l ∧ l < s_eff ∧ bestX l ≠ 0)) ∧
      st ≤ 9 * (s_eff - idx) + 1 ∧ cy ≤ 9 * (s_eff - idx) + 1 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  generalize hrem : s_eff - idx = rem
  induction rem generalizing idx s with
  | zero =>
    have cBr := w6_step_bge_ge (regions := regs) (target := 6538) (by decide) .x4 .x2 _
      (w6_code_solveBlock_p4_at cfg 6509 219 rfl (by decide) _ rfl) s hpc
      (by rw [hx4, hx2, ca_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega)) (by decide)
    exact ⟨s.setPC (pcAt 6538), 1, 1, cBr, mem_setPC _ _, getReg_setPC _ _ _, getReg_setPC _ _ _, getReg_setPC _ _ _,
      Or.inl ⟨rfl, fun _ h1 h2 => by omega⟩, by omega, by omega⟩
  | succ rem' ih =>
    have hlt : idx < s_eff := by omega
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x4 .x2 _
      (w6_code_solveBlock_p4_at cfg 6509 219 rfl (by decide) _ rfl) s hpc
      (by rw [hx4, hx2, ca_slt_small (by omega) (by omega)]; exact decide_eq_true hlt)
    have cPtr := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6510)
      ca_triv_ptr (by decide) (w6_code_slice_solveBlock_p4 cfg 220 2 (by decide) _ ca_triv_ptr_eq) (by decide) (s.setPC (pcAt 6510)) rfl
    obtain ⟨u1, hu1_def⟩ : ∃ u1 : State, u1 = (AluFast.execAluList (s.setPC (pcAt 6510)) ca_triv_ptr).setPC (pcAt 6512) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList (s.setPC (pcAt 6510)) ca_triv_ptr).setPC (pcAt 6512)) _ _ at cPtr; rw [← hu1_def] at cPtr
    have hu1_5 : u1.getReg .x5 = w6BestXAddr heap idx 0 := by
      rw [hu1_def]; simp only [ca_triv_ptr, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 4).toNat = 4 from rfl, hx3, hx4]
      exact ca_bestx_idx_eq heap idx (by omega)
    have hu1_mem : u1.mem = s.mem := by rw [hu1_def, mem_setPC, AluFast.mem_execAluList, mem_setPC]
    have hu1_keep : ∀ r, r ≠ .x5 → u1.getReg r = s.getReg r := fun r hr => by
      rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by simp [ca_triv_ptr, AluFast.aluDestReg, hr]), getReg_setPC]
    have hok0 := ca_bestx_off_ok (idx := idx) (w := 0) (by omega) (by decide)
    have hok1 := ca_bestx_off_ok (idx := idx) (w := 1) (by omega) (by decide)
    let lo := s.getMem (w6BestXAddr heap idx 0)
    let hi := s.getMem (w6BestXAddr heap idx 1)
    have cLo := w6_step_ld (regions := regs) (by decide) .x6 .x5 _
      (w6_code_solveBlock_p4_at cfg 6512 222 rfl (by decide) _ rfl) u1 (by rw [hu1_def, pc_setPC])
      (addr := w6BestXAddr heap idx 0) (val := lo)
      (by rw [hu1_5, signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      (hs.w6_rw hkp hp hok0.1 hok0.2) (enum_getMem_of_mem_eq hu1_mem _)
    let u2 := (u1.setReg .x6 lo).setPC (pcAt 6513)
    have cHi := w6_step_ld (regions := regs) (by decide) .x7 .x5 _
      (w6_code_solveBlock_p4_at cfg 6513 223 rfl (by decide) _ rfl) u2 rfl
      (addr := w6BestXAddr heap idx 1) (val := hi)
      (by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_5]; exact ca_bestx_hi_eq heap idx)
      (hs.w6_rw hkp hp hok1.1 hok1.2) (by simp only [u2, getMem_setPC, getMem_setReg]; exact enum_getMem_of_mem_eq hu1_mem _)
    let u3 := (u2.setReg .x7 hi).setPC (pcAt 6514)
    have cOr := w6_step_or (regions := regs) (by decide) .x6 .x6 .x7
      (w6_code_solveBlock_p4_at cfg 6514 224 rfl (by decide) _ rfl) u3 rfl (val := lo ||| hi)
      (by simp only [u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u4 := (u3.setReg .x6 (lo ||| hi)).setPC (pcAt 6515)
    have hcy_p : AluFast.aluCycles ca_triv_ptr = 2 ∧ ca_triv_ptr.length = 2 := ⟨by decide, rfl⟩
    have hor_iff : (lo ||| hi = 0#64) ↔ bestX idx = 0 := by
      rw [← hbx idx hlt]; exact s128_or_zero_iff
    by_cases hz : bestX idx = 0
    · have hor0 : lo ||| hi = 0#64 := hor_iff.mpr hz
      have cBne := w6_step_bne_eq (regions := regs) (by decide) .x6 .x0 _
        (w6_code_solveBlock_p4_at cfg 6515 225 rfl (by decide) _ rfl) u4 rfl
        (by simp only [u4, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte, hor0])
      have cInc := w6_step_addi (regions := regs) (by decide) .x4 .x4 _
        (w6_code_solveBlock_p4_at cfg 6516 226 rfl (by decide) _ rfl) (u4.setPC (pcAt 6516)) rfl
        (val := BitVec.ofNat 64 (idx + 1))
        (by simp only [u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hu1_keep .x4 (by decide), hx4]; exact ca_ofNat_add1)
      let u5 := ((u4.setPC (pcAt 6516)).setReg .x4 (BitVec.ofNat 64 (idx + 1))).setPC (pcAt 6517)
      have cJ := w6_step_jal_x0 (regions := regs) (target := 6509) (by decide) (BitVec.ofNat 21 2097120)
        (w6_code_solveBlock_p4_at cfg 6517 227 rfl (by decide) _ rfl) u5 rfl (by decide)
      let uN := u5.setPC (pcAt 6509)
      have huN_mem : uN.mem = s.mem := by simp only [uN, u5, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem]
      have huN_reg : ∀ r, r = .x2 ∨ r = .x3 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → uN.getReg r = s.getReg r := fun r hr => by
        rcases hr with rfl|rfl|rfl|rfl|rfl <;>
          (simp only [uN, u5, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep _ (by decide))
      obtain ⟨t, stR, cyR, cRest, ht_mem, ht_28, ht_29, ht_30, hres, hstR, hcyR⟩ :=
        ih (idx + 1) (by omega) uN rfl ((huN_reg .x2 (by simp)).trans hx2) ((huN_reg .x3 (by simp)).trans hx3)
          (by simp only [uN, u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
          (fun l hl => by unfold readBestX128; rw [enum_getMem_of_mem_eq huN_mem, enum_getMem_of_mem_eq huN_mem]; exact hbx l hl) (by omega)
      refine ⟨t, _, _, (((((((cBr.trans cPtr).trans cLo).trans cHi).trans cOr).trans cBne).trans cInc).trans cJ).trans cRest,
        ht_mem.trans huN_mem, ht_28.trans (huN_reg .x28 (by simp)), ht_29.trans (huN_reg .x29 (by simp)),
        ht_30.trans (huN_reg .x30 (by simp)), ?_, by omega, by omega⟩
      rcases hres with ⟨hpc', hall⟩ | ⟨hpc', l, hl1, hl2, hlnz⟩
      · exact Or.inl ⟨hpc', fun l hl1 hl2 => by
          by_cases hli : l = idx
          · subst hli; exact hz
          · exact hall l (by omega) hl2⟩
      · exact Or.inr ⟨hpc', l, by omega, hl2, hlnz⟩
    · have hor_ne : lo ||| hi ≠ 0#64 := fun h => hz (hor_iff.mp h)
      have cBne := w6_step_bne_ne (regions := regs) (target := 6518) (by decide) .x6 .x0 _
        (w6_code_solveBlock_p4_at cfg 6515 225 rfl (by decide) _ rfl) u4 rfl
        (by simp only [u4, getReg_setPC, getReg_setReg_ite, getReg_x0, reduceCtorEq, ↓reduceIte]; exact hor_ne) (by decide)
      let t := u4.setPC (pcAt 6518)
      refine ⟨t, _, _, ((((cBr.trans cPtr).trans cLo).trans cHi).trans cOr).trans cBne,
        by simp only [t, u4, u3, u2, mem_setPC, mem_setReg_eq, hu1_mem],
        by simp only [t, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x28 (by decide),
        by simp only [t, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x29 (by decide),
        by simp only [t, u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu1_keep .x30 (by decide),
        Or.inr ⟨rfl, idx, le_rfl, hlt, hz⟩, by omega, by omega⟩

/-- Any vector `v` on `[pos, pos + s)` whose highest nonzero coordinate is `q < s` has
`projectedNormSq ≥ b^*_{pos + q}^2`. -/
theorem ca_proj_ge_bsq {n pos s q : Nat} {st0 : Core.State n n}
    (hbdry : TargetBounds.Boundary st0) (hs1 : 1 ≤ s) (hstop : pos + s ≤ n) (hq : q < s)
    (v : Nat → Int) (hq_nz : v q ≠ 0) (hq_hi : ∀ j, q < j → j < s → v j = 0) :
    ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ) ≤
      (projectedNormSq st0.b pos (pos + s) (fun u => v u.1) : ℝ) := by
  have h1p : (0 : ℝ) < 1 := by norm_num
  have hmul := enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s) hbdry hs1 hstop h1p v
  rw [← hmul]
  unfold enumTruePartial
  rw [one_mul]
  let b_sq : Nat → ℝ := caBSq st0 pos
  let μ : Nat → Nat → ℝ := caMu st0 pos
  have hb_pos : ∀ r < s, (0 : ℝ) < b_sq r := fun r hr => by
    dsimp only [b_sq, caBSq]; rw [dif_pos (by omega)]
    exact div_pos (by exact_mod_cast (hbdry.determinant ⟨pos + r + 1, by omega⟩).1)
      (by exact_mod_cast (hbdry.determinant ⟨pos + r, by omega⟩).1)
  have hsingle := Finset.single_le_sum
    (f := fun r => b_sq r / 1 * enumTrueResidual μ v r s ^ 2)
    (fun r hr => mul_nonneg (div_nonneg (hb_pos r (Finset.mem_Ico.mp hr).2).le (by norm_num)) (sq_nonneg _))
    (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hq⟩)
  refine le_trans ?_ hsingle
  have hres : enumTrueResidual μ v q s = (v q : ℝ) := by
    unfold enumTrueResidual
    have h0 : ∑ j ∈ Finset.Ico (q + 1) s, μ j q * (v j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hj' := Finset.mem_Ico.mp hj
        rw [hq_hi j hj'.1 hj'.2, Int.cast_zero, mul_zero]
    rw [h0, add_zero]
  rw [hres, div_one]
  have hw1 : (1 : ℝ) ≤ (v q : ℝ) ^ 2 := by
    have : (1 : Int) ≤ (v q) ^ 2 := by rcases lt_or_gt_of_ne hq_nz with h | h <;> nlinarith only [h]
    exact_mod_cast this
  have hbq_eq : b_sq q = ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ) := by
    dsimp only [b_sq, caBSq]; rw [dif_pos (by omega)]
  have hbq_pos : 0 < b_sq q := hb_pos q hq
  rw [← hbq_eq]; nlinarith only [hw1, hbq_pos]

/-- Lift an inner approximation bound on `[pos, pos + s_eff)` (within `Rp`) to all nonzero `v : Fin s_len → Int`. -/
private theorem ca_inner_lift {n pos s_len s_eff pFin : Nat} {st0 : Core.State n n} {R0 b_new : ℝ}
    (hbdry : TargetBounds.Boundary st0) (hs2 : 2 ≤ s_eff) (hs_le : s_eff ≤ s_len) (hstop : pos + s_len ≤ n)
    (hR0 : 0 < R0)
    (hdrop_tail : ∀ q (hq1 : s_eff ≤ q) (hq2 : q < s_len),
      (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤
        ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ))
    (hshort_seff : ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧
      (projectedNormSq st0.b pos (pos + s_eff) (fun u => v u.1) : ℝ) ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0)
    (hb_le_Rp : b_new ≤ (1 + (1 : ℝ) / 16384) * (R0 / (8 : ℝ) ^ pFin))
    (hshort_win : ∀ w : Nat → Int, (∃ l < s_eff, w l ≠ 0) →
      (projectedNormSq st0.b pos (pos + s_eff) (fun u => w u.1) : ℝ) ≤ R0 / (8 : ℝ) ^ pFin →
      b_new ≤ (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_eff) (fun u => w u.1) : ℝ))
    (v : Fin s_len → Int) (hv_nz : ∃ r : Fin s_len, v r ≠ 0) :
    b_new ≤ (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ) := by
  let Rp : ℝ := R0 / (8 : ℝ) ^ pFin
  have hRp_pos : 0 < Rp := div_pos hR0 (by positivity)
  obtain ⟨r_nz, hr_nz⟩ := hv_nz
  let v' : Nat → Int := fun l => if hl : l < s_len then v ⟨l, hl⟩ else 0
  have hproj_v' : projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) =
      projectedNormSq st0.b pos (pos + s_len) (fun u => v' u.1) := by
    congr 1; funext u; dsimp only [v']; rw [dif_pos (by omega)]
  rw [hproj_v']
  by_cases hall_hi : ∀ r : Fin s_len, s_eff ≤ r.1 → v r = 0
  · have hv'_nz : ∃ l < s_eff, v' l ≠ 0 := by
      have hr_lt : r_nz.1 < s_eff := by by_contra hge; exact hr_nz (hall_hi r_nz (by omega))
      exact ⟨r_nz.1, hr_lt, by dsimp only [v']; rw [dif_pos r_nz.isLt]; exact hr_nz⟩
    have hv'_hi : ∀ l, s_eff ≤ l → l < s_len → v' l = 0 := fun l h1 h2 => by
      dsimp only [v']; rw [dif_pos h2]; exact hall_hi ⟨l, h2⟩ h1
    have hp_eq : (projectedNormSq st0.b pos (pos + s_len) (fun u => v' u.1) : ℝ) =
        (projectedNormSq st0.b pos (pos + s_eff) (fun u => v' u.1) : ℝ) := by
      have h1p : (0 : ℝ) < 1 := by norm_num
      rw [← enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_len) hbdry (by omega) hstop h1p v',
        ← enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_eff) hbdry (by omega) (by omega) h1p v']
      congr 1; unfold enumTruePartial
      have hsub : Finset.Ico 0 s_eff ⊆ Finset.Ico 0 s_len := Finset.Ico_subset_Ico_right hs_le
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r hr => ?_
        congr 2; unfold enumTrueResidual; congr 1
        have hsub2 : Finset.Ico (r + 1) s_eff ⊆ Finset.Ico (r + 1) s_len := Finset.Ico_subset_Ico_right hs_le
        rw [← Finset.sum_subset hsub2]
        intro j hj1 hj2
        have hj1' := Finset.mem_Ico.mp hj1
        have hj_ge : s_eff ≤ j := by
          by_contra hlt; exact hj2 (Finset.mem_Ico.mpr ⟨hj1'.1, by omega⟩)
        rw [hv'_hi j hj_ge hj1'.2, Int.cast_zero, mul_zero]
      · intro r hr1 hr2
        have hr1' := Finset.mem_Ico.mp hr1
        have hr_ge : s_eff ≤ r := by
          by_contra hlt; exact hr2 (Finset.mem_Ico.mpr ⟨hr1'.1, by omega⟩)
        have hres0 : enumTrueResidual (caMu st0 pos) v' r s_len = 0 := by
          unfold enumTrueResidual
          rw [hv'_hi r hr_ge hr1'.2, Int.cast_zero, zero_add]
          exact Finset.sum_eq_zero fun j hj => by
            have hj' := Finset.mem_Ico.mp hj
            rw [hv'_hi j (by omega) hj'.2, Int.cast_zero, mul_zero]
        rw [hres0, zero_pow (by decide), mul_zero]
    rw [hp_eq]
    by_cases hle : (projectedNormSq st0.b pos (pos + s_eff) (fun u => v' u.1) : ℝ) ≤ Rp
    · exact hshort_win v' hv'_nz hle
    · push_neg at hle
      exact hb_le_Rp.trans (mul_le_mul_of_nonneg_left hle.le (by norm_num))
  · push_neg at hall_hi
    have hne_S : (Finset.univ.filter (fun u : Fin s_len => v u ≠ 0)).Nonempty :=
      ⟨r_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_nz⟩⟩
    let qFin : Fin s_len := (Finset.univ.filter (fun u : Fin s_len => v u ≠ 0)).max' hne_S
    have hq_nz : v' qFin.1 ≠ 0 := by
      dsimp only [v']; rw [dif_pos qFin.isLt]
      exact (Finset.mem_filter.mp (Finset.max'_mem _ hne_S)).2
    have hq_ge : s_eff ≤ qFin.1 := by
      obtain ⟨r0, hr0_ge, hr0_nz⟩ := hall_hi
      exact le_trans hr0_ge (Fin.le_def.mp (Finset.le_max' _ r0 (Finset.mem_filter.mpr ⟨Finset.mem_univ r0, hr0_nz⟩)))
    have hq_hi : ∀ j, qFin.1 < j → j < s_len → v' j = 0 := fun j hj1 hj2 => by
      dsimp only [v']; rw [dif_pos hj2]
      by_contra hnz
      exact Nat.not_lt_of_ge (Fin.le_def.mp (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨j, hj2⟩ : Fin s_len), hnz⟩))) hj1
    have hp_ge_bq := ca_proj_ge_bsq hbdry (by omega) hstop qFin.isLt v' hq_nz hq_hi
    have hbq_ge_R0 := hdrop_tail qFin.1 hq_ge qFin.isLt
    by_cases hp0 : pFin = 0
    · obtain ⟨w0, hw0_nz, hw0_le⟩ := hshort_seff
      have hRp_eq : Rp = R0 := by dsimp only [Rp]; rw [hp0, pow_zero, div_one]
      have h1m_le1 : (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤ R0 := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (-159 : Int) := by positivity
        nlinarith only [this, hR0]
      have hw_win := hshort_win w0 hw0_nz (hw0_le.trans (h1m_le1.trans_eq hRp_eq.symm))
      exact hw_win.trans (mul_le_mul_of_nonneg_left (hw0_le.trans (hbq_ge_R0.trans hp_ge_bq)) (by norm_num))
    · have h8p : (8 : ℝ) ≤ (8 : ℝ) ^ pFin := by
        calc (8 : ℝ) = (8 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (8 : ℝ) ^ pFin := pow_le_pow_right₀ (by norm_num) (by omega)
      have hRp_le : Rp ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0 := by
        have h1 : Rp ≤ R0 / 8 := div_le_div_of_nonneg_left hR0.le (by norm_num) h8p
        have h2 : (1 : ℝ) / 8 ≤ 1 - (2 : ℝ) ^ (-159 : Int) := by
          have ha : (2 : ℝ) ^ (-159 : Int) ≤ (2 : ℝ) ^ (-1 : Int) := zpow_le_zpow_right₀ (by norm_num) (by decide)
          have hb : (2 : ℝ) ^ (-1 : Int) = 1 / 2 := by norm_num
          linarith only [ha, hb]
        calc Rp ≤ R0 / 8 := h1
          _ = (1 / 8 : ℝ) * R0 := by ring
          _ ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0 := mul_le_mul_of_nonneg_right h2 hR0.le
      exact hb_le_Rp.trans (mul_le_mul_of_nonneg_left (hRp_le.trans (hbq_ge_R0.trans hp_ge_bq)) (by norm_num))

/-- Lower bound `(2^{-20} * 8^pFin) * Rp ≤ ‖π(w)‖^2` for any nonzero `w` on `[0, s_eff)`. -/
private theorem ca_lam_ge_drop {n pos s_eff pFin : Nat} {st0 : Core.State n n} {R0 : ℝ}
    (hbdry : TargetBounds.Boundary st0) (hs2 : 2 ≤ s_eff) (hstop : pos + s_eff ≤ n) (hR0 : 0 < R0)
    (hR0_le_2b0 : R0 ≤ 2 * (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)))
    (hdrop_19 : ∀ a' b' (hab : a' ≤ b') (hb : b' < s_eff),
      ((D st0 ⟨pos + a' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + a', by omega⟩ : Int) : ℝ) ≤
      (2 : ℝ) ^ (if s_eff ≤ 52 then 23 else if s_eff ≤ 172 then 20 else 21 : Nat) *
      (((D st0 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + b', by omega⟩ : Int) : ℝ)))
    (w : Nat → Int) (hw_nz : ∃ l < s_eff, w l ≠ 0) :
    (2 : ℝ) ^ (-24 : Int) * (8 : ℝ) ^ pFin * (R0 / (8 : ℝ) ^ pFin) ≤
      (projectedNormSq st0.b pos (pos + s_eff) (fun u => w u.1) : ℝ) := by
  obtain ⟨l0, hl0, hwnz⟩ := hw_nz
  have hne_S : (Finset.univ.filter (fun u : Fin s_eff => w u.1 ≠ 0)).Nonempty :=
    ⟨⟨l0, hl0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnz⟩⟩
  let qFin : Fin s_eff := (Finset.univ.filter (fun u : Fin s_eff => w u.1 ≠ 0)).max' hne_S
  have hq_nz : w qFin.1 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne_S)).2
  have hq_hi : ∀ j, qFin.1 < j → j < s_eff → w j = 0 := fun j hj1 hj2 => by
    by_contra hnz
    exact Nat.not_lt_of_ge (Fin.le_def.mp (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨j, hj2⟩ : Fin s_eff), hnz⟩))) hj1
  have hp_ge_bq := ca_proj_ge_bsq hbdry (by omega) hstop qFin.isLt w hq_nz hq_hi
  have hd0 := hdrop_19 0 qFin.1 (Nat.zero_le _) qFin.isLt
  simp only [Nat.add_zero] at hd0
  have hd : ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤
      (2 : ℝ) ^ (23 : Nat) * (((D st0 ⟨pos + qFin.1 + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + qFin.1, by omega⟩ : Int) : ℝ)) := by
    have hnn : (0 : ℝ) ≤ ((D st0 ⟨pos + qFin.1 + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + qFin.1, by omega⟩ : Int) : ℝ) :=
      div_nonneg (by exact_mod_cast (hbdry.determinant ⟨pos + qFin.1 + 1, by omega⟩).1.le)
        (by exact_mod_cast (hbdry.determinant ⟨pos + qFin.1, by omega⟩).1.le)
    split_ifs at hd0
    · exact hd0
    · exact hd0.trans (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ (20 : Nat) ≤ (2 : ℝ) ^ (23 : Nat)) hnn)
    · exact hd0.trans (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ^ (21 : Nat) ≤ (2 : ℝ) ^ (23 : Nat)) hnn)
  have hR0_bd : R0 ≤ (2 : ℝ) ^ (24 : Nat) *
      (((D st0 ⟨pos + qFin.1 + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + qFin.1, by omega⟩ : Int) : ℝ)) := by
    calc R0 ≤ 2 * (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) := hR0_le_2b0
      _ ≤ 2 * ((2 : ℝ) ^ (23 : Nat) * (((D st0 ⟨pos + qFin.1 + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + qFin.1, by omega⟩ : Int) : ℝ))) :=
          mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = (2 : ℝ) ^ (24 : Nat) * _ := by ring
  have hRp_mul : (8 : ℝ) ^ pFin * (R0 / (8 : ℝ) ^ pFin) = R0 :=
    mul_div_cancel₀ R0 (pow_pos (by norm_num : (0 : ℝ) < 8) pFin).ne'
  have hlo : (2 : ℝ) ^ (-24 : Int) * (8 : ℝ) ^ pFin * (R0 / (8 : ℝ) ^ pFin) ≤
      ((D st0 ⟨pos + qFin.1 + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + qFin.1, by omega⟩ : Int) : ℝ) := by
    rw [mul_assoc, hRp_mul]
    have hm := mul_le_mul_of_nonneg_left hR0_bd (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : Int))
    have hcan : (2 : ℝ) ^ (-24 : Int) * (2 : ℝ) ^ (24 : Nat) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith only [hm, hcan]
  exact hlo.trans hp_ge_bq

/-- Standalone skip-return handler from `pcAt 6538` → `retPC`. -/
private theorem ca_skip_ret {maxDim S a b p k n pos s_len s_eff sp pFin bestNorm : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hs2 : 2 ≤ s_eff) (hs_le : s_eff ≤ s_len) (hstop : pos + s_len ≤ n) (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6)
    (isTop : Bool) (hinner_125 : isTop = false → s_eff ≤ 125) (st0 : Core.State n n) (vals : Heap) (s u : State) (retPC : Word)
    {R0 : ℝ} (hR0 : 0 < R0) {bestX : Nat → Int}
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hret_m : s.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hinner_exit : isTop = false → pFin = 7 ∨ 2 ^ 52 ≤ bestNorm)
    (hdrop_tail : isTop = false → ∀ q (hq1 : s_eff ≤ q) (hq2 : q < s_len),
      (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤
        ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ))
    (hR0_le_2b0 : R0 ≤ 2 * (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)))
    (hshort_seff : isTop = false → ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧
      (projectedNormSq st0.b pos (pos + s_eff) (fun u => v u.1) : ℝ) ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0)
    (hdrop_19 : isTop = false → ∀ a' b' (hab : a' ≤ b') (hb : b' < s_eff),
      ((D st0 ⟨pos + a' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + a', by omega⟩ : Int) : ℝ) ≤
      (2 : ℝ) ^ (if s_eff ≤ 52 then 23 else if s_eff ≤ 172 then 20 else 21 : Nat) *
      (((D st0 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + b', by omega⟩ : Int) : ℝ)))
    (hbn_err : |enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos)
      bestX 0 s_eff - (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ enumErrBound s_eff)
    (htrue_le : enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos)
      bestX 0 s_eff ≤ 1 + enumEllipSlack s_eff)
    (hcomp : ∀ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) →
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) v 0 s_eff ≤ 1 →
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) bestX 0 s_eff ≤
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) v 0 s_eff + 2 * enumErrBound s_eff)
    (hpcu : u.pc = pcAt 6538) (hum : u.mem = s.mem)
    (hu28 : u.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hu29 : u.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hu30 : u.getReg .x30 = s.getReg .x30)
    (htop_ok : isTop = true → ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤ enumTopFactor s_eff * R0)
    (hskip_in : isTop = false →
      (1 - (2 : ℝ) ^ (-54 : Int)) * ((((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) / (R0 / (8 : ℝ) ^ pFin)) - (2 : ℝ) ^ (-56 : Int) ≤
        (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (-20 : Int)) :
    let heap := w6Heap cfg p k a b
    ∃ t,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) u t 9 9 ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap vals ∧
      Controller64.NativeView (project vals) st0 ∧
      TargetBounds.Boundary st0 ∧
      CellLovasz64.Constants vals ∧
      PrefixSizeReduced st0.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b st0.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet st0.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice st0.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D st0 j = D st0 j) ∧
      D st0 ⟨pos + 1, by omega⟩ ≤ D st0 ⟨pos + 1, by omega⟩ ∧
      (isTop = true → ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤ enumTopFactor s_eff * R0) ∧
      (isTop = false → ∀ v : Fin s_len → Int, (∃ r : Fin s_len, v r ≠ 0) →
        ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
        (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
         (208 ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) := by
  intro heap
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  let b_sq : Nat → ℝ := caBSq st0 pos
  let μ : Nat → Nat → ℝ := caMu st0 pos
  let Rp : ℝ := R0 / (8 : ℝ) ^ pFin
  have hRp_pos : 0 < Rp := div_pos hR0 (by positivity)
  have hb0_eq : b_sq 0 = ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) := by
    simp only [b_sq, caBSq, Nat.add_zero, dif_pos (by omega : pos + 1 ≤ n)]
  obtain ⟨t, cRet, ht_pc, ht_28, ht_29, ht_30, hfwRet, ht_sp⟩ :=
    w6_sb_ret_at hs hkp hp hsp1 hsp6 u retPC hpcu hu28
      ((enum_getMem_of_mem_eq hum _).trans hsp_m) ((enum_getMem_of_mem_eq hum _).trans hret_m) hret_even
  have hfwS : W6OnlyWrites heap s t (fun off => off = CTRL_SP * 8) :=
    (W6OnlyWrites.of_mem_eq hum).trans hfwRet
  refine ⟨t, cRet, ht_pc, ht_28.trans hu28, ht_29.trans hu29, ht_30.trans hu30,
    hfwS.realizes hreal hsp_lt, hview, hbdry, hconst, hred0,
    fun bound hb1 hb2 => BlockSubspaceSpan.refl st0.b pos (bound - pos) (by omega),
    rfl, fun _ => Iff.rfl, fun _ _ => rfl, le_rfl, htop_ok,
    fun hf => ?_, ht_sp,
    fun sl hsl => hfwS.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt,
    fun off h1 h2 h3 => hfwS.read_w6 h1 h2 (by
      rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl|rfl|rfl|rfl|rfl <;> decide
      · have : W6_STACK_OFF = 512 := rfl; unfold CTRL_SP; omega
      · have : W6_CE_OFF = 9480 := rfl; unfold CTRL_SP; omega) hsp_lt⟩
  have hs125 := hinner_125 hf
  have herr125 : enumErrBound s_eff = 7 * (2 : ℝ) ^ (-23 : Int) := by unfold enumErrBound; rw [if_pos hs125]
  have h2err125 : 2 * enumErrBound s_eff = 7 * (2 : ℝ) ^ (-22 : Int) := by rw [herr125]; norm_num
  have hsl125 : enumEllipSlack s_eff = 5 * (2 : ℝ) ^ (-20 : Int) := enumEllipSlack_le125 hs125
  rw [herr125] at hbn_err; rw [hsl125] at htrue_le; rw [h2err125] at hcomp
  have hsk : (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq 0 / Rp) - (2 : ℝ) ^ (-56 : Int) ≤
      (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (-20 : Int) := by
    rw [hb0_eq]; exact hskip_in hf
  have hb0_le_Rp : ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) ≤ (1 + (1 : ℝ) / 16384) * Rp := by
    rw [← hb0_eq]
    have hbn_le : (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 1 + 5 * (2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) := by
      have h1 := (abs_le.mp hbn_err).1; linarith only [htrue_le, h1]
    have hdiv : (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq 0 / Rp) ≤
        1 + 5 * (2 : ℝ) ^ (-20 : Int) + (2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int) := by
      linarith only [hsk, hbn_le]
    have hcoef : (1 + 5 * (2 : ℝ) ^ (-20 : Int) + (2 : ℝ) ^ (-20 : Int) + 7 * (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-56 : Int)) /
        (1 - (2 : ℝ) ^ (-54 : Int)) ≤ 1 + (1 : ℝ) / 16384 := by norm_num
    have h1m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-54 : Int) := by norm_num
    have hbr : b_sq 0 / Rp ≤ 1 + (1 : ℝ) / 16384 := by
      calc b_sq 0 / Rp ≤ _ / (1 - (2 : ℝ) ^ (-54 : Int)) := (le_div_iff₀ h1m).mpr (by linarith only [hdiv])
        _ ≤ 1 + (1 : ℝ) / 16384 := hcoef
    exact (div_le_iff₀ hRp_pos).mp hbr
  refine ca_inner_lift hbdry hs2 hs_le hstop hR0 (hdrop_tail hf) (hshort_seff hf) hb0_le_Rp fun w hw_nz hw_le => ?_
  rw [← hb0_eq]
  have hlam_ge := ca_lam_ge_drop hbdry hs2 (by omega) hR0 hR0_le_2b0 (hdrop_19 hf) (pFin := pFin) w hw_nz
  have hlam_pos : 0 < (projectedNormSq st0.b pos (pos + s_eff) (fun u => w u.1) : ℝ) :=
    lt_of_lt_of_le (by positivity) hlam_ge
  have hdrop_lam : (2 : ℝ) ^ (-24 : Int) * (8 : ℝ) ^ 7 * Rp ≤ (projectedNormSq st0.b pos (pos + s_eff) (fun u => w u.1) : ℝ) ∨
      (2 ^ 52 : Nat) ≤ bestNorm := by
    rcases hinner_exit hf with hp7 | h52
    · left; have h8eq : (8 : ℝ) ^ (7 : Nat) = (8 : ℝ) ^ pFin := by rw [hp7]
      rw [h8eq]; exact hlam_ge
    · exact Or.inr h52
  have hwn_le1 : enumTruePartial b_sq Rp μ w 0 s_eff ≤ 1 := by
    have hmul := enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_eff) hbdry (by omega) (by omega) hRp_pos w
    have h1 : Rp * enumTruePartial b_sq Rp μ w 0 s_eff ≤ Rp * 1 := by rw [mul_one, hmul]; exact hw_le
    exact le_of_mul_le_mul_left h1 hRp_pos
  have hcomp_w := hcomp w hw_nz hwn_le1
  have hrew_w : enumTruePartial b_sq Rp μ w 0 s_eff = (projectedNormSq st0.b pos (pos + s_eff) (fun u => w u.1) : ℝ) / Rp := by
    rw [← enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_eff) hbdry (by omega) (by omega) hRp_pos w, mul_div_cancel_left₀ _ hRp_pos.ne']
  rw [hrew_w] at hcomp_w
  exact inner_exit_trueApproxSVP_of_skip hRp_pos hlam_pos hdrop_lam hbn_err hcomp_w hsk

/-- Standalone Euclid-insert + return handler from `pcAt 6537` → `retPC`. -/
private theorem ca_insert_ret {maxDim S a b p k n pos s_len s_eff sp pFin bestNorm : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_eff) (hs_le : s_eff ≤ s_len) (hs155 : s_eff ≤ 175)
    (hstop : pos + s_len ≤ n) (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6)
    (isTop : Bool) (htop_p0 : isTop = true → pFin = 0) (hinner_125 : isTop = false → s_eff ≤ 125)
    (st0 : Core.State n n) (vals : Heap) (s u : State) (retPC : Word)
    {R0 : ℝ} (hR0 : 0 < R0) {B_fin : Nat → Word} {M_hi M_lo : Nat → Nat → Word} {bestX : Nat → Int}
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlPos : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hctrlSeff : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hret_m : s.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hbx_m : ∀ l < s_eff, readBestX128 s (w6Heap cfg p k a b) l = bestX l)
    (hbx_nz : ∃ l < s_eff, bestX l ≠ 0)
    (hbx_bd : ∀ l < s_eff, |bestX l| < 2 ^ 114)
    (hinner_exit : isTop = false → pFin = 7 ∨ 2 ^ 52 ≤ bestNorm)
    (hdrop_tail : isTop = false → ∀ q (hq1 : s_eff ≤ q) (hq2 : q < s_len),
      (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤
        ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ))
    (hR0_le_2b0 : R0 ≤ 2 * (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)))
    (hshort_seff : isTop = false → ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧
      (projectedNormSq st0.b pos (pos + s_eff) (fun u => v u.1) : ℝ) ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0)
    (hdrop_19 : isTop = false → ∀ a' b' (hab : a' ≤ b') (hb : b' < s_eff),
      ((D st0 ⟨pos + a' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + a', by omega⟩ : Int) : ℝ) ≤
      (2 : ℝ) ^ (if s_eff ≤ 52 then 23 else if s_eff ≤ 172 then 20 else 21 : Nat) *
      (((D st0 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + b', by omega⟩ : Int) : ℝ)))
    (htOk : EnumTablesOk s_eff (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) B_fin M_hi M_lo)
    (hbn_err : |enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos)
      bestX 0 s_eff - (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ enumErrBound s_eff)
    (htrue_le : enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos)
      bestX 0 s_eff ≤ 1 + enumEllipSlack s_eff)
    (hcomp : ∀ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) →
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) v 0 s_eff ≤ 1 →
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) bestX 0 s_eff ≤
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) v 0 s_eff + 2 * enumErrBound s_eff)
    (hpcu : u.pc = pcAt 6537) (hum : u.mem = s.mem)
    (hu28 : u.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hu29 : u.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hu30 : u.getReg .x30 = s.getReg .x30)
    (hdecR : enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) bestX 0 s_eff <
      (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)) / (R0 / (8 : ℝ) ^ pFin)) :
    let heap := w6Heap cfg p k a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) u t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      D stOut ⟨pos + 1, by omega⟩ ≤ D st0 ⟨pos + 1, by omega⟩ ∧
      (isTop = true → ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤ enumTopFactor s_eff * R0) ∧
      (isTop = false → ∀ v : Fin s_len → Int, (∃ r : Fin s_len, v r ≠ 0) →
        ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
        (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
         (208 ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      stp ≤ W6_C_EUCLID + 20 ∧ cy ≤ W6_C_EUCLID + 20 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  let b_sq : Nat → ℝ := caBSq st0 pos
  let μ : Nat → Nat → ℝ := caMu st0 pos
  let Rp : ℝ := R0 / (8 : ℝ) ^ pFin
  have hRp_pos : 0 < Rp := div_pos hR0 (by positivity)
  have cJal := w6_step_jal_x1 (regions := regs) (target := LBL_fn_euclid128) (by decide) (BitVec.ofNat 21 2095280)
    (w6_code_solveBlock_p4_at cfg 6537 247 rfl (by decide) _ rfl) u hpcu (by decide)
  let uCall := (u.setReg .x1 (pcAt 6538)).setPC (pcAt LBL_fn_euclid128)
  have huC_mem : uCall.mem = s.mem := by simp only [uCall, mem_setPC, mem_setReg_eq, hum]
  have hbx_eq : ∀ r < s_eff, euReadBestX128 uCall heap r = bestX r := fun r hr => by
    rw [ca_readBestX_eq]; unfold readBestX128; rw [enum_getMem_of_mem_eq huC_mem, enum_getMem_of_mem_eq huC_mem]; exact hbx_m r hr
  let pNormQ : Rat := projectedNormSq st0.b pos (pos + s_eff) (fun v => euReadBestX128 uCall heap v.1)
  have hpNorm_eq : (pNormQ : ℝ) = Rp * enumTruePartial b_sq Rp μ bestX 0 s_eff := by
    have hcongr : pNormQ = projectedNormSq st0.b pos (pos + s_eff) (fun v => bestX v.1) := by
      dsimp only [pNormQ]; congr 1; funext v; exact hbx_eq v.1 (by omega)
    rw [hcongr, enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_eff) hbdry (by omega) (by omega) hRp_pos bestX]
  have hpNorm_nn : (0 : Rat) ≤ pNormQ := by
    have hR : (0 : ℝ) ≤ (pNormQ : ℝ) := by
      rw [hpNorm_eq]; apply mul_nonneg hRp_pos.le
      unfold enumTruePartial
      exact Finset.sum_nonneg fun r hr => mul_nonneg (div_nonneg (htOk.hb_pos r (Finset.mem_Ico.mp hr).2).le hRp_pos.le) (sq_nonneg _)
    exact_mod_cast hR
  have hD_nat : ∀ j (hj : j ≤ n), D st0 ⟨j, by omega⟩ = (Hex.GramSchmidt.Int.gramDet st0.b j hj : Int) := fun j hj => by
    unfold D; exact_mod_cast hbdry.valid.d_eq j (by omega)
  have hgs_eq : ∀ r (hr : r < s_eff), (Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos + r, by omega⟩ : ℝ) = b_sq r := fun r hr => by
    rw [Submission.W6.EuclidMath.gsNormSq_eq_det_div hbdry.independent ⟨pos + r, by omega⟩]
    dsimp only [b_sq, caBSq]; rw [dif_pos (by omega), hD_nat (pos + r + 1) (by omega), hD_nat (pos + r) (by omega)]
    push_cast; rfl
  have hratio_Q : ∀ r (hr : r < s_eff), pNormQ * (3 / 4 : Rat) ≤ 2 ^ 24 * Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos + r, by omega⟩ := fun r hr => by
    have hR : ((pNormQ * (3 / 4 : Rat) : Rat) : ℝ) ≤ ((2 ^ 24 * Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos + r, by omega⟩ : Rat) : ℝ) := by
      rw [Rat.cast_mul, hpNorm_eq, Rat.cast_mul, hgs_eq r hr]
      have hsl : enumEllipSlack s_eff ≤ 7 * (2 : ℝ) ^ (-9 : Int) := by unfold enumEllipSlack; split_ifs <;> norm_num
      have h1 : (3 / 4 : ℝ) * (1 + 7 * (2 : ℝ) ^ (-9 : Int)) ≤ 1 := by norm_num
      have h2 : Rp * enumTruePartial b_sq Rp μ bestX 0 s_eff * ((3 / 4 : Rat) : ℝ) ≤ Rp := by
        have htr := mul_le_mul_of_nonneg_left (htrue_le.trans (add_le_add le_rfl hsl)) hRp_pos.le
        have hm := mul_le_mul_of_nonneg_right htr (by norm_num : (0 : ℝ) ≤ ((3 / 4 : Rat) : ℝ))
        have hmul1 : Rp * (1 + 7 * (2 : ℝ) ^ (-9 : Int)) * ((3 / 4 : Rat) : ℝ) ≤ Rp := by
          have h34 : ((3 / 4 : Rat) : ℝ) = 3 / 4 := by norm_num
          rw [h34]; nlinarith only [h1, hRp_pos]
        exact hm.trans hmul1
      have h3 : Rp ≤ ((2 ^ 24 : Rat) : ℝ) * b_sq r := by
        have hlo0 := (htOk.hratio r hr).1
        have hlo : (2 : ℝ) ^ (-24 : Int) ≤ b_sq r / Rp := by
          split_ifs at hlo0
          · exact hlo0
          · exact (zpow_le_zpow_right₀ (by norm_num) (by decide : (-24 : Int) ≤ -21)).trans hlo0
          · exact (zpow_le_zpow_right₀ (by norm_num) (by decide : (-24 : Int) ≤ -22)).trans hlo0
        have hm := mul_le_mul_of_nonneg_right hlo hRp_pos.le
        rw [div_mul_cancel₀ _ hRp_pos.ne'] at hm
        have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (24 : Int))
        have hcan : (2 : ℝ) ^ (24 : Int) * (2 : ℝ) ^ (-24 : Int) = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have h24 : ((2 ^ 24 : Rat) : ℝ) = (2 : ℝ) ^ (24 : Int) := by norm_num
        rw [← mul_assoc, hcan, one_mul] at hm2
        rw [h24]; exact hm2
      exact h2.trans h3
    exact_mod_cast hR
  have hdec_Q : pNormQ < Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos, by omega⟩ := by
    have hR : (pNormQ : ℝ) < (Submission.W6.EuclidMath.gsNormSq st0.b ⟨pos, by omega⟩ : ℝ) := by
      have hgs0 := hgs_eq 0 (by omega)
      simp only [Nat.add_zero] at hgs0
      rw [hpNorm_eq, hgs0]
      simp only [b_sq, caBSq, Nat.add_zero, dif_pos (by omega : pos + 1 ≤ n)]
      have hm := mul_lt_mul_of_pos_left hdecR hRp_pos
      rwa [mul_div_cancel₀ _ hRp_pos.ne'] at hm
    exact_mod_cast hR
  obtain ⟨uEu, stE, cyE, valsOut, stOut, g0, cEu, huE_pc, huE_28, huE_29, huE_30, huE_real, huE_view, huE_bdry,
    huE_const, huE_pre, huE_det, huE_mem, huE_row_lo, huE_row_span, huE_D_out, hg0_1, hD_id, hD_lt,
    huE_slots, huE_ext, hstE, hcyE⟩ :=
    w6_euclid128_at hs hkp hp hn (by omega) hs155 (by omega) st0 vals uCall (pcAt 6538) (pNormQ * (3 / 4 : Rat)) rfl
      (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even 6538)
      (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu28])
      (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu29])
      ((enum_getMem_of_mem_eq huC_mem _).trans hslot2)
      ((enum_getMem_of_mem_eq huC_mem _).trans hctrlN)
      ((enum_getMem_of_mem_eq huC_mem _).trans hctrlPos)
      ((enum_getMem_of_mem_eq huC_mem _).trans hctrlSeff)
      (realizes_of_memory hreal huC_mem) hview hbdry hconst
      (fun a b ha hn' hba => hred0 a b (by omega) hn' hba)
      hratio_Q
      (let ⟨l, hl, hnz⟩ := hbx_nz; ⟨l, hl, by rwa [hbx_eq l hl]⟩)
      (fun r hr => by rw [hbx_eq r hr]; exact lt_trans (hbx_bd r hr) (by norm_num : (2 : Int) ^ 114 < 2 ^ 126))
      (by linarith only [hpNorm_nn]) hdec_Q
  have huE_sp : uEu.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 sp := by
    rw [w6CtrlAddr_eq, huE_ext (CTRL_SP * 8) (by have := w6_extra_bytes_val; unfold CTRL_SP; omega) (by decide)
      (by have : W6_EUCLID_OFF = 617656 := rfl; unfold CTRL_SP; omega)
      (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    exact (enum_getMem_of_mem_eq huC_mem _).trans hsp_m
  have hst_ok := ca_stack_off_ok (sp1 := sp - 1) (field := 8) (by omega) (by decide)
  have huE_ret : uEu.getMem (w6StackAddr heap (sp - 1) 8) = retPC := by
    unfold w6StackAddr
    rw [huE_ext _ hst_ok.1 hst_ok.2
      (by rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl, show W6_EUCLID_OFF = 617656 from rfl]; omega)
      (fun c hc => by
        rw [show W6_STACK_OFF = 512 from rfl, show W6_FRAME_WORDS = 16 from rfl]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_RA_SAVE]; omega))]
    exact (enum_getMem_of_mem_eq huC_mem _).trans hret_m
  obtain ⟨t, cRet, ht_pc, ht_28, ht_29, ht_30, hfwRet, ht_sp⟩ :=
    w6_sb_ret_at hs hkp hp hsp1 hsp6 uEu retPC huE_pc huE_28 huE_sp huE_ret hret_even
  have hb0_new_le : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
      Rp * enumTruePartial b_sq Rp μ bestX 0 s_eff := by
    have hDpos_eq : D stOut ⟨pos, by omega⟩ = D st0 ⟨pos, by omega⟩ := huE_D_out ⟨pos, by omega⟩ (Or.inl le_rfl)
    have hDpos_gt : (0 : ℝ) < ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) := by exact_mod_cast (hbdry.determinant ⟨pos, by omega⟩).1
    have hDout_nn : (0 : ℝ) ≤ ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) := by exact_mod_cast (huE_bdry.determinant ⟨pos + 1, by omega⟩).1.le
    have hD_id_R : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) * (g0 : ℝ) ^ 2 =
        ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) * (pNormQ : ℝ) := by
      have h := congrArg (Rat.cast (K := ℝ)) hD_id
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] using h
    have hg1 : (1 : ℝ) ≤ (g0 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (g0 : ℝ) := by exact_mod_cast hg0_1
      nlinarith only [this]
    rw [hDpos_eq, div_le_iff₀ hDpos_gt, ← hpNorm_eq]
    nlinarith only [hD_id_R, hg1, hDout_nn]
  have hspan_full : ∀ bound (hb1 : pos + s_len ≤ bound) (hb2 : bound ≤ n),
      BlockSubspaceSpan st0.b stOut.b pos (bound - pos) := fun bound hb1 hb2 => by
    refine ⟨huE_row_lo, fun r hr1 hr2 => ?_⟩
    obtain ⟨c, hc⟩ := huE_row_span bound (by omega) hb2 r (by omega)
    refine ⟨fun j => c ⟨j.1, by omega⟩, fun col => ?_⟩
    rw [hc col]
    refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b' _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  refine ⟨t, _, _, valsOut, stOut, (cJal.trans cEu).trans cRet, ht_pc,
    ht_28.trans huE_28, ht_29.trans huE_29,
    ht_30.trans (huE_30.trans (by simp only [uCall, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu30])),
    hfwRet.realizes huE_real hsp_lt, huE_view, huE_bdry, huE_const,
    fun a b ha hn' hba => huE_pre a b (by omega) hn' hba,
    hspan_full, huE_det, huE_mem,
    fun j hj => huE_D_out j (by rcases hj with h1 | h2; exact Or.inl h1; exact Or.inr (by omega)),
    hD_lt.le, ?_, ?_, ht_sp,
    fun sl hsl => (hfwRet.read_slot (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> decide) hsp_lt).trans
      ((huE_slots sl hsl).trans (enum_getMem_of_mem_eq huC_mem _)),
    fun off h1 h2 h3 => by
      have hne_sp : off ≠ CTRL_SP * 8 := by
        rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl|rfl|rfl|rfl|rfl <;> decide
        · have : W6_STACK_OFF = 512 := rfl; unfold CTRL_SP; omega
        · have : W6_CE_OFF = 9480 := rfl; unfold CTRL_SP; omega
      rw [hfwRet.read_w6 h1 h2 hne_sp hsp_lt]
      have hlt_eu : off < W6_EUCLID_OFF := by
        have : W6_EUCLID_OFF = 617656 := rfl; have : W6_LOGD_OFF = 1280 := rfl; have : W6_B_OFF = 10928 := rfl
        rcases h3 with h3 | ⟨_, h3b⟩ | ⟨_, h3b⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl|rfl|rfl|rfl|rfl <;> (simp only [CTRL_OUTER_T, CTRL_OUTER_I, CTRL_N, CTRL_HEAP, CTRL_PHASE]; omega)
        · omega
        · omega
      have hne_c : ∀ c ∈ ([CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_RA_SAVE] : List Nat), off ≠ c * 8 := by
        intro c hc
        rcases h3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 hc
          rcases h3 with rfl|rfl|rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · have : W6_STACK_OFF = 512 := rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_RA_SAVE]; omega)
        · have : W6_CE_OFF = 9480 := rfl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [CTRL_MODE, CTRL_RET_PC, CTRL_LOVASZ_RES, CTRL_TMP0, CTRL_TMP1, CTRL_RA_SAVE]; omega)
      exact (huE_ext off h1 h2 hlt_eu hne_c).trans (enum_getMem_of_mem_eq huC_mem _),
    by unfold W6_C_EUCLID; omega, by unfold W6_C_EUCLID; omega⟩
  · intro htopT
    have hp0 := htop_p0 htopT
    have hRp_eq : Rp = R0 := by dsimp only [Rp]; rw [hp0, pow_zero, div_one]
    have h19_11 : 1 + enumEllipSlack s_eff ≤ enumTopFactor s_eff := one_add_enumEllipSlack_le_topFactor s_eff
    rw [hRp_eq] at hb0_new_le
    rw [hp0, pow_zero, div_one] at htrue_le
    exact hb0_new_le.trans ((mul_le_mul_of_nonneg_left (htrue_le.trans h19_11) hR0.le).trans_eq (mul_comm _ _))
  · intro htopF
    have hs125 := hinner_125 htopF
    have herr125 : enumErrBound s_eff = 7 * (2 : ℝ) ^ (-23 : Int) := by unfold enumErrBound; rw [if_pos hs125]
    have h2err125 : 2 * enumErrBound s_eff = 7 * (2 : ℝ) ^ (-22 : Int) := by rw [herr125]; norm_num
    have hsl125 : enumEllipSlack s_eff = 5 * (2 : ℝ) ^ (-20 : Int) := enumEllipSlack_le125 hs125
    rw [herr125] at hbn_err; rw [hsl125] at htrue_le; rw [h2err125] at hcomp
    have hb_le_Rp : ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤ (1 + (1 : ℝ) / 16384) * Rp := by
      have h19 : (1 + 5 * (2 : ℝ) ^ (-20 : Int)) ≤ 1 + (1 : ℝ) / 16384 := by norm_num
      exact hb0_new_le.trans (by linarith only [mul_le_mul_of_nonneg_left (htrue_le.trans h19) hRp_pos.le])
    refine ca_inner_lift hbdry hs2 hs_le hstop hR0 (hdrop_tail htopF) (hshort_seff htopF) hb_le_Rp fun w hw_nz hw_le => ?_
    have hlam_ge := ca_lam_ge_drop hbdry hs2 (by omega) hR0 hR0_le_2b0 (hdrop_19 htopF) (pFin := pFin) w hw_nz
    have hlam_pos : 0 < (projectedNormSq st0.b pos (pos + s_eff) (fun u => w u.1) : ℝ) :=
      lt_of_lt_of_le (by positivity) hlam_ge
    have hdrop_lam : (2 : ℝ) ^ (-24 : Int) * (8 : ℝ) ^ 7 * Rp ≤ (projectedNormSq st0.b pos (pos + s_eff) (fun u => w u.1) : ℝ) ∨
        (2 ^ 52 : Nat) ≤ bestNorm := by
      rcases hinner_exit htopF with hp7 | h52
      · left; have h8eq : (8 : ℝ) ^ (7 : Nat) = (8 : ℝ) ^ pFin := by rw [hp7]
        rw [h8eq]; exact hlam_ge
      · exact Or.inr h52
    have hwn_le1 : enumTruePartial b_sq Rp μ w 0 s_eff ≤ 1 := by
      have hmul := enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_eff) hbdry (by omega) (by omega) hRp_pos w
      exact le_of_mul_le_mul_left (by rw [mul_one, hmul]; exact hw_le) hRp_pos
    have hcomp_w := hcomp w hw_nz hwn_le1
    have hrew_w : enumTruePartial b_sq Rp μ w 0 s_eff = (projectedNormSq st0.b pos (pos + s_eff) (fun u => w u.1) : ℝ) / Rp := by
      rw [← enumTruePartial_mul_eq_projectedNormSq (pos := pos) (s_eff := s_eff) hbdry (by omega) (by omega) hRp_pos w, mul_div_cancel_left₀ _ hRp_pos.ne']
    rw [hrew_w] at hcomp_w
    exact inner_exit_trueApproxSVP_of_euclid hRp_pos hlam_pos hdrop_lam hbn_err hcomp_w hb0_new_le

/-- Complete post-enumeration handler `6504..6546` → `retPC` (generalized so `hdrop_19` is only required when `isTop = false`):
runs `sb_chk_triv` + Patch-3 `B0_scaled` check + `w6_euclid128_at` (when strictly shorter) + `sb_ret`! -/
theorem w6_sb_chk_triv_and_insert_gen_at {maxDim S a b p k n pos s_len s_eff sp pFin bestNorm : Nat}
    {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_eff) (hs_le : s_eff ≤ s_len) (hs155 : s_eff ≤ 175)
    (hstop : pos + s_len ≤ n) (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6) (hpFin7 : pFin ≤ 7)
    (isTop : Bool) (htop_p0 : isTop = true → pFin = 0) (hinner_125 : isTop = false → s_eff ≤ 125)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    {R0 : ℝ} (hR0 : 0 < R0)
    {B_fin : Nat → Word} {M_hi M_lo : Nat → Nat → Word} {bestX : Nat → Int}
    (hpc : s.pc = pcAt 6504)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlPos : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hctrlSeff : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff)
    (hctrlTop : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_IS_TOP) = if isTop then 1#64 else 0#64)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hret_m : s.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hbn_lt : bestNorm ≤ enumBestInit s_eff)
    (hbn_m : s.getMem (w6Addr (w6Heap cfg p k a b) 104) = BitVec.ofNat 64 bestNorm)
    (hbx_m : ∀ l < s_eff, readBestX128 s (w6Heap cfg p k a b) l = bestX l)
    (hbx_nz : ∃ l < s_eff, bestX l ≠ 0)
    (hbx_bd : ∀ l < s_eff, |bestX l| < 2 ^ 114)
    (hinner_exit : isTop = false → pFin = 7 ∨ 2 ^ 52 ≤ bestNorm)
    (hdrop_tail : isTop = false → ∀ q (hq1 : s_eff ≤ q) (hq2 : q < s_len),
      (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤
        ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ))
    (hR0_le_2b0 : R0 ≤ 2 * (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)))
    (hshort_seff : isTop = false → ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧
      (projectedNormSq st0.b pos (pos + s_eff) (fun u => v u.1) : ℝ) ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0)
    (hdrop_19 : isTop = false → ∀ a' b' (hab : a' ≤ b') (hb : b' < s_eff),
      ((D st0 ⟨pos + a' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + a', by omega⟩ : Int) : ℝ) ≤
      (2 : ℝ) ^ (if s_eff ≤ 52 then 23 else if s_eff ≤ 172 then 20 else 21 : Nat) *
      (((D st0 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + b', by omega⟩ : Int) : ℝ)))
    (htOk : EnumTablesOk s_eff (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) B_fin M_hi M_lo)
    (htab : EnumTablesMem s (w6Heap cfg p k a b) s_eff B_fin M_hi M_lo)
    (hbn_err : |enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos)
      bestX 0 s_eff - (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ enumErrBound s_eff)
    (htrue_le : enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos)
      bestX 0 s_eff ≤ 1 + enumEllipSlack s_eff)
    (hcomp : ∀ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) →
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) v 0 s_eff ≤ 1 →
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) bestX 0 s_eff ≤
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) v 0 s_eff + 2 * enumErrBound s_eff) :
    let heap := w6Heap cfg p k a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      D stOut ⟨pos + 1, by omega⟩ ≤ D st0 ⟨pos + 1, by omega⟩ ∧
      (isTop = true →
        ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          enumTopFactor s_eff * R0) ∧
      (isTop = false → ∀ v : Fin s_len → Int, (∃ r : Fin s_len, v r ≠ 0) →
        ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
        (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
         (208 ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      stp ≤ W6_C_EUCLID + 2000 ∧ cy ≤ W6_C_EUCLID + 2000 := by
  intro heap
  let regs := some (w6ExtRegs cfg p k S a b)
  have hsp_lt := (hs.layout_facts hkp hp).2.2.2.1
  let b_sq : Nat → ℝ := caBSq st0 pos
  let μ : Nat → Nat → ℝ := caMu st0 pos
  let Rp : ℝ := R0 / (8 : ℝ) ^ pFin
  have hRp_pos : 0 < Rp := div_pos hR0 (by positivity)
  have hb0_eq : b_sq 0 = ((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ) := by
    simp only [b_sq, caBSq, Nat.add_zero, dif_pos (by omega : pos + 1 ≤ n)]
  have hs0 : 0 < s_eff := by omega
  have hb0_pos : 0 < b_sq 0 := htOk.hb_pos 0 hs0
  -- Now execute `6504..6537`: `sb_chk_triv_init` + `sb_chk_triv` + `sb_do_insert`!
  have cLdSe := w6_step_ld (regions := regs) (by decide) .x2 .x28 _
    (w6_code_solveBlock_p4_at cfg 6504 214 rfl (by decide) _ rfl) s hpc
    (addr := w6CtrlAddr heap CTRL_S_EFF) (val := BitVec.ofNat 64 s_eff)
    (by rw [hx28]; exact w6_ctrl_addr_eq heap CTRL_S_EFF (by decide))
    (hs.w6_rw hkp hp (off := CTRL_S_EFF * 8) (by decide) (by decide)) hctrlSeff
  let u1 := (s.setReg .x2 (BitVec.ofNat 64 s_eff)).setPC (pcAt 6505)
  have cInit := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6505)
    ca_triv_init (by decide) (w6_code_slice_solveBlock_p4 cfg 215 4 (by decide) _ ca_triv_init_eq) (by decide) u1 rfl
  obtain ⟨u2, hu2_def⟩ : ∃ u2 : State, u2 = (AluFast.execAluList u1 ca_triv_init).setPC (pcAt 6509) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u1 ca_triv_init).setPC (pcAt 6509)) _ _ at cInit; rw [← hu2_def] at cInit
  have hu2_mem : u2.mem = s.mem := by rw [hu2_def, mem_setPC, AluFast.mem_execAluList]; simp only [u1, mem_setPC, mem_setReg_eq]
  have hu2_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u2.getReg r = s.getReg r := fun r hr => by
    rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
    rcases hr with rfl|rfl|rfl <;> simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu2_2 : u2.getReg .x2 = BitVec.ofNat 64 s_eff := by
    rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide)]
    simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu2_3 : u2.getReg .x3 = w6BestXAddr heap 0 0 := by
    rw [hu2_def]; simp only [ca_triv_init, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
      AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
    simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]
    exact ca_bestx_base_eq heap
  have hu2_4 : u2.getReg .x4 = BitVec.ofNat 64 1 := by
    rw [hu2_def]; simp only [ca_triv_init, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
      AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  obtain ⟨u3, stTr, cyTr, cTr, hu3_mem, hu3_28, hu3_29, hu3_30, htriv_res, hstTr, hcyTr⟩ :=
    w6_sb_chk_triv_at hs hkp hp s_eff 1 (by omega) (by omega) bestX u2 (by rw [hu2_def, pc_setPC])
      hu2_2 hu2_3 hu2_4 (fun l hl => by unfold readBestX128; rw [enum_getMem_of_mem_eq hu2_mem, enum_getMem_of_mem_eq hu2_mem]; exact hbx_m l hl)
  have hu3_mem_s : u3.mem = s.mem := hu3_mem.trans hu2_mem
  have hu3_28' : u3.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := hu3_28.trans ((hu2_keep .x28 (Or.inl rfl)).trans hx28)
  have hu3_29' : u3.getReg .x29 = BitVec.ofNat 64 heap := hu3_29.trans ((hu2_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
  have hu3_30' : u3.getReg .x30 = s.getReg .x30 := hu3_30.trans (hu2_keep .x30 (Or.inr (Or.inr rfl)))
  have hcy_ti : AluFast.aluCycles ca_triv_init = 4 ∧ ca_triv_init.length = 4 := ⟨by decide, rfl⟩
  rcases htriv_res with ⟨hu3_pc, hall0⟩ | ⟨hu3_pc, _⟩
  · -- Branch 1: `bestX` is trivial (`bestX l = 0` for all `l ≥ 1`, so `|bestX 0| ≥ 1`) ⇒ `b_sq 0 / Rp ≤ enumTruePartial bestX`!
    have hbx0_nz : bestX 0 ≠ 0 := by
      obtain ⟨l, hl, hnz⟩ := hbx_nz
      by_cases hl0 : l = 0
      · subst hl0; exact hnz
      · exact absurd (hall0 l (by omega) hl) hnz
    have hb0_le_true : b_sq 0 / Rp ≤ enumTruePartial b_sq Rp μ bestX 0 s_eff := by
      unfold enumTruePartial
      have hsingle := Finset.single_le_sum
        (f := fun r => (b_sq r / Rp) * (enumTrueResidual μ bestX r s_eff) ^ 2)
        (fun r hr => mul_nonneg (div_nonneg (htOk.hb_pos r (Finset.mem_Ico.mp hr).2).le hRp_pos.le) (sq_nonneg _))
        (Finset.mem_Ico.mpr ⟨Nat.zero_le 0, hs0⟩)
      refine le_trans ?_ hsingle
      have hres0 : enumTrueResidual μ bestX 0 s_eff = (bestX 0 : ℝ) := by
        unfold enumTrueResidual
        have h0 : ∑ j ∈ Finset.Ico 1 s_eff, μ j 0 * (bestX j : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj => by have hj' := Finset.mem_Ico.mp hj; rw [hall0 j hj'.1 hj'.2, Int.cast_zero, mul_zero]
        rw [h0, add_zero]
      rw [hres0]
      have h1 : (1 : ℝ) ≤ (bestX 0 : ℝ) ^ 2 := by
        have : (1 : Int) ≤ (bestX 0) ^ 2 := by rcases lt_or_gt_of_ne hbx0_nz with h | h <;> nlinarith only [h]
        exact_mod_cast this
      have hpos : 0 ≤ b_sq 0 / Rp := div_nonneg hb0_pos.le hRp_pos.le
      nlinarith only [h1, hpos]
    obtain ⟨t, cRet, hpost⟩ := ca_skip_ret hs hkp hp hs2 hs_le hstop hsp1 hsp6 isTop hinner_125 st0 vals s u3 retPC hR0
      hsp_m hret_m hret_even hreal hview hbdry hconst hred0 hinner_exit hdrop_tail hR0_le_2b0 hshort_seff hdrop_19
      hbn_err htrue_le hcomp hu3_pc hu3_mem_s hu3_28' hu3_29' hu3_30'
      (fun htopT => by
        rw [← hb0_eq]
        have hp0 := htop_p0 htopT
        have hRp_eq : Rp = R0 := by dsimp only [Rp]; rw [hp0, pow_zero, div_one]
        have h19 : 1 + enumEllipSlack s_eff ≤ enumTopFactor s_eff := one_add_enumEllipSlack_le_topFactor s_eff
        rw [hRp_eq] at hb0_le_true
        rw [hp0, pow_zero, div_one] at htrue_le
        exact (div_le_iff₀ hR0).mp (hb0_le_true.trans (htrue_le.trans h19)))
      (fun htopF => by
        rw [← hb0_eq]
        have hs125 := hinner_125 htopF
        have herr125 : enumErrBound s_eff = 7 * (2 : ℝ) ^ (-23 : Int) := by unfold enumErrBound; rw [if_pos hs125]
        change (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq 0 / Rp) - (2 : ℝ) ^ (-56 : Int) ≤
          (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) + (2 : ℝ) ^ (-20 : Int)
        have hhi : enumTruePartial b_sq Rp μ bestX 0 s_eff - (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ 7 * (2 : ℝ) ^ (-23 : Int) :=
          herr125 ▸ (abs_le.mp hbn_err).2
        have h1 : (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq 0 / Rp) ≤ b_sq 0 / Rp := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (-54 : Int) * (b_sq 0 / Rp) := mul_nonneg (by positivity) (div_nonneg hb0_pos.le hRp_pos.le)
          rw [sub_mul, one_mul]; linarith only [this]
        have htol : 7 * (2 : ℝ) ^ (-23 : Int) ≤ (2 : ℝ) ^ (-20 : Int) + (2 : ℝ) ^ (-56 : Int) := by norm_num
        linarith only [h1, hb0_le_true, hhi, htol])
    exact ⟨t, _, _, vals, st0, ((cLdSe.trans cInit).trans cTr).trans cRet, hpost.1, hpost.2.1, hpost.2.2.1,
      hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1,
      hpost.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.1,
      hpost.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      by unfold W6_C_EUCLID; omega, by unfold W6_C_EUCLID; omega⟩
  · -- Branch 2 (`6518 = sb_do_insert`): inspect `B[0]` exponent & `B0_scaled`!
    have cB0p := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6518)
      ca_ins_b0ptr (by decide) (w6_code_slice_solveBlock_p4 cfg 228 3 (by decide) _ ca_ins_b0ptr_eq) (by decide) u3 hu3_pc
    obtain ⟨u4, hu4_def⟩ : ∃ u4 : State, u4 = (AluFast.execAluList u3 ca_ins_b0ptr).setPC (pcAt 6521) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u3 ca_ins_b0ptr).setPC (pcAt 6521)) _ _ at cB0p; rw [← hu4_def] at cB0p
    have hu4_mem : u4.mem = s.mem := by rw [hu4_def, mem_setPC, AluFast.mem_execAluList, hu3_mem_s]
    have hu4_3 : u4.getReg .x3 = w6BAddr heap 0 := by
      rw [hu4_def]; simp only [ca_ins_b0ptr, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, hu3_28']
      exact ca_b_base_eq heap
    have hu4_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u4.getReg r = u3.getReg r := fun r hr => by
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
    have hbok0 := ca_b_off_ok (idx := 0) (by decide)
    have cLdB0 := w6_step_ld (regions := regs) (by decide) .x4 .x3 _
      (w6_code_solveBlock_p4_at cfg 6521 231 rfl (by decide) _ rfl) u4 (by rw [hu4_def, pc_setPC])
      (addr := w6BAddr heap 0) (val := B_fin 0)
      (by rw [hu4_3, signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      (hs.w6_rw hkp hp hbok0.1 hbok0.2) ((enum_getMem_of_mem_eq hu4_mem _).trans (htab.1 0 (by omega)))
    let u5 := (u4.setReg .x4 (B_fin 0)).setPC (pcAt 6522)
    have cExp := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6522)
      ca_ins_exp (by decide) (w6_code_slice_solveBlock_p4 cfg 232 3 (by decide) _ ca_ins_exp_eq) (by decide) u5 rfl
    obtain ⟨u6, hu6_def⟩ : ∃ u6 : State, u6 = (AluFast.execAluList u5 ca_ins_exp).setPC (pcAt 6525) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u5 ca_ins_exp).setPC (pcAt 6525)) _ _ at cExp; rw [← hu6_def] at cExp
    have hu6_mem : u6.mem = s.mem := by rw [hu6_def, mem_setPC, AluFast.mem_execAluList]; simp only [u5, mem_setPC, mem_setReg_eq, hu4_mem]
    have hu6_4 : u6.getReg .x4 = B_fin 0 := by
      rw [hu6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x4 (by decide)]
      simp only [u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    let eWord : Word := (B_fin 0 &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968)
    have hu6_5 : u6.getReg .x5 = eWord := by
      rw [hu6_def]; simp only [ca_ins_exp, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]
      simp only [u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, eWord]
    have hu6_6 : u6.getReg .x6 = 1#64 := by
      rw [hu6_def]; simp only [ca_ins_exp, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
    have hu6_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u6.getReg r = u3.getReg r := fun r hr => by
      rw [hu6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
      rcases hr with rfl|rfl|rfl <;> (simp only [u5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_keep _ (by simp))
    have he_int : eWord.toInt = unpackB56Exp (B_fin 0) := rfl
    have hexp_rng := htOk.exp_range (k := 0) hs0
    have hcy_ins1 : AluFast.aluCycles ca_ins_b0ptr = 3 ∧ ca_ins_b0ptr.length = 3 ∧
        AluFast.aluCycles ca_ins_exp = 3 ∧ ca_ins_exp.length = 3 := ⟨by decide, rfl, by decide, rfl⟩
    have cTo6 := ((((cLdSe.trans cInit).trans cTr).trans cB0p).trans cLdB0).trans cExp
    by_cases he1 : 1 ≤ unpackB56Exp (B_fin 0)
    · -- `exp(B[0]) ≥ 1` ⇒ `unpackB56Val B[0] ≥ 2` ⇒ `b_sq 0 / Rp > 1.99 > 1 + 2^{-19} ≥ enumTruePartial bestX`!
      have cBr1 := w6_step_bge_ge (regions := regs) (target := 6537) (by decide) .x5 .x6 _
        (w6_code_solveBlock_p4_at cfg 6525 235 rfl (by decide) _ rfl) u6 (by rw [hu6_def, pc_setPC])
        (by rw [hu6_5, hu6_6]; exact ca_bge_slt_false he_int he1) (by decide)
      have hdecR : enumTruePartial b_sq Rp μ bestX 0 s_eff < b_sq 0 / Rp :=
        ca_decR_of_exp_ge1 (htOk.hB_ne 0 hs0) (htOk.hB_m 0 hs0) he1 htrue_le (htOk.hB_hi 0 hs0)
      obtain ⟨t, stI, cyI, valsOut, stOut, cIns, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10,
        hp11, hp12, hp13, hp14, hp15, hp16, hp17, hp18, hp19, hstI, hcyI⟩ := ca_insert_ret hs hkp hp hn hs2 hs_le hs155 hstop hsp1 hsp6
        isTop htop_p0 hinner_125 st0 vals s (u6.setPC (pcAt 6537)) retPC hR0 hslot2 hctrlN hctrlPos hctrlSeff hsp_m hret_m hret_even
        hreal hview hbdry hconst hred0 hbx_m hbx_nz hbx_bd hinner_exit hdrop_tail hR0_le_2b0 hshort_seff hdrop_19
        htOk hbn_err htrue_le hcomp rfl
        ((mem_setPC _ _).trans hu6_mem) ((getReg_setPC _ _ _).trans ((hu6_keep .x28 (Or.inl rfl)).trans hu3_28'))
        ((getReg_setPC _ _ _).trans ((hu6_keep .x29 (Or.inr (Or.inl rfl))).trans hu3_29'))
        ((getReg_setPC _ _ _).trans ((hu6_keep .x30 (Or.inr (Or.inr rfl))).trans hu3_30')) (by rwa [← hb0_eq])
      exact ⟨t, _, _, valsOut, stOut, (cTo6.trans cBr1).trans cIns, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10,
        hp11, hp12, hp13, hp14, hp15, hp16, hp17, hp18, hp19,
        by rw [hcy_ti.2, hcy_ins1.2.1, hcy_ins1.2.2.2]; exact ca_cyc_ins1 hs155 hstTr hstI,
        by rw [hcy_ti.1, hcy_ins1.1, hcy_ins1.2.2.1]; exact ca_cyc_ins1 hs155 hcyTr hcyI⟩
    · -- `-21 ≤ exp(B[0]) ≤ 0` ⇒ compute `B0_scaled` (`6526..6536`)!
      have he0 : unpackB56Exp (B_fin 0) ≤ 0 := Int.lt_add_one_iff.mp (not_le.mp he1)
      have cBr1 := w6_step_bge_lt (regions := regs) (by decide) .x5 .x6 _
        (w6_code_solveBlock_p4_at cfg 6525 235 rfl (by decide) _ rfl) u6 (by rw [hu6_def, pc_setPC])
        (by rw [hu6_5, hu6_6]; exact ca_bge_slt_true he_int he0)
      have cM56 := w6_step_addi (regions := regs) (by decide) .x6 .x0 _
        (w6_code_solveBlock_p4_at cfg 6526 236 rfl (by decide) _ rfl) (u6.setPC (pcAt 6526)) rfl
        (val := signExtend12 (BitVec.ofNat 12 4040)) (by rw [getReg_setPC, getReg_x0, BitVec.zero_add])
      let u7 := ((u6.setPC (pcAt 6526)).setReg .x6 (signExtend12 (BitVec.ofNat 12 4040))).setPC (pcAt 6527)
      have cBr2 := w6_step_blt_ge (regions := regs) (by decide) .x5 .x6 _
        (w6_code_solveBlock_p4_at cfg 6527 237 rfl (by decide) _ rfl) u7 rfl
        (by simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_5]
            exact ca_blt_m56_false he_int hexp_rng.1)
      have cSc := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 6528)
        ca_ins_scale (by decide) (w6_code_slice_solveBlock_p4 cfg 238 4 (by decide) _ ca_ins_scale_eq) (by decide) (u7.setPC (pcAt 6528)) rfl
      obtain ⟨u8, hu8_def⟩ : ∃ u8 : State, u8 = (AluFast.execAluList (u7.setPC (pcAt 6528)) ca_ins_scale).setPC (pcAt 6532) := ⟨_, rfl⟩
      change Cps _ _ _ ((AluFast.execAluList (u7.setPC (pcAt 6528)) ca_ins_scale).setPC (pcAt 6532)) _ _ at cSc; rw [← hu8_def] at cSc
      have hu8_mem : u8.mem = s.mem := by rw [hu8_def, mem_setPC, AluFast.mem_execAluList]; simp only [u7, mem_setPC, mem_setReg_eq, hu6_mem]
      have hu8_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u8.getReg r = u3.getReg r := fun r hr => by
        rw [hu8_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
        rcases hr with rfl|rfl|rfl <;> (simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu6_keep _ (by simp))
      let b0Scaled : Word := ((B_fin 0 >>> 8) <<< 1) >>> (0#64 - eWord).toNat
      have hu8_6 : u8.getReg .x6 = b0Scaled := by
        rw [hu8_def]; simp only [ca_ins_scale, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
          AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte,
          show (BitVec.ofNat 6 8).toNat = 8 from rfl, show (BitVec.ofNat 6 1).toNat = 1 from rfl]
        simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu6_4, hu6_5, b0Scaled]
        have hsh_lt64 : (0#64 - eWord).toNat < 64 := ca_sh_lt64 (B_fin 0) hexp_rng.1 he0
        rw [Nat.mod_eq_of_lt hsh_lt64]
      have cLdBn := w6_step_ld (regions := regs) (by decide) .x4 .x28 _
        (w6_code_solveBlock_p4_at cfg 6532 242 rfl (by decide) _ rfl) u8 (by rw [hu8_def, pc_setPC])
        (addr := w6CtrlAddr heap CTRL_BEST_NORM) (val := BitVec.ofNat 64 bestNorm)
        (by rw [hu8_keep .x28 (Or.inl rfl), hu3_28']; exact w6_ctrl_addr_eq heap CTRL_BEST_NORM (by decide))
        (hs.w6_rw hkp hp (off := CTRL_BEST_NORM * 8) (by decide) (by decide)) ((enum_getMem_of_mem_eq hu8_mem _).trans hbn_m)
      let u9 := (u8.setReg .x4 (BitVec.ofNat 64 bestNorm)).setPC (pcAt 6533)
      obtain ⟨u10, stT, cyT, cAddTol, hu10_pc, hu10_mem9, hu10_4, hu10_keep9, hstT, hcyT⟩ :=
        w6_sb_add_tol_at (bestNorm := bestNorm) (s_eff := s_eff) hs hkp hp hs155 isTop u9 rfl
          (by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
          (by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hu8_keep .x28 (Or.inl rfl)).trans hu3_28')
          (by simp only [u9, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu8_mem _).trans hctrlTop)
          (by simp only [u9, getMem_setPC, getMem_setReg]; exact (enum_getMem_of_mem_eq hu8_mem _).trans hctrlSeff)
      have hu10_mem : u10.mem = s.mem := hu10_mem9.trans (by simp only [u9, mem_setPC, mem_setReg_eq, hu8_mem])
      have hu10_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u10.getReg r = u3.getReg r := fun r hr => by
        rw [hu10_keep9 r (Or.inr hr)]
        rcases hr with rfl|rfl|rfl <;> (simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu8_keep _ (by simp))
      have hu10_6 : u10.getReg .x6 = b0Scaled := by
        rw [hu10_keep9 .x6 (Or.inl rfl)]
        simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu8_6]
      have hsc_spec := w6_b0_scale_spec (B_fin 0) (htOk.hB_ne 0 hs0) (htOk.hB_m 0 hs0) (by linarith only [hexp_rng.1]) he0
      have hcy_ins2 : AluFast.aluCycles ca_ins_scale = 4 ∧ ca_ins_scale.length = 4 := ⟨by decide, rfl⟩
      have cTo10 := (((((cTo6.trans cBr1).trans cM56).trans cBr2).trans cSc).trans cLdBn).trans cAddTol
      have hult_eq : BitVec.ult (BitVec.ofNat 64 (bestNorm + enumTolNat isTop s_eff)) b0Scaled =
          decide (bestNorm + enumTolNat isTop s_eff < b0Scaled.toNat) := by
        rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ca_bn_add_tol_lt isTop hbn_lt)]
      by_cases hskip_c : b0Scaled.toNat ≤ bestNorm + enumTolNat isTop s_eff
      · -- Skip Euclid (`6536 → 6538`)!
        have cBr3 := w6_step_bgeu_ge (regions := regs) (target := 6538) (by decide) .x4 .x6 _
          (w6_code_solveBlock_p4_at cfg 6536 246 rfl (by decide) _ rfl) u10 hu10_pc
          (by rw [hu10_4, hu10_6, hult_eq]; exact decide_eq_false (not_lt.mpr hskip_c)) (by decide)
        have hskip_ineq : (1 - (2 : ℝ) ^ (-54 : Int)) * (b_sq 0 / Rp) - (2 : ℝ) ^ (-56 : Int) ≤
            (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int) +
            (if isTop then (if s_eff ≤ 172 then 70 * (2 : ℝ) ^ (-16 : Int) else (2 : ℝ) ^ (-7 : Int)) else (2 : ℝ) ^ (-20 : Int)) :=
          ca_skip_ineq_of_le isTop s_eff (htOk.hB_lo 0 hs0) hsc_spec.1 hskip_c
        obtain ⟨t, cRet, hpost⟩ := ca_skip_ret hs hkp hp hs2 hs_le hstop hsp1 hsp6 isTop hinner_125 st0 vals s (u10.setPC (pcAt 6538)) retPC hR0
          hsp_m hret_m hret_even hreal hview hbdry hconst hred0 hinner_exit hdrop_tail hR0_le_2b0 hshort_seff hdrop_19
          hbn_err htrue_le hcomp rfl
          ((mem_setPC _ _).trans hu10_mem) ((getReg_setPC _ _ _).trans ((hu10_keep .x28 (Or.inl rfl)).trans hu3_28'))
          ((getReg_setPC _ _ _).trans ((hu10_keep .x29 (Or.inr (Or.inl rfl))).trans hu3_29'))
          ((getReg_setPC _ _ _).trans ((hu10_keep .x30 (Or.inr (Or.inr rfl))).trans hu3_30'))
          (fun htopT => by
            rw [← hb0_eq]
            have hp0 := htop_p0 htopT
            have hRp_eq : Rp = R0 := by dsimp only [Rp]; rw [hp0, pow_zero, div_one]
            rw [htopT, if_pos rfl, hRp_eq] at hskip_ineq
            exact ca_skip_top_of_ineq hR0 hbn_lt hskip_ineq)
          (fun htopF => by rw [htopF, if_neg (by decide)] at hskip_ineq; rwa [← hb0_eq])
        exact ⟨t, _, _, vals, st0, (cTo10.trans cBr3).trans cRet, hpost.1, hpost.2.1, hpost.2.2.1,
          hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1,
          hpost.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.1,
          hpost.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          by rw [hcy_ti.2, hcy_ins1.2.1, hcy_ins1.2.2.2, hcy_ins2.2]; exact ca_cyc_skip2 hs155 hstTr hstT,
          by rw [hcy_ti.1, hcy_ins1.1, hcy_ins1.2.2.1, hcy_ins2.1]; exact ca_cyc_skip2 hs155 hcyTr hcyT⟩
      · -- Strict improvement ⇒ call `fn_euclid128` (`6537`)!
        have hlt_sc : bestNorm + enumTolNat isTop s_eff < b0Scaled.toNat := not_le.mp hskip_c
        have cBr3 := w6_step_bgeu_lt (regions := regs) (by decide) .x4 .x6 _
          (w6_code_solveBlock_p4_at cfg 6536 246 rfl (by decide) _ rfl) u10 hu10_pc
          (by rw [hu10_4, hu10_6, hult_eq]; exact decide_eq_true hlt_sc)
        have hdecR : enumTruePartial b_sq Rp μ bestX 0 s_eff < b_sq 0 / Rp :=
          ca_decR_of_exp_le0 isTop hinner_125 (htOk.hB_ne 0 hs0) he0 (div_nonneg hb0_pos.le hRp_pos.le)
            (htOk.hB_lo 0 hs0) (htOk.hB_hi 0 hs0) hbn_err hsc_spec.2 hlt_sc
        obtain ⟨t, stI, cyI, valsOut, stOut, cIns, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10,
          hp11, hp12, hp13, hp14, hp15, hp16, hp17, hp18, hp19, hstI, hcyI⟩ := ca_insert_ret hs hkp hp hn hs2 hs_le hs155 hstop hsp1 hsp6
          isTop htop_p0 hinner_125 st0 vals s (u10.setPC (pcAt 6537)) retPC hR0 hslot2 hctrlN hctrlPos hctrlSeff hsp_m hret_m hret_even
          hreal hview hbdry hconst hred0 hbx_m hbx_nz hbx_bd hinner_exit hdrop_tail hR0_le_2b0 hshort_seff hdrop_19
          htOk hbn_err htrue_le hcomp rfl
          ((mem_setPC _ _).trans hu10_mem) ((getReg_setPC _ _ _).trans ((hu10_keep .x28 (Or.inl rfl)).trans hu3_28'))
          ((getReg_setPC _ _ _).trans ((hu10_keep .x29 (Or.inr (Or.inl rfl))).trans hu3_29'))
          ((getReg_setPC _ _ _).trans ((hu10_keep .x30 (Or.inr (Or.inr rfl))).trans hu3_30')) (by rwa [← hb0_eq])
        exact ⟨t, _, _, valsOut, stOut, (cTo10.trans cBr3).trans cIns, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10,
          hp11, hp12, hp13, hp14, hp15, hp16, hp17, hp18, hp19,
          by rw [hcy_ti.2, hcy_ins1.2.1, hcy_ins1.2.2.2, hcy_ins2.2]; exact ca_cyc_ins2 hs155 hstTr hstT hstI,
          by rw [hcy_ti.1, hcy_ins1.1, hcy_ins1.2.2.1, hcy_ins2.1]; exact ca_cyc_ins2 hs155 hcyTr hcyT hcyI⟩


#print axioms w6_sb_chk_triv_and_insert_gen_at

/-- Complete post-enumeration handler `6504..6546` → `retPC`:
runs `sb_chk_triv` + Patch-3 `B0_scaled` check + `w6_euclid128_at` (when strictly shorter) + `sb_ret`! -/
theorem w6_sb_chk_triv_and_insert_at {maxDim S a b p k n pos s_len s_eff sp pFin bestNorm : Nat}
    {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn : n ≤ 1024) (hs2 : 2 ≤ s_eff) (hs_le : s_eff ≤ s_len) (hs155 : s_eff ≤ 175)
    (hstop : pos + s_len ≤ n) (hsp1 : 1 ≤ sp) (hsp6 : sp ≤ 6) (hpFin7 : pFin ≤ 7)
    (isTop : Bool) (htop_p0 : isTop = true → pFin = 0) (hinner_125 : isTop = false → s_eff ≤ 125)
    (st0 : Core.State n n) (vals : Heap) (s : State) (retPC : Word)
    {R0 : ℝ} (hR0 : 0 < R0)
    {B_fin : Nat → Word} {M_hi M_lo : Nat → Nat → Word} {bestX : Nat → Int}
    (hpc : s.pc = pcAt 6504)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hslot2 : s.getMem (slotAddress (w6Heap cfg p k a b) 2) = BitVec.ofNat 64 n)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hctrlPos : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hctrlSeff : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_S_EFF) = BitVec.ofNat 64 s_eff)
    (hctrlTop : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_IS_TOP) = if isTop then 1#64 else 0#64)
    (hsp_m : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_SP) = BitVec.ofNat 64 sp)
    (hret_m : s.getMem (w6StackAddr (w6Heap cfg p k a b) (sp - 1) 8) = retPC)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hview : Controller64.NativeView (project vals) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals)
    (hred0 : PrefixSizeReduced st0.b (pos + s_len))
    (hbn_lt : bestNorm ≤ enumBestInit s_eff)
    (hbn_m : s.getMem (w6Addr (w6Heap cfg p k a b) 104) = BitVec.ofNat 64 bestNorm)
    (hbx_m : ∀ l < s_eff, readBestX128 s (w6Heap cfg p k a b) l = bestX l)
    (hbx_nz : ∃ l < s_eff, bestX l ≠ 0)
    (hbx_bd : ∀ l < s_eff, |bestX l| < 2 ^ 114)
    (hinner_exit : isTop = false → pFin = 7 ∨ 2 ^ 52 ≤ bestNorm)
    (hdrop_tail : isTop = false → ∀ q (hq1 : s_eff ≤ q) (hq2 : q < s_len),
      (1 - (2 : ℝ) ^ (-159 : Int)) * R0 ≤
        ((D st0 ⟨pos + q + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + q, by omega⟩ : Int) : ℝ))
    (hR0_le_2b0 : R0 ≤ 2 * (((D st0 ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos, by omega⟩ : Int) : ℝ)))
    (hshort_seff : isTop = false → ∃ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) ∧
      (projectedNormSq st0.b pos (pos + s_eff) (fun u => v u.1) : ℝ) ≤ (1 - (2 : ℝ) ^ (-159 : Int)) * R0)
    (hdrop_19 : ∀ a' b' (hab : a' ≤ b') (hb : b' < s_eff),
      ((D st0 ⟨pos + a' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + a', by omega⟩ : Int) : ℝ) ≤
      (2 : ℝ) ^ (if s_eff ≤ 52 then 23 else if s_eff ≤ 172 then 20 else 21 : Nat) *
      (((D st0 ⟨pos + b' + 1, by omega⟩ : Int) : ℝ) / ((D st0 ⟨pos + b', by omega⟩ : Int) : ℝ)))
    (htOk : EnumTablesOk s_eff (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) B_fin M_hi M_lo)
    (htab : EnumTablesMem s (w6Heap cfg p k a b) s_eff B_fin M_hi M_lo)
    (hbn_err : |enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos)
      bestX 0 s_eff - (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ enumErrBound s_eff)
    (htrue_le : enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos)
      bestX 0 s_eff ≤ 1 + enumEllipSlack s_eff)
    (hcomp : ∀ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) →
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) v 0 s_eff ≤ 1 →
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) bestX 0 s_eff ≤
      enumTruePartial (caBSq st0 pos) (R0 / (8 : ℝ) ^ pFin) (caMu st0 pos) v 0 s_eff + 2 * enumErrBound s_eff) :
    let heap := w6Heap cfg p k a b
    ∃ t stp cy valsOut stOut,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t stp cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      Realizes t heap valsOut ∧
      Controller64.NativeView (project valsOut) stOut ∧
      TargetBounds.Boundary stOut ∧
      CellLovasz64.Constants valsOut ∧
      PrefixSizeReduced stOut.b (pos + s_len) ∧
      (∀ bound (hb1 : pos + s_len ≤ bound) (hb2 : bound ≤ n), BlockSubspaceSpan st0.b stOut.b pos (bound - pos)) ∧
      Hex.GramSchmidt.Int.gramDet stOut.b n le_rfl = Hex.GramSchmidt.Int.gramDet st0.b n le_rfl ∧
      (∀ v, Hex.Matrix.memLattice stOut.b v ↔ Hex.Matrix.memLattice st0.b v) ∧
      (∀ j : Fin (n + 1), (j.1 ≤ pos ∨ pos + s_len ≤ j.1) → D stOut j = D st0 j) ∧
      D stOut ⟨pos + 1, by omega⟩ ≤ D st0 ⟨pos + 1, by omega⟩ ∧
      (isTop = true →
        ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          enumTopFactor s_eff * R0) ∧
      (isTop = false → ∀ v : Fin s_len → Int, (∃ r : Fin s_len, v r ≠ 0) →
        ((D stOut ⟨pos + 1, by omega⟩ : Int) : ℝ) / ((D stOut ⟨pos, by omega⟩ : Int) : ℝ) ≤
          (1 + (1 : ℝ) / 16384) * (projectedNormSq st0.b pos (pos + s_len) (fun u => v ⟨u.1, by omega⟩) : ℝ)) ∧
      t.getMem (w6CtrlAddr heap CTRL_SP) = BitVec.ofNat 64 (sp - 1) ∧
      (∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot)) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off % 8 = 0 →
        (off ∈ ([CTRL_OUTER_T * 8, CTRL_OUTER_I * 8, CTRL_N * 8, CTRL_HEAP * 8, CTRL_PHASE * 8] : List Nat) ∨
         (208 ≤ off ∧ off < W6_LOGD_OFF) ∨ (W6_CE_OFF ≤ off ∧ off < W6_B_OFF)) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      stp ≤ W6_C_EUCLID + 2000 ∧ cy ≤ W6_C_EUCLID + 2000 :=
  w6_sb_chk_triv_and_insert_gen_at hs hkp hp hn hs2 hs_le hs155 hstop hsp1 hsp6 hpFin7
    isTop htop_p0 hinner_125 st0 vals s retPC hR0 hpc hx28 hx29 hslot2 hctrlN hctrlPos
    hctrlSeff hctrlTop hsp_m hret_m hret_even hreal hview hbdry hconst hred0 hbn_lt hbn_m
    hbx_m hbx_nz hbx_bd hinner_exit hdrop_tail hR0_le_2b0 hshort_seff (fun _ => hdrop_19)
    htOk htab hbn_err htrue_le hcomp

#print axioms w6_sb_chk_triv_and_insert_at

end HermiteSVP.W6.CoroutineA
