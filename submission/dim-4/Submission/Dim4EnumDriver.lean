import Submission.Dim4EnumDriverK3
import Submission.Dim4EnumDriverK4

/-! Top-level `run_lll_done_and_enum` (`idx = 281..347`, ≤ 1,620,000 steps/cycles). -/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem pc_jal_281_500 :
    BitVec.ofNat 64 (4096 + 4 * 281) + signExtend21 (876 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 500) := by decide
private theorem pc_beq_293_323 :
    BitVec.ofNat 64 (4096 + 4 * 293) + signExtend13 (120 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 323) := by decide
private theorem pc_beq_295_306 :
    BitVec.ofNat 64 (4096 + 4 * 295) + signExtend13 (44 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 306) := by decide
private theorem mem_exec_jal_d (s : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr s (.JAL rd imm)).mem = s.mem := by cases rd <;> rfl
private theorem getReg_exec_jal_ne_d (s : State) (rd : Reg) (imm : BitVec 21) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.JAL rd imm)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_ld_ne_d (s : State) (rd rs1 : Reg) (off : BitVec 12) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.LD rd rs1 off)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem mem_exec_beq_d (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_beq_d (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem pc_exec_addi_d (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_exec_ld_d (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_ld_d (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).mem = s.mem := by cases rd <;> rfl
private theorem getReg_exec_addi_ne_d (s : State) (rd rs1 : Reg) (imm : BitVec 12) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem mem_exec_addi_d (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem getReg_x0_d (s : State) : s.getReg .x0 = 0#64 := rfl
private theorem rdW_of_mem_eq_d {s s' : State} (h : s'.mem = s.mem) (a : Nat) :
    rdW s' a = rdW s a := by simp only [rdW, MachineState.getMem, h]
private theorem bv64_toInt_ofInt_d (z : Int) (hlo : -2 ^ 63 ≤ z) (hhi : z < 2 ^ 63) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]; omega

theorem run_lll_done_and_enum {regions : MemoryRegions} {p k sb : Nat}
    {B : Fin k → Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 281))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hB : HasB s k B) (hdet : (Matrix.of B).det ≠ 0)
    (hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ))
    (hdiag : ∀ i : Fin k, gramMat B i i ≤ 2 ^ 37)
    (hlov : ∀ u : Nat, 1 ≤ u → u < k →
      3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2))
    (hred : ∀ i j : Nat, j < i → i < k → |2 * bLam (gramMat B) i j| ≤ bD (gramMat B) (j + 1)) :
    let G := gramMat B
    ∃ (bx : Fin k → Int) (s' : State),
      GuardedRunsLe regions image s s' 1620000 1620000 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 348) ∧
      HasB s' k B ∧ HasBestX s' sb k bx ∧ bx ≠ 0 ∧ (∀ j, |bx j| ≤ 5) ∧
      (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s'.getReg r = s.getReg r) ∧
      (if h4 : k = 4 then qform G bx ^ 4 ≤ 4 * (Matrix.of B).det ^ 2
       else if h3 : k = 3 then qform G bx ^ 3 ≤ 2 * (Matrix.of B).det ^ 2
       else 3 * qform G bx ^ 2 ≤ 4 * (Matrix.of B).det ^ 2) := by
  intro G
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align; have hsbb := hsb.sb_eq
  have hB_lo : BBase + 8 * (k * k) ≤ sb := by
    have := hsb.lo; unfold outAddr outBase riscvDimensionOutputBase inputBytes at this
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    rw [iw] at this; unfold BBase; omega
  -- 281: JAL ra, bareiss_gs
  let s0 := execInstrBr s (.JAL .x1 876)
  have r281 := b_pure (regions := regions) s 281 _ (by decide) hpc dec_281
  have ps0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 500) := by
    dsimp only [s0, execInstrBr, MachineState.setPC]; rw [hpc]; exact pc_jal_281_500
  have hra0 : s0.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 282) := by
    dsimp [s0, execInstrBr]; simp only [MachineState.getReg_setPC]
    exact b_pc_adv s 281 hpc
  obtain ⟨s1, rbg, ps1, hB1, hG1, hD1, hL1, _, _, hs7_1, hs8_1, hs9_1, hs10_1, hs11_1⟩ :=
    run_bareiss_gs (regions := regions) s0 ⟨by omega, hk.2⟩ hkp hp hsb hperm ps0
      ((getReg_exec_jal_ne_d _ _ _ (by decide)).trans hs7)
      ((getReg_exec_jal_ne_d _ _ _ (by decide)).trans hs8)
      ((getReg_exec_jal_ne_d _ _ _ (by decide)).trans hs9)
      ((getReg_exec_jal_ne_d _ _ _ (by decide)).trans hs10)
      ((getReg_exec_jal_ne_d _ _ _ (by decide)).trans hs11)
      (hB.of_eq fun a _ _ => rdW_of_mem_eq_d (mem_exec_jal_d ..) a) hdet hgs hdiag
  have ps1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * 282) := by
    rw [ps1, hra0]; exact even_pc_mask (by omega) (by omega)
  -- 282..291: BESTX := [1,0,0,0], s2 := G[0][0], X := [0,0,0,0]
  let t1 := execInstrBr s1 (.ADDI .x5 .x0 1)
  have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 283) := (pc_exec_addi_d ..).trans (b_pc_adv s1 282 ps1')
  have r282 := b_pure (regions := regions) s1 282 _ (by decide) ps1' dec_282
  have ht1_11 : t1.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_addi_ne_d _ _ _ _ (by decide)).trans hs11_1
  obtain ⟨t2, rbx, pt2, ht2_reg, ht2_mem⟩ :=
    run_sd256 hsb hperm (idx := 283) (rs1 := .x27) (r0 := .x5) (r1 := .x0) (r2 := .x0) (r3 := .x0)
      (base := 512) (soff := 0) (by decide) pt1 (by rw [Nat.add_zero]; exact ht1_11)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) (by decide)
      dec_283 dec_284 dec_285 dec_286
  let t3 := execInstrBr t2 (.LD .x18 .x27 0)
  have pt3 : t3.pc = BitVec.ofNat 64 (4096 + 4 * 288) := (pc_exec_ld_d ..).trans (b_pc_adv t2 287 pt2)
  have ht2_11 : t2.getReg .x27 = BitVec.ofNat 64 sb := (ht2_reg .x27).trans ht1_11
  have ha287 : t2.getReg .x27 + signExtend12 0 = BitVec.ofNat 64 (gAddr sb 0 0) := by
    rw [ht2_11, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp [gAddr]
  have r287 := GuardedRuns.step_ld (regions := regions) (by decide) pt2 dec_287 ha287
    (by unfold MEMORY_BYTES gAddr; omega) (by unfold gAddr; omega)
    (by rw [hsbb]; exact hperm.scr_r 0 (by unfold SCRATCH_BYTES; omega) (by decide))
  obtain ⟨t4, rx, pt4, ht4_reg, ht4_mem⟩ :=
    run_sd256 hsb hperm (idx := 288) (rs1 := .x27) (r0 := .x0) (r1 := .x0) (r2 := .x0) (r3 := .x0)
      (base := 480) (soff := 0) (by decide) pt3
      (by rw [Nat.add_zero, getReg_exec_ld_ne_d _ _ _ _ (by decide)]; exact ht2_11)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) (by decide)
      dec_288 dec_289 dec_290 dec_291
  have hGbd : ∀ i j : Fin k, |G i j| ≤ 2 ^ 37 := fun i j => by
    have hnn : ∀ u : Fin k, 0 ≤ G u u := fun u => by
      simp only [G, gramMat, vdot, Matrix.of_apply]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hcs := gramMat_cs B i j; have hi := hdiag i; have hj := hdiag j
    have hi0 := hnn i; have hj0 := hnn j
    have hsq : G i j ^ 2 ≤ (2 ^ 37 : Int) ^ 2 := by nlinarith
    nlinarith [sq_abs (G i j), abs_nonneg (G i j)]
  have hDpos : ∀ m ≤ k, 0 < bD G m := fun m hm => bD_pos B hdet ⟨by omega, hk.2⟩ hm
  have hDbd : ∀ m, m ≤ 3 → m ≤ k → bD G m ≤ 2 ^ 108 := fun m hm3 hm =>
    (bD_le_pow G hDpos hgs hm).trans (by
      have h3 : 36 * m ≤ 108 := by omega
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h3)
  let e0 : Fin k → Int := fun j => if j = ⟨0, by omega⟩ then 1 else 0
  have he0_ne : e0 ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [e0] at this
  have he0_bd : ∀ j : Fin k, |e0 j| ≤ 5 := fun j => by dsimp [e0]; split_ifs <;> decide
  have he0_q : qform G e0 = G ⟨0, by omega⟩ ⟨0, by omega⟩ := by simp [qform, e0]
  have ht4_mem_s1 : ∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ sb + 544 ≤ a) → rdW t4 a = rdW s1 a := fun a ha ho => by
    rw [ht4_mem a ha]; split_ifs <;> try omega
    rw [rdW_of_mem_eq_d (mem_exec_ld_d ..), ht2_mem a ha]; split_ifs <;> try omega
    exact rdW_of_mem_eq_d (mem_exec_addi_d ..) a
  have ht4_X : HasX t4 sb k 0 := by
    constructor
    · intro j; have hj4 : j.val < 4 := by omega
      rw [ht4_mem (xAddr sb j.val) (by unfold xAddr; omega)]
      simp only [Nat.add_zero]
      unfold xAddr; set jv := j.val
      interval_cases jv
      · rw [ite_eq_left (by omega), getReg_x0_d]; rfl
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]; rfl
    · intro j _ h4; rw [ht4_mem (xAddr sb j) (by unfold xAddr; omega)]
      simp only [Nat.add_zero]; unfold xAddr
      interval_cases j
      · rw [ite_eq_left (by omega), getReg_x0_d]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]
  have ht1_5 : t1.getReg .x5 = 1#64 := by
    rw [show t1.getReg .x5 = s1.getReg .x0 + signExtend12 1 from gr_pc_eq (by decide), getReg_x0_d]; decide
  have ht4_BX : HasBestX t4 sb k e0 := by
    constructor
    · intro j; have hj4 : j.val < 4 := by omega
      rw [ht4_mem (bestxAddr sb j.val) (by unfold bestxAddr; omega)]
      have hne : ∀ o, o = 480 ∨ o = 488 ∨ o = 496 ∨ o = 504 → bestxAddr sb j.val ≠ sb + o := fun _ ho => by unfold bestxAddr; omega
      simp only [Nat.add_zero, show sb + 480 + 8 = sb + 488 by omega,
        show sb + 480 + 16 = sb + 496 by omega, show sb + 480 + 24 = sb + 504 by omega,
        hne 480 (by decide), hne 488 (by decide), hne 496 (by decide), hne 504 (by decide), ite_false]
      rw [rdW_of_mem_eq_d (mem_exec_ld_d ..), ht2_mem (bestxAddr sb j.val) (by unfold bestxAddr; omega)]
      simp only [Nat.add_zero, show sb + 512 + 8 = sb + 520 by omega,
        show sb + 512 + 16 = sb + 528 by omega, show sb + 512 + 24 = sb + 536 by omega]
      unfold bestxAddr
      interval_cases hjv : j.val
      · have h0 : j = ⟨0, by omega⟩ := Fin.ext hjv
        rw [ite_eq_left (by omega), ht1_5, h0]; simp [e0]
      · have h0 : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]; simp [e0, h0]
      · have h0 : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]; simp [e0, h0]
      · have h0 : j ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]; simp [e0, h0]
    · intro j hj _
      have h4 : j < 4 := by assumption
      rw [ht4_mem (bestxAddr sb j) (by unfold bestxAddr; omega)]
      have hne : ∀ o, o = 480 ∨ o = 488 ∨ o = 496 ∨ o = 504 → bestxAddr sb j ≠ sb + o := fun _ ho => by unfold bestxAddr; omega
      simp only [Nat.add_zero, show sb + 480 + 8 = sb + 488 by omega,
        show sb + 480 + 16 = sb + 496 by omega, show sb + 480 + 24 = sb + 504 by omega,
        hne 480 (by decide), hne 488 (by decide), hne 496 (by decide), hne 504 (by decide), ite_false]
      rw [rdW_of_mem_eq_d (mem_exec_ld_d ..), ht2_mem (bestxAddr sb j) (by unfold bestxAddr; omega)]
      simp only [Nat.add_zero, show sb + 512 + 8 = sb + 520 by omega,
        show sb + 512 + 16 = sb + 528 by omega, show sb + 512 + 24 = sb + 536 by omega]
      unfold bestxAddr
      interval_cases j
      · omega
      · omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), getReg_x0_d]
  have ht4_18 : t4.getReg .x18 = BitVec.ofInt 64 (qform G e0) := by
    rw [ht4_reg .x18, b_ld_val t2 .x18 .x27 0 (gAddr sb 0 0) ha287 (by decide),
      show rdW t2 (gAddr sb 0 0) = rdW s1 (gAddr sb 0 0) from by
        rw [ht2_mem (gAddr sb 0 0) (by unfold gAddr; omega)]; unfold gAddr; split_ifs <;> first | exact rdW_of_mem_eq_d (mem_exec_addi_d ..) _ | omega]
    apply BitVec.eq_of_toInt_eq; rw [he0_q, hG1 ⟨0, by omega⟩ ⟨0, by omega⟩]
    have := abs_le.mp (hGbd ⟨0, by omega⟩ ⟨0, by omega⟩); rw [bv64_toInt_ofInt_d _ (by omega) (by omega)]
  have ht4_r : ∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → t4.getReg r = s.getReg r := by
    intro r hr; rw [ht4_reg r]
    have h3 : t3.getReg r = t2.getReg r :=
      getReg_exec_ld_ne_d t2 .x18 .x27 0 (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
    rw [h3, ht2_reg r]
    have h1 : t1.getReg r = s1.getReg r :=
      getReg_exec_addi_ne_d s1 .x5 .x0 1 (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
    rw [h1]; rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact hs7_1.trans hs7.symm
    · exact hs8_1.trans hs8.symm
    · exact hs9_1.trans hs9.symm
    · exact hs10_1.trans hs10.symm
    · exact hs11_1.trans hs11.symm
  have ht4_B : HasB t4 k B := fun i j => by
    have hidx : k * i.val + j.val < k * k := by nlinarith [i.isLt, j.isLt]
    rw [ht4_mem_s1 (bAddr k i.val j.val) (by unfold bAddr; omega) (Or.inl (by
      have := hsb.lo; unfold outAddr outBase riscvDimensionOutputBase inputBytes at this
      have iw : inputLimbs p = 1 := by interval_cases p <;> decide
      rw [iw] at this; unfold bAddr; omega))]
    exact hB1 i j
  have r_setup := (((((GuardedRunsLe.of_exact r281).thenDo rbg).thenDo (GuardedRunsLe.of_exact r282)).thenDo
    (GuardedRunsLe.of_exact rbx)).thenDo (GuardedRunsLe.of_exact r287)).thenDo (GuardedRunsLe.of_exact rx)
  -- Dispatch on `k = 4`, `k = 3`, `k = 2` (292..295)
  have hS : ∀ a b : Fin k, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
  have hdetG : G.det = (Matrix.of B).det ^ 2 := by
    have h1 := bD_eq_det_sq B ⟨by omega, hk.2⟩
    have h2 : bD G k = G.det := by
      obtain ⟨hlo, hhi⟩ := hk; interval_cases k
      · simp [bD, bminor, det2, Matrix.det_fin_two]
      · simp [bD, bminor, det2, det3, Matrix.det_fin_three]; ring
      · simp only [bD, bminor, det2, det3, det4, Matrix.det_succ_row_zero, Fin.sum_univ_four,
          Fin.sum_univ_three, Matrix.submatrix_apply, Fin.succAbove,
          Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
          Fin.lt_def]
        norm_num
        simp only [hS 1 0, hS 2 0, hS 3 0, hS 2 1, hS 3 1, hS 3 2]
        ring
    rw [← h2, h1]
  have hpdG : PosDefInt k G := ⟨fun a b => hS a b, fun x hx => pos_qform_of_ne_zero B hdet x hx⟩
  obtain ⟨hlo, hhi⟩ := hk
  interval_cases k
  · -- `k = 2`: `292..295` fall through to `296`
    let d1 := execInstrBr t4 (.ADDI .x5 .x0 4)
    let d2 := execInstrBr d1 (.BEQ .x26 .x5 120)
    let d3 := execInstrBr d2 (.ADDI .x5 .x0 3)
    let d4 := execInstrBr d3 (.BEQ .x26 .x5 44)
    have pd1 : d1.pc = BitVec.ofNat 64 (4096 + 4 * 293) := (pc_exec_addi_d ..).trans (b_pc_adv t4 292 pt4)
    have hne4 : (d1.getReg .x26 == d1.getReg .x5) = false := beq_eq_false_iff_ne.mpr (by
      have h1 : d1.getReg .x26 = BitVec.ofNat 64 2 := (getReg_exec_addi_ne_d _ _ _ _ (by decide)).trans ((ht4_r .x26 (by simp)).trans hs10)
      have h2 : d1.getReg .x5 = BitVec.ofNat 64 4 := by
        rw [show d1.getReg .x5 = t4.getReg .x0 + signExtend12 4 from gr_pc_eq (by decide), getReg_x0_d]; decide
      rw [h1, h2]; decide)
    have pd2 : d2.pc = BitVec.ofNat 64 (4096 + 4 * 294) := by
      dsimp only [d2, execInstrBr, MachineState.setPC]; rw [ite_eq_right (by simp [hne4])]; exact b_pc_adv d1 293 pd1
    have pd3 : d3.pc = BitVec.ofNat 64 (4096 + 4 * 295) := (pc_exec_addi_d ..).trans (b_pc_adv d2 294 pd2)
    have hne3 : (d3.getReg .x26 == d3.getReg .x5) = false := beq_eq_false_iff_ne.mpr (by
      have h1 : d3.getReg .x26 = BitVec.ofNat 64 2 := (getReg_exec_addi_ne_d _ _ _ _ (by decide)).trans ((getReg_exec_beq_d ..).trans ((getReg_exec_addi_ne_d _ _ _ _ (by decide)).trans ((ht4_r .x26 (by simp)).trans hs10)))
      have h2 : d3.getReg .x5 = BitVec.ofNat 64 3 := by
        rw [show d3.getReg .x5 = d2.getReg .x0 + signExtend12 3 from gr_pc_eq (by decide), getReg_x0_d]; decide
      rw [h1, h2]; decide)
    have pd4 : d4.pc = BitVec.ofNat 64 (4096 + 4 * 296) := by
      dsimp only [d4, execInstrBr, MachineState.setPC]; rw [ite_eq_right (by simp [hne3])]; exact b_pc_adv d3 295 pd3
    have hd4_r : ∀ r : Reg, r ≠ .x5 → d4.getReg r = t4.getReg r := fun r h5 => by
      rw [getReg_exec_beq_d, getReg_exec_addi_ne_d _ _ _ _ h5.symm, getReg_exec_beq_d, getReg_exec_addi_ne_d _ _ _ _ h5.symm]
    have hd4_mem : d4.mem = t4.mem :=
      (mem_exec_beq_d ..).trans ((mem_exec_addi_d ..).trans ((mem_exec_beq_d ..).trans (mem_exec_addi_d ..)))
    have r_disp := (((b_pure (regions := regions) t4 292 _ (by decide) pt4 dec_292).thenDo
      (b_pure (regions := regions) d1 293 _ (by decide) pd1 dec_293)).thenDo
      (b_pure (regions := regions) d2 294 _ (by decide) pd2 dec_294)).thenDo
      (b_pure (regions := regions) d3 295 _ (by decide) pd3 dec_295)
    obtain ⟨bx, s', rk2, ps', hB', hBX', hne', hbd', hle', hcov', hr'⟩ :=
      run_enum_k2 (regions := regions) d4 hsb hB_lo hperm pd4
        ((hd4_r .x26 (by decide)).trans ((ht4_r .x26 (by simp)).trans hs10))
        ((hd4_r .x27 (by decide)).trans ((ht4_r .x27 (by simp)).trans hs11))
        ((hd4_r .x18 (by decide)).trans ht4_18)
        (ht4_B.of_eq fun a _ _ => rdW_of_mem_eq_d hd4_mem a)
        (hG1.of_eq (by decide) fun a h1 h2 => (rdW_of_mem_eq_d hd4_mem a).trans (ht4_mem_s1 a (by omega) (Or.inl (by omega))))
        (hD1.of_eq (by decide) fun a h1 h2 => (rdW_of_mem_eq_d hd4_mem a).trans (ht4_mem_s1 a (by omega) (Or.inl (by omega))))
        (hL1.of_eq (by decide) fun a h1 h2 => (rdW_of_mem_eq_d hd4_mem a).trans (ht4_mem_s1 a (by omega) (Or.inl (by omega))))
        (ht4_X.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_d hd4_mem a)
        (ht4_BX.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_d hd4_mem a)
        hdet hGbd hDpos hDbd hred he0_ne he0_bd (by rw [he0_q]; rfl)
    obtain ⟨y, hy_ne, hy_h2⟩ := hermite2_gram G hpdG
    have hq_le : qform G bx ≤ qform G y := by
      by_cases hlt : qform G y < bD G 1
      · obtain ⟨y', hy'_ne, hy'_le, hy'0, hco⟩ :=
          enum_box_complete G hS (fun j hj => hDpos (j + 1) (by omega)) (by decide) hlov hred y hy_ne (by simpa [qform_eq_sum] using hlt)
        simp only [dite_false, show ¬(2 : Nat) = 4 by decide, show ¬(2 : Nat) = 3 by decide] at hco
        exact (hcov' y' hy'_ne hco.1 hco.2 hy'0).trans (by simpa [qform_eq_sum] using hy'_le)
      · have hd1_eq : bD G 1 = G 0 0 := by simp [bD, bminor]
        exact (hle'.trans_eq (by rw [he0_q]; rfl)).trans ((le_of_eq hd1_eq.symm).trans (le_of_not_gt hlt))
    have hpos_bx := pos_qform_of_ne_zero B hdet bx hne'
    refine ⟨bx, s', ((r_setup.thenDo (GuardedRunsLe.of_exact r_disp)).thenDo rk2).mono (by omega) (by simp only [instructionCycles]; omega),
      ps', hB', hBX', hne', hbd',
      fun r hr => (hr' r hr).trans ((hd4_r r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)).trans (ht4_r r hr)),
      by simp only [dite_false, show ¬(2 : Nat) = 4 by decide, show ¬(2 : Nat) = 3 by decide]; rw [← hdetG]; nlinarith⟩
  · -- `k = 3`: `292..295` jump to `306`
    let d1 := execInstrBr t4 (.ADDI .x5 .x0 4)
    let d2 := execInstrBr d1 (.BEQ .x26 .x5 120)
    let d3 := execInstrBr d2 (.ADDI .x5 .x0 3)
    let d4 := execInstrBr d3 (.BEQ .x26 .x5 44)
    have pd1 : d1.pc = BitVec.ofNat 64 (4096 + 4 * 293) := (pc_exec_addi_d ..).trans (b_pc_adv t4 292 pt4)
    have hne4 : (d1.getReg .x26 == d1.getReg .x5) = false := beq_eq_false_iff_ne.mpr (by
      have h1 : d1.getReg .x26 = BitVec.ofNat 64 3 := (getReg_exec_addi_ne_d _ _ _ _ (by decide)).trans ((ht4_r .x26 (by simp)).trans hs10)
      have h2 : d1.getReg .x5 = BitVec.ofNat 64 4 := by
        rw [show d1.getReg .x5 = t4.getReg .x0 + signExtend12 4 from gr_pc_eq (by decide), getReg_x0_d]; decide
      rw [h1, h2]; decide)
    have pd2 : d2.pc = BitVec.ofNat 64 (4096 + 4 * 294) := by
      dsimp only [d2, execInstrBr, MachineState.setPC]; rw [ite_eq_right (by simp [hne4])]; exact b_pc_adv d1 293 pd1
    have pd3 : d3.pc = BitVec.ofNat 64 (4096 + 4 * 295) := (pc_exec_addi_d ..).trans (b_pc_adv d2 294 pd2)
    have heq3 : (d3.getReg .x26 == d3.getReg .x5) = true := beq_iff_eq.mpr (by
      have h1 : d3.getReg .x26 = BitVec.ofNat 64 3 := (getReg_exec_addi_ne_d _ _ _ _ (by decide)).trans ((getReg_exec_beq_d ..).trans ((getReg_exec_addi_ne_d _ _ _ _ (by decide)).trans ((ht4_r .x26 (by simp)).trans hs10)))
      have h2 : d3.getReg .x5 = BitVec.ofNat 64 3 := by
        rw [show d3.getReg .x5 = d2.getReg .x0 + signExtend12 3 from gr_pc_eq (by decide), getReg_x0_d]; decide
      rw [h1, h2])
    have pd4 : d4.pc = BitVec.ofNat 64 (4096 + 4 * 306) := by
      dsimp only [d4, execInstrBr, MachineState.setPC]; rw [ite_eq_left heq3, pd3]; exact pc_beq_295_306
    have hd4_r : ∀ r : Reg, r ≠ .x5 → d4.getReg r = t4.getReg r := fun r h5 => by
      rw [getReg_exec_beq_d, getReg_exec_addi_ne_d _ _ _ _ h5.symm, getReg_exec_beq_d, getReg_exec_addi_ne_d _ _ _ _ h5.symm]
    have hd4_mem : d4.mem = t4.mem :=
      (mem_exec_beq_d ..).trans ((mem_exec_addi_d ..).trans ((mem_exec_beq_d ..).trans (mem_exec_addi_d ..)))
    have r_disp := (((b_pure (regions := regions) t4 292 _ (by decide) pt4 dec_292).thenDo
      (b_pure (regions := regions) d1 293 _ (by decide) pd1 dec_293)).thenDo
      (b_pure (regions := regions) d2 294 _ (by decide) pd2 dec_294)).thenDo
      (b_pure (regions := regions) d3 295 _ (by decide) pd3 dec_295)
    obtain ⟨bx, s', rk3, ps', hB', hBX', hne', hbd', hle', hcov', hr'⟩ :=
      run_enum_k3 (regions := regions) d4 hsb hB_lo hperm pd4
        ((hd4_r .x26 (by decide)).trans ((ht4_r .x26 (by simp)).trans hs10))
        ((hd4_r .x27 (by decide)).trans ((ht4_r .x27 (by simp)).trans hs11))
        ((hd4_r .x18 (by decide)).trans ht4_18)
        (ht4_B.of_eq fun a _ _ => rdW_of_mem_eq_d hd4_mem a)
        (hG1.of_eq (by decide) fun a h1 h2 => (rdW_of_mem_eq_d hd4_mem a).trans (ht4_mem_s1 a (by omega) (Or.inl (by omega))))
        (hD1.of_eq (by decide) fun a h1 h2 => (rdW_of_mem_eq_d hd4_mem a).trans (ht4_mem_s1 a (by omega) (Or.inl (by omega))))
        (hL1.of_eq (by decide) fun a h1 h2 => (rdW_of_mem_eq_d hd4_mem a).trans (ht4_mem_s1 a (by omega) (Or.inl (by omega))))
        (ht4_X.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_d hd4_mem a)
        (ht4_BX.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_d hd4_mem a)
        hdet hGbd hDpos hDbd hred he0_ne he0_bd (by rw [he0_q]; rfl)
    obtain ⟨y, hy_ne, hy_h3⟩ := hermite3_gram G hpdG
    have hq_le : qform G bx ≤ qform G y := by
      by_cases hlt : qform G y < bD G 1
      · obtain ⟨y', hy'_ne, hy'_le, hy'0, hco⟩ :=
          enum_box_complete G hS (fun j hj => hDpos (j + 1) (by omega)) (by decide) hlov hred y hy_ne (by simpa [qform_eq_sum] using hlt)
        simp only [dite_false, show ¬(3 : Nat) = 4 by decide, dite_true] at hco
        exact (hcov' y' hy'_ne hco.1.1 hco.1.2 hco.2 hy'0).trans (by simpa [qform_eq_sum] using hy'_le)
      · have hd1_eq : bD G 1 = G 0 0 := by simp [bD, bminor]
        exact (hle'.trans_eq (by rw [he0_q]; rfl)).trans ((le_of_eq hd1_eq.symm).trans (le_of_not_gt hlt))
    have hpos_bx := pos_qform_of_ne_zero B hdet bx hne'
    have hpow : qform G bx ^ 3 ≤ qform G y ^ 3 := pow_le_pow_left₀ hpos_bx.le hq_le 3
    refine ⟨bx, s', ((r_setup.thenDo (GuardedRunsLe.of_exact r_disp)).thenDo rk3).mono (by omega) (by simp only [instructionCycles]; omega),
      ps', hB', hBX', hne', hbd',
      fun r hr => (hr' r hr).trans ((hd4_r r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)).trans (ht4_r r hr)),
      by simp only [dite_false, show ¬(3 : Nat) = 4 by decide, dite_true]; rw [← hdetG]; exact hpow.trans hy_h3⟩
  · -- `k = 4`: `292..293` jump to `323`
    let d1 := execInstrBr t4 (.ADDI .x5 .x0 4)
    let d2 := execInstrBr d1 (.BEQ .x26 .x5 120)
    have pd1 : d1.pc = BitVec.ofNat 64 (4096 + 4 * 293) := (pc_exec_addi_d ..).trans (b_pc_adv t4 292 pt4)
    have heq4 : (d1.getReg .x26 == d1.getReg .x5) = true := beq_iff_eq.mpr (by
      have h1 : d1.getReg .x26 = BitVec.ofNat 64 4 := (getReg_exec_addi_ne_d _ _ _ _ (by decide)).trans ((ht4_r .x26 (by simp)).trans hs10)
      have h2 : d1.getReg .x5 = BitVec.ofNat 64 4 := by
        rw [show d1.getReg .x5 = t4.getReg .x0 + signExtend12 4 from gr_pc_eq (by decide), getReg_x0_d]; decide
      rw [h1, h2])
    have pd2 : d2.pc = BitVec.ofNat 64 (4096 + 4 * 323) := by
      dsimp only [d2, execInstrBr, MachineState.setPC]; rw [ite_eq_left heq4, pd1]; exact pc_beq_293_323
    have hd2_r : ∀ r : Reg, r ≠ .x5 → d2.getReg r = t4.getReg r := fun r h5 => by
      rw [getReg_exec_beq_d, getReg_exec_addi_ne_d _ _ _ _ h5.symm]
    have hd2_mem : d2.mem = t4.mem := (mem_exec_beq_d ..).trans (mem_exec_addi_d ..)
    have r_disp := (b_pure (regions := regions) t4 292 _ (by decide) pt4 dec_292).thenDo
      (b_pure (regions := regions) d1 293 _ (by decide) pd1 dec_293)
    obtain ⟨bx, s', rk4, ps', hB', hBX', hne', hbd', hle', hcov', hr'⟩ :=
      run_enum_k4 (regions := regions) d2 hsb hB_lo hperm pd2
        ((hd2_r .x26 (by decide)).trans ((ht4_r .x26 (by simp)).trans hs10))
        ((hd2_r .x27 (by decide)).trans ((ht4_r .x27 (by simp)).trans hs11))
        ((hd2_r .x18 (by decide)).trans ht4_18)
        (ht4_B.of_eq fun a _ _ => rdW_of_mem_eq_d hd2_mem a)
        (hG1.of_eq (by decide) fun a h1 h2 => (rdW_of_mem_eq_d hd2_mem a).trans (ht4_mem_s1 a (by omega) (Or.inl (by omega))))
        (hD1.of_eq (by decide) fun a h1 h2 => (rdW_of_mem_eq_d hd2_mem a).trans (ht4_mem_s1 a (by omega) (Or.inl (by omega))))
        (hL1.of_eq (by decide) fun a h1 h2 => (rdW_of_mem_eq_d hd2_mem a).trans (ht4_mem_s1 a (by omega) (Or.inl (by omega))))
        (ht4_X.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_d hd2_mem a)
        (ht4_BX.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_d hd2_mem a)
        hdet hGbd hDpos hDbd hred he0_ne he0_bd (by rw [he0_q]; rfl)
    have hMdet : ((Matrix.of B).transpose).det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
    obtain ⟨y, hy_ne, hy_h4⟩ := hermite4_exact (Matrix.of B).transpose hMdet
    have hy_q : (∑ r : Fin 4, ((Matrix.of B).transpose.mulVec y r) ^ 2) = qform G y := by
      have hGeq : (Matrix.of B).transpose.transpose * (Matrix.of B).transpose = G := by
        ext i j; simp [Matrix.mul_apply, G, gramMat, vdot]
      rw [← hGeq, qform_gram]; simp [Matrix.mulVec, dotProduct]
    rw [hy_q, Matrix.det_transpose] at hy_h4
    have hq_le : qform G bx ≤ qform G y := by
      by_cases hlt : qform G y < bD G 1
      · obtain ⟨y', hy'_ne, hy'_le, hy'0, hco⟩ :=
          enum_box_complete G hS (fun j hj => hDpos (j + 1) (by omega)) (by decide) hlov hred y hy_ne (by simpa [qform_eq_sum] using hlt)
        simp only [dite_true] at hco
        exact (hcov' y' hy'_ne hco.1.1 hco.1.2 hco.2.1 hco.2.2 hy'0).trans (by simpa [qform_eq_sum] using hy'_le)
      · have hd1_eq : bD G 1 = G 0 0 := by simp [bD, bminor]
        exact (hle'.trans_eq (by rw [he0_q]; rfl)).trans ((le_of_eq hd1_eq.symm).trans (le_of_not_gt hlt))
    have hpos_bx := pos_qform_of_ne_zero B hdet bx hne'
    have hpow : qform G bx ^ 4 ≤ qform G y ^ 4 := pow_le_pow_left₀ hpos_bx.le hq_le 4
    refine ⟨bx, s', ((r_setup.thenDo (GuardedRunsLe.of_exact r_disp)).thenDo rk4).mono (by omega) (by simp only [instructionCycles]; omega),
      ps', hB', hBX', hne', hbd',
      fun r hr => (hr' r hr).trans ((hd2_r r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)).trans (ht4_r r hr)),
      by simp only [dite_true]; exact hpow.trans hy_h4⟩

end HermiteSVP.Dim4
