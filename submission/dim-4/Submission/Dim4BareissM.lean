import Submission.Dim4BareissBase

/-! Bareiss inner loop `bg_m` (`idx = 549..626`). -/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem pc_bge_549_627 :
    BitVec.ofNat 64 (4096 + 4 * 549) + signExtend13 (312 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 627) := rfl

private theorem pc_jal_561_656 :
    BitVec.ofNat 64 (4096 + 4 * 561) + signExtend21 (380 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 656) := rfl

private theorem pc_jal_586_656 :
    BitVec.ofNat 64 (4096 + 4 * 586) + signExtend21 (280 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 656) := rfl

private theorem pc_beq_605_621 :
    BitVec.ofNat 64 (4096 + 4 * 605) + signExtend13 (64 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 621) := rfl

private theorem pc_jal_616_760 :
    BitVec.ofNat 64 (4096 + 4 * 616) + signExtend21 (576 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 760) := rfl

private theorem pc_jal_626_549 :
    BitVec.ofNat 64 (4096 + 4 * 626) + signExtend21 (2096844 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 549) := rfl

private theorem bv64_lam_off_m (i j : Nat) (hj : j < i) (hi : i < 4) :
    ((BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 4095#12)) >>> 1 + BitVec.ofNat 64 j) <<< 5 =
      BitVec.ofNat 64 (32 * lamIdx i j) := by
  interval_cases i <;> interval_cases j <;> decide

private theorem mem_exec_ld (st : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr st (.LD rd rs1 off)).mem = st.mem := by
  cases rd <;> rfl

private theorem getReg_exec_jal_x0 (st : State) (imm : BitVec 21) (r : Reg) :
    (execInstrBr st (.JAL .x0 imm)).getReg r = st.getReg r := rfl

private theorem mem_exec_beq (st : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr st (.BEQ rs1 rs2 imm)).mem = st.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl

private theorem mem_exec_addi (st : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr st (.ADDI rd rs1 imm)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_slli (st : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr st (.SLLI rd rs1 sh)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_add (st : State) (rd rs1 rs2 : Reg) :
    (execInstrBr st (.ADD rd rs1 rs2)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_jal (st : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr st (.JAL rd imm)).mem = st.mem := by cases rd <;> rfl

private theorem getReg_exec_beq (st : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr st (.BEQ rs1 rs2 imm)).getReg r = st.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl

private theorem bv64_slli5_of_lt (m : Nat) (hm : m < 2 ^ 59) :
    BitVec.ofNat 64 m <<< 5 = BitVec.ofNat 64 (32 * m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring


private theorem run_m_t1 {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hperm : DimPerms p k regions) (hb : BareissBounds B)
    (st : State) (i j m : Nat) (hi : i < k) (hj : j ≤ i) (hml : m < j)
    (hps : st.pc = BitVec.ofNat 64 (4096 + 4 * 549))
    (g20 : st.getReg .x20 = BitVec.ofNat 64 j) (g21 : st.getReg .x21 = BitVec.ofNat 64 m)
    (g27 : st.getReg .x27 = BitVec.ofNat 64 sb)
    (hDs : HasD st sb i (gramMat B)) (ht0 : readI256 st (t0Addr sb 0) = bminor (gramMat B) i j m) :
    let G := gramMat B
    ∃ (t1s : State) (v0 v1 v2 v3 : Limb),
      GuardedRuns regions image st t1s 68 84 ∧
      t1s.pc = BitVec.ofNat 64 (4096 + 4 * 566) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        r ≠ .x16 → r ≠ .x17 → r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 →
        r ≠ .x30 → r ≠ .x31 → t1s.getReg r = st.getReg r) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW t1s a = rdW st a) ∧
      (∀ off : Nat, off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 →
        rdW t1s (sb + 576 + off) = if off = 0 then v0 else if off = 8 then v1 else if off = 16 then v2 else v3) ∧
      toI256 v0 v1 v2 v3 = bD G (m + 1) * bminor G i j m := by
  intro G
  have hm2 : m ≤ 2 := by omega
  have hlt : (st.getReg .x21).slt (st.getReg .x20) = true := by
    rw [g21, g20]; exact b_slt_of_nat_lt (by omega) (by omega) hml
  let u1 := execInstrBr st (.BGE .x21 .x20 312)
  let u2 := execInstrBr u1 (.ADDI .x5 .x21 1)
  let u3 := execInstrBr u2 (.SLLI .x5 .x5 5)
  let u4 := execInstrBr u3 (.ADD .x5 .x27 .x5)
  have pu1 : u1.pc = BitVec.ofNat 64 (4096 + 4 * 550) := by
    dsimp only [u1, execInstrBr]; rw [hlt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, MachineState.setPC]
    exact b_pc_adv st 549 hps
  have pu2 := b_pc_adv u1 550 pu1; have pu3 := b_pc_adv u2 551 pu2; have pu4 := b_pc_adv u3 552 pu3
  have r_a := ((b_pure (regions := regions) st 549 _ (by decide) hps dec_549).thenDo (b_pure (regions := regions) u1 550 _ (by decide) pu1 dec_550)).thenDo
    (b_pure (regions := regions) u2 551 _ (by decide) pu2 dec_551) |>.thenDo (b_pure (regions := regions) u3 552 _ (by decide) pu3 dec_552)
  have hu4_5 : u4.getReg .x5 = BitVec.ofNat 64 (sb + 32 * (m + 1)) := by
    have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (m + 1) := by
      rw [show u2.getReg .x5 = u1.getReg .x21 + signExtend12 1 from gr_pc_eq (by decide),
          show u1.getReg .x21 = st.getReg .x21 by dsimp only [u1, execInstrBr]; split_ifs <;> rfl, g21]
      exact bv64_add_off m 1 (by omega) (by decide)
    have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 (32 * (m + 1)) := by
      rw [show u3.getReg .x5 = u2.getReg .x5 <<< 5 from gr_pc_eq (by decide), hu2_5]
      exact bv64_slli5_of_lt (m + 1) (by omega)
    have hu3_27 : u3.getReg .x27 = BitVec.ofNat 64 sb :=
      (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
      (show u1.getReg .x27 = st.getReg .x27 by dsimp only [u1, execInstrBr]; split_ifs <;> rfl).trans g27
    rw [show u4.getReg .x5 = u3.getReg .x27 + u3.getReg .x5 from gr_pc_eq (by decide), hu3_27, hu3_5, bv64_add_nat]
  obtain ⟨u8, r_ld1, pu8, mu8, la0, la1, la2, la3, gru8⟩ :=
    run_ld256_a hsb hperm (idx := 553) (rs1 := .x5) (base := 128) (soff := 32 * (m + 1))
      (by decide) pu4 hu4_5 (by unfold SCRATCH_BYTES; omega) (by omega)
      (by exact ⟨by decide, by decide, by decide, by decide⟩)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide)
      dec_553 dec_554 dec_555 dec_556
  -- Load `T0` (`sb + 544..568`) into `a4..a7` (557..560).
  let v1 := execInstrBr u8 (.LD .x14 .x27 544)
  let v2 := execInstrBr v1 (.LD .x15 .x27 552)
  let v3 := execInstrBr v2 (.LD .x16 .x27 560)
  let v4 := execInstrBr v3 (.LD .x17 .x27 568)
  have pv1 := b_pc_adv u8 557 pu8; have pv2 := b_pc_adv v1 558 pv1
  have pv3 := b_pc_adv v2 559 pv2; have pv4 := b_pc_adv v3 560 pv3
  have hu8_27 : u8.getReg .x27 = BitVec.ofNat 64 sb :=
    (gru8 .x27 (by decide) (by decide) (by decide) (by decide)).trans (by
      simp [u4, u3, u2, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC]
      dsimp [u1, execInstrBr]; split_ifs <;> exact g27)
  have hv_ad : ∀ off : Nat, off ≤ 640 → BitVec.ofNat 64 sb + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + off) :=
    fun off ho => bv64_add_off sb off (by have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by omega)
  have r_ld2 := ((GuardedRuns.step_ld (regions := regions) (by decide) pu8 dec_557 (by rw [hu8_27]; exact hv_ad 544 (by decide))
      (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
      (by rw [hsb.sb_eq]; exact hperm.scr_r 544 (by unfold SCRATCH_BYTES; decide) (by decide))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pv1 dec_558 (by rw [show v1.getReg .x27 = u8.getReg .x27 from rfl, hu8_27]; exact hv_ad 552 (by decide))
      (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
      (by rw [hsb.sb_eq]; exact hperm.scr_r 552 (by unfold SCRATCH_BYTES; decide) (by decide)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pv2 dec_559 (by rw [show v2.getReg .x27 = u8.getReg .x27 from rfl, hu8_27]; exact hv_ad 560 (by decide))
      (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
      (by rw [hsb.sb_eq]; exact hperm.scr_r 560 (by unfold SCRATCH_BYTES; decide) (by decide))) |>.thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pv3 dec_560 (by rw [show v3.getReg .x27 = u8.getReg .x27 from rfl, hu8_27]; exact hv_ad 568 (by decide))
      (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
      (by rw [hsb.sb_eq]; exact hperm.scr_r 568 (by unfold SCRATCH_BYTES; decide) (by decide)))
  -- Call `mul256` (561), store `T1` (562..565).
  let vc := execInstrBr v4 (.JAL .x1 380)
  have r_c1 := b_pure (regions := regions) v4 561 _ (by decide) pv4 dec_561
  have pvc : vc.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
    have h1 : vc.pc = v4.pc + signExtend21 (380 : BitVec 21) := rfl
    have h2 : v4.pc = BitVec.ofNat 64 (4096 + 4 * 561) := pv4
    rw [h1, h2]; exact pc_jal_561_656
  have hra_c1 : vc.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 562) :=
    (gr_pc_eq (by decide : Reg.x1 ≠ .x0)).trans (b_pc_adv v4 561 pv4)
  obtain ⟨m1s, r_m1, pm1, mm1, hmul1, grm1⟩ := run_mul256 (regions := regions) vc pvc
  have pm1' : m1s.pc = BitVec.ofNat 64 (4096 + 4 * 562) := by
    rw [pm1, hra_c1]; exact even_pc_mask (by decide) (by decide)
  have hm1_27 : m1s.getReg .x27 = BitVec.ofNat 64 sb :=
    (grm1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by simp [vc, v4, v3, v2, v1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hu8_27])
  obtain ⟨t1s, r_st1, pt1s, grt1s, mt1s⟩ :=
    run_sd256 hsb hperm (idx := 562) (rs1 := .x27) (r0 := .x10) (r1 := .x11) (r2 := .x12) (r3 := .x13)
      (base := 576) (soff := 0) (by decide) pm1' (by simpa using hm1_27) rfl rfl rfl rfl
      (by unfold SCRATCH_BYTES; decide) (by decide) (by decide) (by decide) dec_562 dec_563 dec_564 dec_565
  have hm1_prod : toI256 (m1s.getReg .x10) (m1s.getReg .x11) (m1s.getReg .x12) (m1s.getReg .x13) =
      bD G (m + 1) * bminor G i j m := by
    have hdm : readI256 st (dAddr sb (m + 1) 0) = bD G (m + 1) := hDs (m + 1) (by omega)
    have hbd1 : |bD G (m + 1)| ≤ 2 ^ (36 * (m + 1)) := by
      rw [abs_of_pos (hb.D_pos (m + 1) (by omega))]; exact hb.D_le (m + 1) (by omega)
    have hbu1 : |bminor G i j m| ≤ 2 ^ (36 * m + 37) := hb.b_le hm2 hi (by omega) (by omega) hml.le
    have hpr1 : |bD G (m + 1) * bminor G i j m| < HALF256 := by
      rw [abs_mul]; unfold HALF256
      have : 2 ^ (36 * (m + 1)) * 2 ^ (36 * m + 37) ≤ (2 : Int) ^ 217 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul hbd1 hbu1 (abs_nonneg _) (by positivity)
      norm_num at this ⊢; linarith
    have ha_eq : toI256 (vc.getReg .x10) (vc.getReg .x11) (vc.getReg .x12) (vc.getReg .x13) = bD G (m + 1) := by
      have hmt_u8 : u8.mem = st.mem := by
        rw [mu8]; simp [u4, u3, u2, execInstrBr, MachineState.setReg, MachineState.setPC]
        dsimp [u1, execInstrBr]; split_ifs <;> rfl
      have hk10 : vc.getReg .x10 = u8.getReg .x10 :=
        (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <|
        (gr_pc_ne (by decide)).trans (gr_pc_ne (by decide))
      have hk11 : vc.getReg .x11 = u8.getReg .x11 :=
        (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <|
        (gr_pc_ne (by decide)).trans (gr_pc_ne (by decide))
      have hk12 : vc.getReg .x12 = u8.getReg .x12 :=
        (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <|
        (gr_pc_ne (by decide)).trans (gr_pc_ne (by decide))
      have hk13 : vc.getReg .x13 = u8.getReg .x13 :=
        (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <|
        (gr_pc_ne (by decide)).trans (gr_pc_ne (by decide))
      rw [hk10, hk11, hk12, hk13, la0, la1, la2, la3]
      have hu4_m : u4.mem = st.mem := by
        dsimp only [u4, u3, u2, execInstrBr, MachineState.setReg, MachineState.setPC]
        dsimp only [u1, execInstrBr]; split_ifs <;> rfl
      have hw : ∀ off : Nat, rdW u4 (sb + 32 * (m + 1) + 128 + off) = rdW st (dAddr sb (m + 1) 0 + off) := fun off => by
        simp only [rdW, MachineState.getMem, hu4_m, dAddr]; congr 2; omega
      have h0 := hw 0; have h8 := hw 8; have h16 := hw 16; have h24 := hw 24
      simp only [Nat.add_zero] at h0
      rw [h0, h8, h16, h24]; exact hdm
    have hb_eq : toI256 (vc.getReg .x14) (vc.getReg .x15) (vc.getReg .x16) (vc.getReg .x17) = bminor G i j m := by
      have hmt_u8 : u8.mem = st.mem := by
        rw [mu8]; simp [u4, u3, u2, execInstrBr, MachineState.setReg, MachineState.setPC]
        dsimp [u1, execInstrBr]; split_ifs <;> rfl
      have h14 : vc.getReg .x14 = rdW st (t0Addr sb 0) :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x14)).trans <| (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <|
        (gr_pc_ne (by decide)).trans <| (b_ld_val u8 .x14 .x27 544 (sb + 544) (by rw [hu8_27]; exact hv_ad 544 (by decide)) (by decide)).trans
        (by simp only [rdW, MachineState.getMem, hmt_u8, t0Addr])
      have h15 : vc.getReg .x15 = rdW st (t0Addr sb 0 + 8) :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x15)).trans <| (gr_pc_ne (by decide)).trans <| (gr_pc_ne (by decide)).trans <|
        (b_ld_val v1 .x15 .x27 552 (sb + 552) (by rw [show v1.getReg .x27 = u8.getReg .x27 from rfl, hu8_27]; exact hv_ad 552 (by decide)) (by decide)).trans
        (by simp only [rdW, MachineState.getMem, show v1.mem = u8.mem from rfl, hmt_u8, t0Addr])
      have h16 : vc.getReg .x16 = rdW st (t0Addr sb 0 + 16) :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x16)).trans <| (gr_pc_ne (by decide)).trans <|
        (b_ld_val v2 .x16 .x27 560 (sb + 560) (by rw [show v2.getReg .x27 = u8.getReg .x27 from rfl, hu8_27]; exact hv_ad 560 (by decide)) (by decide)).trans
        (by simp only [rdW, MachineState.getMem, show v2.mem = u8.mem from rfl, hmt_u8, t0Addr])
      have h17 : vc.getReg .x17 = rdW st (t0Addr sb 0 + 24) :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x17)).trans <|
        (b_ld_val v3 .x17 .x27 568 (sb + 568) (by rw [show v3.getReg .x27 = u8.getReg .x27 from rfl, hu8_27]; exact hv_ad 568 (by decide)) (by decide)).trans
        (by simp only [rdW, MachineState.getMem, show v3.mem = u8.mem from rfl, hmt_u8, t0Addr])
      rw [h14, h15, h16, h17]; exact ht0
    exact toI256_mul_of_bounds hmul1 (by rw [ha_eq, hb_eq]; exact hpr1) |> fun h => by rwa [ha_eq, hb_eq] at h
  -- Load `LAM[i][m]` (`566..575`) and `LAM[j][m]` (`576..585`), call `mul256` (`586`).
  have ht1s_r : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      r ≠ .x16 → r ≠ .x17 → r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 →
      r ≠ .x30 → r ≠ .x31 → t1s.getReg r = st.getReg r := by
    intro r h10 h11 h12 h13 h14 h15 h16 h17 h1 h5 h6 h7 h28 h29 h30 h31
    rw [grt1s r, grm1 r h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31]
    simp [vc, v4, v3, v2, v1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h1.symm, h14.symm, h15.symm, h16.symm, h17.symm]
    rw [gru8 r h10 h11 h12 h13]
    simp [u4, u3, u2, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h5.symm]
    dsimp [u1, execInstrBr]; split_ifs <;> rfl
  have ht1s_mem : ∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW t1s a = rdW st a := by
    intro a ha hout; rw [mt1s a ha]; split_ifs <;> try omega
    simp [rdW, MachineState.getMem, mm1, vc, v4, v3, v2, v1, mu8, u4, u3, u2, execInstrBr, MachineState.setReg, MachineState.setPC]
    dsimp [u1, execInstrBr]; split_ifs <;> rfl
  have ht1_w : ∀ off : Nat, off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 →
      rdW t1s (sb + 576 + off) = if off = 0 then m1s.getReg .x10 else if off = 8 then m1s.getReg .x11
      else if off = 16 then m1s.getReg .x12 else m1s.getReg .x13 := by
    intro off ho; rw [mt1s (sb + 576 + off) (by have := hsb.hi; unfold SCRATCH_BYTES at this; omega)]
    simp only [show sb + 0 + 576 = sb + 576 by omega, show sb + 0 + 576 + 8 = sb + 584 by omega,
      show sb + 0 + 576 + 16 = sb + 592 by omega, show sb + 0 + 576 + 24 = sb + 600 by omega]
    rcases ho with rfl | rfl | rfl | rfl <;> simp
  have hrun : GuardedRuns regions image st t1s 68 84 := by
    have h1 := ((r_a.thenDo r_ld1).thenDo r_ld2).thenDo r_c1
    simp only [instructionCycles] at h1
    exact ((h1.thenDo r_m1).thenDo r_st1)
  exact ⟨t1s, m1s.getReg .x10, m1s.getReg .x11, m1s.getReg .x12, m1s.getReg .x13,
    hrun, pt1s, ht1s_r, ht1s_mem, ht1_w, hm1_prod⟩

private theorem run_m_t2 {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hperm : DimPerms p k regions) (hb : BareissBounds B)
    (st t1s : State) (i j m : Nat) (hi : i < k) (hj : j ≤ i) (hml : m < j)
    (pt1s : t1s.pc = BitVec.ofNat 64 (4096 + 4 * 566))
    (g19 : st.getReg .x19 = BitVec.ofNat 64 i) (g20 : st.getReg .x20 = BitVec.ofNat 64 j)
    (g21 : st.getReg .x21 = BitVec.ofNat 64 m) (g27 : st.getReg .x27 = BitVec.ofNat 64 sb)
    (ht1s_r : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      r ≠ .x16 → r ≠ .x17 → r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 →
      r ≠ .x30 → r ≠ .x31 → t1s.getReg r = st.getReg r)
    (ht1s_mem : ∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW t1s a = rdW st a)
    (hLs : HasLamBefore st sb i j (gramMat B)) :
    let G := gramMat B
    ∃ m2s : State,
      GuardedRuns regions image t1s m2s 72 90 ∧
      m2s.pc = BitVec.ofNat 64 (4096 + 4 * 587) ∧
      m2s.mem = t1s.mem ∧
      m2s.getReg .x27 = BitVec.ofNat 64 sb ∧
      toI256 (m2s.getReg .x10) (m2s.getReg .x11) (m2s.getReg .x12) (m2s.getReg .x13) =
        bLam G i m * bLam G j m ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
        m2s.getReg r = st.getReg r) := by
  intro G
  have hm2 : m ≤ 2 := by omega
  have hi4 : i < 4 := by omega
  have hj4 : j < 4 := by omega
  have hm4 : m < 4 := by omega
  have hv_ad : ∀ off : Nat, off ≤ 640 → BitVec.ofNat 64 sb + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + off) :=
    fun off ho => bv64_add_off sb off (by have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by omega)
  let w1 := execInstrBr t1s (.ADDI .x5 .x19 4095)
  let w2 := execInstrBr w1 (.MUL .x5 .x19 .x5)
  let w3 := execInstrBr w2 (.SRLI .x5 .x5 1)
  let w4 := execInstrBr w3 (.ADD .x5 .x5 .x21)
  let w5 := execInstrBr w4 (.SLLI .x5 .x5 5)
  let w6 := execInstrBr w5 (.ADD .x5 .x27 .x5)
  have pw1 := b_pc_adv t1s 566 pt1s; have pw2 := b_pc_adv w1 567 pw1; have pw3 := b_pc_adv w2 568 pw2
  have pw4 := b_pc_adv w3 569 pw3; have pw5 := b_pc_adv w4 570 pw4; have pw6 := b_pc_adv w5 571 pw5
  have r_li := (((((b_pure (regions := regions) t1s 566 _ (by decide) pt1s dec_566).thenDo
    (b_pure (regions := regions) w1 567 _ (by decide) pw1 dec_567)).thenDo
    (b_pure (regions := regions) w2 568 _ (by decide) pw2 dec_568)).thenDo
    (b_pure (regions := regions) w3 569 _ (by decide) pw3 dec_569)).thenDo
    (b_pure (regions := regions) w4 570 _ (by decide) pw4 dec_570)).thenDo
    (b_pure (regions := regions) w5 571 _ (by decide) pw5 dec_571)
  have hw6_5 : w6.getReg .x5 = BitVec.ofNat 64 (sb + 32 * lamIdx i m) := by
    have h19 : t1s.getReg .x19 = BitVec.ofNat 64 i :=
      (ht1s_r .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g19
    have h21 : t1s.getReg .x21 = BitVec.ofNat 64 m :=
      (ht1s_r .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g21
    have h27 : t1s.getReg .x27 = BitVec.ofNat 64 sb :=
      (ht1s_r .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g27
    have hw1_5 : w1.getReg .x5 = BitVec.ofNat 64 i + signExtend12 4095#12 := by
      rw [show w1.getReg .x5 = t1s.getReg .x19 + signExtend12 4095#12 from gr_pc_eq (by decide), h19]
    have hw1_19 : w1.getReg .x19 = BitVec.ofNat 64 i :=
      (gr_pc_ne (by decide : Reg.x5 ≠ .x19)).trans h19
    have hw2_5 : w2.getReg .x5 = BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 4095#12) := by
      rw [show w2.getReg .x5 = w1.getReg .x19 * w1.getReg .x5 from gr_pc_eq (by decide), hw1_19, hw1_5]
    have hw3_5 : w3.getReg .x5 = (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 4095#12)) >>> 1 := by
      rw [show w3.getReg .x5 = w2.getReg .x5 >>> 1 from gr_pc_eq (by decide), hw2_5]
    have hw3_21 : w3.getReg .x21 = BitVec.ofNat 64 m :=
      (gr_pc_ne (by decide : Reg.x5 ≠ .x21)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x21)).trans <|
      (gr_pc_ne (by decide : Reg.x5 ≠ .x21)).trans h21
    have hw4_5 : w4.getReg .x5 = (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 4095#12)) >>> 1 + BitVec.ofNat 64 m := by
      rw [show w4.getReg .x5 = w3.getReg .x5 + w3.getReg .x21 from gr_pc_eq (by decide), hw3_5, hw3_21]
    have hw5_5 : w5.getReg .x5 = BitVec.ofNat 64 (32 * lamIdx i m) := by
      rw [show w5.getReg .x5 = w4.getReg .x5 <<< 5 from gr_pc_eq (by decide), hw4_5]
      exact bv64_lam_off_m i m (by omega) hi4
    have hw5_27 : w5.getReg .x27 = BitVec.ofNat 64 sb :=
      (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
      (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
      (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans h27
    rw [show w6.getReg .x5 = w5.getReg .x27 + w5.getReg .x5 from gr_pc_eq (by decide), hw5_27, hw5_5, bv64_add_nat]
  obtain ⟨w10, r_ld3, pw10, mw10, li0, li1, li2, li3, grw10⟩ :=
    run_ld256_a hsb hperm (idx := 572) (rs1 := .x5) (base := 288) (soff := 32 * lamIdx i m)
      (by decide) pw6 hw6_5 (by unfold lamIdx SCRATCH_BYTES; interval_cases i <;> interval_cases m <;> omega)
      (by omega) (by exact ⟨by decide, by decide, by decide, by decide⟩) rfl rfl rfl rfl
      (by unfold lamIdx SCRATCH_BYTES; interval_cases i <;> interval_cases m <;> omega) (by decide) (by decide)
      dec_572 dec_573 dec_574 dec_575
  let y1 := execInstrBr w10 (.ADDI .x5 .x20 4095)
  let y2 := execInstrBr y1 (.MUL .x5 .x20 .x5)
  let y3 := execInstrBr y2 (.SRLI .x5 .x5 1)
  let y4 := execInstrBr y3 (.ADD .x5 .x5 .x21)
  let y5 := execInstrBr y4 (.SLLI .x5 .x5 5)
  let y6 := execInstrBr y5 (.ADD .x5 .x27 .x5)
  have py1 := b_pc_adv w10 576 pw10; have py2 := b_pc_adv y1 577 py1; have py3 := b_pc_adv y2 578 py2
  have py4 := b_pc_adv y3 579 py3; have py5 := b_pc_adv y4 580 py4; have py6 := b_pc_adv y5 581 py5
  have r_lj := (((((b_pure (regions := regions) w10 576 _ (by decide) pw10 dec_576).thenDo
    (b_pure (regions := regions) y1 577 _ (by decide) py1 dec_577)).thenDo
    (b_pure (regions := regions) y2 578 _ (by decide) py2 dec_578)).thenDo
    (b_pure (regions := regions) y3 579 _ (by decide) py3 dec_579)).thenDo
    (b_pure (regions := regions) y4 580 _ (by decide) py4 dec_580)).thenDo
    (b_pure (regions := regions) y5 581 _ (by decide) py5 dec_581)
  have hy6_5 : y6.getReg .x5 = BitVec.ofNat 64 (sb + 32 * lamIdx j m) := by
    have hw10_k : ∀ r : Reg, r ≠ .x5 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → w10.getReg r = t1s.getReg r := fun r h5 h10 h11 h12 h13 =>
      (grw10 r h10 h11 h12 h13).trans <|
      (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <|
      (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans (gr_pc_ne h5.symm)
    have h20 : w10.getReg .x20 = BitVec.ofNat 64 j :=
      (hw10_k .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((ht1s_r .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g20)
    have h21 : w10.getReg .x21 = BitVec.ofNat 64 m :=
      (hw10_k .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((ht1s_r .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g21)
    have h27 : w10.getReg .x27 = BitVec.ofNat 64 sb :=
      (hw10_k .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((ht1s_r .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g27)
    have hy1_5 : y1.getReg .x5 = BitVec.ofNat 64 j + signExtend12 4095#12 := by
      rw [show y1.getReg .x5 = w10.getReg .x20 + signExtend12 4095#12 from gr_pc_eq (by decide), h20]
    have hy1_20 : y1.getReg .x20 = BitVec.ofNat 64 j :=
      (gr_pc_ne (by decide : Reg.x5 ≠ .x20)).trans h20
    have hy2_5 : y2.getReg .x5 = BitVec.ofNat 64 j * (BitVec.ofNat 64 j + signExtend12 4095#12) := by
      rw [show y2.getReg .x5 = y1.getReg .x20 * y1.getReg .x5 from gr_pc_eq (by decide), hy1_20, hy1_5]
    have hy3_5 : y3.getReg .x5 = (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + signExtend12 4095#12)) >>> 1 := by
      rw [show y3.getReg .x5 = y2.getReg .x5 >>> 1 from gr_pc_eq (by decide), hy2_5]
    have hy3_21 : y3.getReg .x21 = BitVec.ofNat 64 m :=
      (gr_pc_ne (by decide : Reg.x5 ≠ .x21)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x21)).trans <|
      (gr_pc_ne (by decide : Reg.x5 ≠ .x21)).trans h21
    have hy4_5 : y4.getReg .x5 = (BitVec.ofNat 64 j * (BitVec.ofNat 64 j + signExtend12 4095#12)) >>> 1 + BitVec.ofNat 64 m := by
      rw [show y4.getReg .x5 = y3.getReg .x5 + y3.getReg .x21 from gr_pc_eq (by decide), hy3_5, hy3_21]
    have hy5_5 : y5.getReg .x5 = BitVec.ofNat 64 (32 * lamIdx j m) := by
      rw [show y5.getReg .x5 = y4.getReg .x5 <<< 5 from gr_pc_eq (by decide), hy4_5]
      exact bv64_lam_off_m j m hml hj4
    have hy5_27 : y5.getReg .x27 = BitVec.ofNat 64 sb :=
      (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
      (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
      (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans h27
    rw [show y6.getReg .x5 = y5.getReg .x27 + y5.getReg .x5 from gr_pc_eq (by decide), hy5_27, hy5_5, bv64_add_nat]
  have hlj_off : 32 * lamIdx j m + 288 + 32 ≤ SCRATCH_BYTES := by
    unfold lamIdx SCRATCH_BYTES; interval_cases j <;> interval_cases m <;> omega
  let y7 := execInstrBr y6 (.LD .x14 .x5 288)
  let y8 := execInstrBr y7 (.LD .x15 .x5 296)
  let y9 := execInstrBr y8 (.LD .x16 .x5 304)
  let y10 := execInstrBr y9 (.LD .x17 .x5 312)
  let yc := execInstrBr y10 (.JAL .x1 280)
  have py7 := b_pc_adv y6 582 py6; have py8 := b_pc_adv y7 583 py7
  have py9 := b_pc_adv y8 584 py8; have py10 := b_pc_adv y9 585 py9
  have hla_j : ∀ off : Nat, off ≤ 320 → y6.getReg .x5 + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + 32 * lamIdx j m + off) :=
    fun off ho => by
      rw [hy6_5]
      have hhi := hsb.hi; have hlj := hlj_off; unfold SCRATCH_BYTES at hhi hlj
      exact bv64_add_off _ _ (by omega) (by omega)
  have hr_j : ∀ off : Nat, off = 288 ∨ off = 296 ∨ off = 304 ∨ off = 312 →
      regions.permits image (sb + 32 * lamIdx j m + off) 8 false = true := fun off ho => by
    rw [hsb.sb_eq, show scratchBase p k + 32 * lamIdx j m + off = scratchBase p k + (32 * lamIdx j m + off) by omega]
    exact hperm.scr_r _ (by omega) (by omega)
  have hmem_j : sb + 32 * lamIdx j m + 320 < MEMORY_BYTES := by
    unfold MEMORY_BYTES; have hhi := hsb.hi; have hlj := hlj_off; unfold SCRATCH_BYTES at hhi hlj; omega
  have hy7_5 : y7.getReg .x5 = y6.getReg .x5 := gr_pc_ne (by decide : Reg.x14 ≠ .x5)
  have hy8_5 : y8.getReg .x5 = y6.getReg .x5 := (gr_pc_ne (by decide : Reg.x15 ≠ .x5)).trans hy7_5
  have hy9_5 : y9.getReg .x5 = y6.getReg .x5 := (gr_pc_ne (by decide : Reg.x16 ≠ .x5)).trans hy8_5
  have r_ld4 := ((GuardedRuns.step_ld (regions := regions) (by decide) py6 dec_582 (hla_j 288 (by decide))
      (by omega) (by have := hsb.align; omega) (hr_j 288 (by decide))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) py7 dec_583 (by rw [hy7_5]; exact hla_j 296 (by decide))
      (by omega) (by have := hsb.align; omega) (hr_j 296 (by decide)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) py8 dec_584 (by rw [hy8_5]; exact hla_j 304 (by decide))
      (by omega) (by have := hsb.align; omega) (hr_j 304 (by decide))) |>.thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) py9 dec_585 (by rw [hy9_5]; exact hla_j 312 (by decide))
      (by omega) (by have := hsb.align; omega) (hr_j 312 (by decide)))
  have r_c2 := b_pure (regions := regions) y10 586 _ (by decide) py10 dec_586
  have pyc : yc.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
    have h1 : yc.pc = y10.pc + signExtend21 (280 : BitVec 21) := rfl
    have h2 : y10.pc = BitVec.ofNat 64 (4096 + 4 * 586) := py10
    rw [h1, h2]; exact pc_jal_586_656
  have hra_c2 : yc.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 587) :=
    (gr_pc_eq (by decide : Reg.x1 ≠ .x0)).trans (b_pc_adv y10 586 py10)
  obtain ⟨m2s, r_m2, pm2, mm2, hmul2, grm2⟩ := run_mul256 (regions := regions) yc pyc
  have pm2' : m2s.pc = BitVec.ofNat 64 (4096 + 4 * 587) := by
    rw [pm2, hra_c2]; exact even_pc_mask (by decide) (by decide)
  have hm2_27 : m2s.getReg .x27 = BitVec.ofNat 64 sb :=
    (grm2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
    (gr_pc_ne (by decide : Reg.x1 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x17 ≠ .x27)).trans <|
    (gr_pc_ne (by decide : Reg.x16 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x15 ≠ .x27)).trans <|
    (gr_pc_ne (by decide : Reg.x14 ≠ .x27)).trans <|
    (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
    (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
    (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
    (grw10 .x27 (by decide) (by decide) (by decide) (by decide)).trans <|
    (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
    (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
    (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
    (ht1s_r .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g27
  have hm2_prod : toI256 (m2s.getReg .x10) (m2s.getReg .x11) (m2s.getReg .x12) (m2s.getReg .x13) =
      bLam G i m * bLam G j m := by
    have hli_s : readI256 st (lamAddr sb i m 0) = bLam G i m := hLs i m (by omega) hi (Or.inr ⟨rfl, hml⟩)
    have hlj_s : readI256 st (lamAddr sb j m 0) = bLam G j m := hLs j m hml (by omega) (if hji : j = i then Or.inr ⟨hji, hml⟩ else Or.inl (by omega))
    have hbl1 : |bLam G i m| ≤ 2 ^ (36 * m + 37) := hb.b_le hm2 hi (by omega) (by omega) le_rfl
    have hbl2 : |bLam G j m| ≤ 2 ^ (36 * m + 37) := hb.b_le hm2 (by omega) (by omega) hml.le le_rfl
    have hpr2 : |bLam G i m * bLam G j m| < HALF256 := by
      rw [abs_mul]; unfold HALF256
      have : 2 ^ (36 * m + 37) * 2 ^ (36 * m + 37) ≤ (2 : Int) ^ 218 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul hbl1 hbl2 (abs_nonneg _) (by positivity)
      norm_num at this ⊢; linarith
    have ha_eq : toI256 (yc.getReg .x10) (yc.getReg .x11) (yc.getReg .x12) (yc.getReg .x13) = bLam G i m := by
      have hw_l : ∀ off, off < 32 → rdW t1s (lamAddr sb i m 0 + off) = rdW st (lamAddr sb i m 0 + off) := fun off ho =>
        ht1s_mem _ (by unfold lamAddr lamIdx; have := hsb.hi; unfold SCRATCH_BYTES at this; interval_cases i <;> interval_cases m <;> omega)
          (Or.inl (by unfold lamAddr lamIdx; interval_cases i <;> interval_cases m <;> omega))
      have hk_w10 : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → yc.getReg r = w10.getReg r :=
        fun r h1 h5 h14 h15 h16 h17 =>
          (gr_pc_ne h1.symm).trans <| (gr_pc_ne h17.symm).trans <| (gr_pc_ne h16.symm).trans <|
          (gr_pc_ne h15.symm).trans <| (gr_pc_ne h14.symm).trans <| (gr_pc_ne h5.symm).trans <|
          (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <|
          (gr_pc_ne h5.symm).trans (gr_pc_ne h5.symm)
      have hm_w6 : w6.mem = t1s.mem := by
        dsimp only [w6, w5, w4, w3, w2, w1, execInstrBr, MachineState.setReg, MachineState.setPC]
      have hli_off : ∀ off : Nat, rdW w6 (sb + 32 * lamIdx i m + 288 + off) = rdW t1s (lamAddr sb i m 0 + off) := fun off => by
        simp only [rdW, MachineState.getMem, hm_w6, lamAddr]; congr 2; omega
      have h10 : yc.getReg .x10 = rdW st (lamAddr sb i m 0) := by
        rw [hk_w10 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), li0]
        simpa only [Nat.add_zero] using (hli_off 0).trans (hw_l 0 (by decide))
      have h11 : yc.getReg .x11 = rdW st (lamAddr sb i m 0 + 8) :=
        (hk_w10 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
        li1.trans <| (hli_off 8).trans (hw_l 8 (by decide))
      have h12 : yc.getReg .x12 = rdW st (lamAddr sb i m 0 + 16) :=
        (hk_w10 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
        li2.trans <| (hli_off 16).trans (hw_l 16 (by decide))
      have h13 : yc.getReg .x13 = rdW st (lamAddr sb i m 0 + 24) :=
        (hk_w10 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans <|
        li3.trans <| (hli_off 24).trans (hw_l 24 (by decide))
      rw [h10, h11, h12, h13]; exact hli_s
    have hb_eq : toI256 (yc.getReg .x14) (yc.getReg .x15) (yc.getReg .x16) (yc.getReg .x17) = bLam G j m := by
      have hmt : y6.mem = t1s.mem := by
        dsimp only [y6, y5, y4, y3, y2, y1, execInstrBr, MachineState.setReg, MachineState.setPC]
        exact mw10
      have hw_l : ∀ off, off < 32 → rdW t1s (lamAddr sb j m 0 + off) = rdW st (lamAddr sb j m 0 + off) := fun off ho =>
        ht1s_mem _ (by unfold lamAddr lamIdx; have := hsb.hi; unfold SCRATCH_BYTES at this; interval_cases j <;> interval_cases m <;> omega)
          (Or.inl (by unfold lamAddr lamIdx; interval_cases j <;> interval_cases m <;> omega))
      have hy7m : y7.mem = y6.mem := mem_exec_ld y6 .x14 .x5 288
      have hy8m : y8.mem = y6.mem := (mem_exec_ld y7 .x15 .x5 296).trans hy7m
      have hy9m : y9.mem = y6.mem := (mem_exec_ld y8 .x16 .x5 304).trans hy8m
      have hyc_14 : yc.getReg .x14 = y7.getReg .x14 :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x14)).trans <| (gr_pc_ne (by decide : Reg.x17 ≠ .x14)).trans <|
        (gr_pc_ne (by decide : Reg.x16 ≠ .x14)).trans (gr_pc_ne (by decide : Reg.x15 ≠ .x14))
      have hyc_15 : yc.getReg .x15 = y8.getReg .x15 :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x15)).trans <| (gr_pc_ne (by decide : Reg.x17 ≠ .x15)).trans
        (gr_pc_ne (by decide : Reg.x16 ≠ .x15))
      have hyc_16 : yc.getReg .x16 = y9.getReg .x16 :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x16)).trans (gr_pc_ne (by decide : Reg.x17 ≠ .x16))
      have hyc_17 : yc.getReg .x17 = y10.getReg .x17 := gr_pc_ne (by decide : Reg.x1 ≠ .x17)
      have hadd0 : sb + 32 * lamIdx j m + 288 = lamAddr sb j m 0 := by unfold lamAddr; omega
      have hadd8 : sb + 32 * lamIdx j m + 296 = lamAddr sb j m 0 + 8 := by unfold lamAddr; omega
      have hadd16 : sb + 32 * lamIdx j m + 304 = lamAddr sb j m 0 + 16 := by unfold lamAddr; omega
      have hadd24 : sb + 32 * lamIdx j m + 312 = lamAddr sb j m 0 + 24 := by unfold lamAddr; omega
      have h14 : yc.getReg .x14 = rdW st (lamAddr sb j m 0) := by
        rw [hyc_14,
            b_ld_val y6 .x14 .x5 288 (sb + 32 * lamIdx j m + 288) (hla_j 288 (by decide)) (by decide),
            hadd0, show rdW y6 (lamAddr sb j m 0) = rdW t1s (lamAddr sb j m 0) by simp only [rdW, MachineState.getMem, hmt]]
        simpa only [Nat.add_zero] using hw_l 0 (by decide)
      have h15 : yc.getReg .x15 = rdW st (lamAddr sb j m 0 + 8) := by
        rw [hyc_15,
            b_ld_val y7 .x15 .x5 296 (sb + 32 * lamIdx j m + 296) (by rw [hy7_5]; exact hla_j 296 (by decide)) (by decide),
            hadd8, show rdW y7 (lamAddr sb j m 0 + 8) = rdW t1s (lamAddr sb j m 0 + 8) by simp only [rdW, MachineState.getMem, hy7m, hmt]]
        exact hw_l 8 (by decide)
      have h16 : yc.getReg .x16 = rdW st (lamAddr sb j m 0 + 16) := by
        rw [hyc_16,
            b_ld_val y8 .x16 .x5 304 (sb + 32 * lamIdx j m + 304) (by rw [hy8_5]; exact hla_j 304 (by decide)) (by decide),
            hadd16, show rdW y8 (lamAddr sb j m 0 + 16) = rdW t1s (lamAddr sb j m 0 + 16) by simp only [rdW, MachineState.getMem, hy8m, hmt]]
        exact hw_l 16 (by decide)
      have h17 : yc.getReg .x17 = rdW st (lamAddr sb j m 0 + 24) := by
        rw [hyc_17,
            b_ld_val y9 .x17 .x5 312 (sb + 32 * lamIdx j m + 312) (by rw [hy9_5]; exact hla_j 312 (by decide)) (by decide),
            hadd24, show rdW y9 (lamAddr sb j m 0 + 24) = rdW t1s (lamAddr sb j m 0 + 24) by simp only [rdW, MachineState.getMem, hy9m, hmt]]
        exact hw_l 24 (by decide)
      rw [h14, h15, h16, h17]; exact hlj_s
    exact toI256_mul_of_bounds hmul2 (by rw [ha_eq, hb_eq]; exact hpr2) |> fun h => by rwa [ha_eq, hb_eq] at h
  -- Load `T1` (`587..590`), subtract `T1 - a0..a3` (`591..604`).
  have hm2_mem : m2s.mem = t1s.mem := mm2.trans mw10
  have hm2_keep : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
      m2s.getReg r = st.getReg r := by
    intro r h1 h5 h6 h7 h28 h29 h30 h31 h10 h11 h12 h13 h14 h15 h16 h17
    rw [grm2 r h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31]
    have hyc_y6 : yc.getReg r = y6.getReg r :=
      (gr_pc_ne h1.symm).trans <| (gr_pc_ne h17.symm).trans <| (gr_pc_ne h16.symm).trans <|
      (gr_pc_ne h15.symm).trans (gr_pc_ne h14.symm)
    have hy6_w10 : y6.getReg r = w10.getReg r :=
      (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <|
      (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans (gr_pc_ne h5.symm)
    rw [hyc_y6, hy6_w10, grw10 r h10 h11 h12 h13]
    have hw6_t1s : w6.getReg r = t1s.getReg r :=
      (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <|
      (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans (gr_pc_ne h5.symm)
    rw [hw6_t1s]
    exact ht1s_r r h10 h11 h12 h13 h14 h15 h16 h17 h1 h5 h6 h7 h28 h29 h30 h31
  have hrun : GuardedRuns regions image t1s m2s 72 90 := by
    have h1 := (((r_li.thenDo r_ld3).thenDo r_lj).thenDo r_ld4).thenDo r_c2
    simp only [instructionCycles] at h1
    exact h1.thenDo r_m2
  exact ⟨m2s, hrun, pm2', hm2_mem, hm2_27, hm2_prod, hm2_keep⟩

private theorem run_m_sub {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hperm : DimPerms p k regions) (hb : BareissBounds B)
    (st t1s m2s : State) (v0 v1 v2 v3 : Limb) (i j m : Nat) (hi : i < k) (hj : j ≤ i) (hml : m < j)
    (pm2' : m2s.pc = BitVec.ofNat 64 (4096 + 4 * 587))
    (hm2_mem : m2s.mem = t1s.mem)
    (hm2_27 : m2s.getReg .x27 = BitVec.ofNat 64 sb)
    (ht1s_mem : ∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW t1s a = rdW st a)
    (ht1_w : ∀ off : Nat, off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 →
      rdW t1s (sb + 576 + off) = if off = 0 then v0 else if off = 8 then v1 else if off = 16 then v2 else v3)
    (hm1_prod : toI256 v0 v1 v2 v3 = bD (gramMat B) (m + 1) * bminor (gramMat B) i j m)
    (hm2_prod : toI256 (m2s.getReg .x10) (m2s.getReg .x11) (m2s.getReg .x12) (m2s.getReg .x13) =
      bLam (gramMat B) i m * bLam (gramMat B) j m)
    (hm2_keep : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
      m2s.getReg r = st.getReg r) :
    let G := gramMat B
    ∃ q14 : State,
      GuardedRuns regions image m2s q14 18 18 ∧
      q14.pc = BitVec.ofNat 64 (4096 + 4 * 605) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW q14 a = rdW st a) ∧
      toI256 (q14.getReg .x5) (q14.getReg .x6) (q14.getReg .x7) (q14.getReg .x28) =
        bD G (m + 1) * bminor G i j m - bLam G i m * bLam G j m ∧
      (∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
        q14.getReg r = st.getReg r) := by
  intro G
  have hm2 : m ≤ 2 := by omega
  have hv_ad : ∀ off : Nat, off ≤ 640 → BitVec.ofNat 64 sb + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + off) :=
    fun off ho => bv64_add_off sb off (by have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by omega)
  let z1 := execInstrBr m2s (.LD .x5 .x27 576)
  let z2 := execInstrBr z1 (.LD .x6 .x27 584)
  let z3 := execInstrBr z2 (.LD .x7 .x27 592)
  let z4 := execInstrBr z3 (.LD .x28 .x27 600)
  have pz1 := b_pc_adv m2s 587 pm2'; have pz2 := b_pc_adv z1 588 pz1
  have pz3 := b_pc_adv z2 589 pz2; have pz4 := b_pc_adv z3 590 pz3
  have r_ld5 := ((GuardedRuns.step_ld (regions := regions) (by decide) pm2' dec_587 (by rw [hm2_27]; exact hv_ad 576 (by decide))
      (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
      (by rw [hsb.sb_eq]; exact hperm.scr_r 576 (by unfold SCRATCH_BYTES; decide) (by decide))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pz1 dec_588 (by rw [show z1.getReg .x27 = m2s.getReg .x27 from rfl, hm2_27]; exact hv_ad 584 (by decide))
      (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
      (by rw [hsb.sb_eq]; exact hperm.scr_r 584 (by unfold SCRATCH_BYTES; decide) (by decide)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pz2 dec_589 (by rw [show z2.getReg .x27 = m2s.getReg .x27 from rfl, hm2_27]; exact hv_ad 592 (by decide))
      (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
      (by rw [hsb.sb_eq]; exact hperm.scr_r 592 (by unfold SCRATCH_BYTES; decide) (by decide))) |>.thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pz3 dec_590 (by rw [show z3.getReg .x27 = m2s.getReg .x27 from rfl, hm2_27]; exact hv_ad 600 (by decide))
      (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
      (by rw [hsb.sb_eq]; exact hperm.scr_r 600 (by unfold SCRATCH_BYTES; decide) (by decide)))
  let q1 := execInstrBr z4 (.SLTU .x29 .x5 .x10)
  let q2 := execInstrBr q1 (.SUB .x5 .x5 .x10)
  let q3 := execInstrBr q2 (.SLTU .x30 .x6 .x11)
  let q4 := execInstrBr q3 (.SUB .x6 .x6 .x11)
  let q5 := execInstrBr q4 (.SLTU .x31 .x6 .x29)
  let q6 := execInstrBr q5 (.SUB .x6 .x6 .x29)
  let q7 := execInstrBr q6 (.OR .x29 .x30 .x31)
  let q8 := execInstrBr q7 (.SLTU .x30 .x7 .x12)
  let q9 := execInstrBr q8 (.SUB .x7 .x7 .x12)
  let q10 := execInstrBr q9 (.SLTU .x31 .x7 .x29)
  let q11 := execInstrBr q10 (.SUB .x7 .x7 .x29)
  let q12 := execInstrBr q11 (.OR .x29 .x30 .x31)
  let q13 := execInstrBr q12 (.SUB .x28 .x28 .x13)
  let q14 := execInstrBr q13 (.SUB .x28 .x28 .x29)
  have pq1 := b_pc_adv z4 591 pz4; have pq2 := b_pc_adv q1 592 pq1; have pq3 := b_pc_adv q2 593 pq2
  have pq4 := b_pc_adv q3 594 pq3; have pq5 := b_pc_adv q4 595 pq4; have pq6 := b_pc_adv q5 596 pq5
  have pq7 := b_pc_adv q6 597 pq6; have pq8 := b_pc_adv q7 598 pq7; have pq9 := b_pc_adv q8 599 pq8
  have pq10 := b_pc_adv q9 600 pq9; have pq11 := b_pc_adv q10 601 pq10; have pq12 := b_pc_adv q11 602 pq11
  have pq13 := b_pc_adv q12 603 pq12; have pq14 := b_pc_adv q13 604 pq13
  have r_sub := (((((((((((((b_pure (regions := regions) z4 591 _ (by decide) pz4 dec_591).thenDo
    (b_pure (regions := regions) q1 592 _ (by decide) pq1 dec_592)).thenDo (b_pure (regions := regions) q2 593 _ (by decide) pq2 dec_593)).thenDo
    (b_pure (regions := regions) q3 594 _ (by decide) pq3 dec_594)).thenDo (b_pure (regions := regions) q4 595 _ (by decide) pq4 dec_595)).thenDo
    (b_pure (regions := regions) q5 596 _ (by decide) pq5 dec_596)).thenDo (b_pure (regions := regions) q6 597 _ (by decide) pq6 dec_597)).thenDo
    (b_pure (regions := regions) q7 598 _ (by decide) pq7 dec_598)).thenDo (b_pure (regions := regions) q8 599 _ (by decide) pq8 dec_599)).thenDo
    (b_pure (regions := regions) q9 600 _ (by decide) pq9 dec_600)).thenDo (b_pure (regions := regions) q10 601 _ (by decide) pq10 dec_601)).thenDo
    (b_pure (regions := regions) q11 602 _ (by decide) pq11 dec_602)).thenDo (b_pure (regions := regions) q12 603 _ (by decide) pq12 dec_603)).thenDo
    (b_pure (regions := regions) q13 604 _ (by decide) pq13 dec_604)
  have hnum_eq : toI256 (q14.getReg .x5) (q14.getReg .x6) (q14.getReg .x7) (q14.getReg .x28) =
      bD G (m + 1) * bminor G i j m - bLam G i m * bLam G j m := by
    have ht1_eq : toI256 (z4.getReg .x5) (z4.getReg .x6) (z4.getReg .x7) (z4.getReg .x28) = bD G (m + 1) * bminor G i j m := by
      have hz1_27 : z1.getReg .x27 = m2s.getReg .x27 := gr_pc_ne (by decide : Reg.x5 ≠ .x27)
      have hz2_27 : z2.getReg .x27 = m2s.getReg .x27 := (gr_pc_ne (by decide : Reg.x6 ≠ .x27)).trans hz1_27
      have hz3_27 : z3.getReg .x27 = m2s.getReg .x27 := (gr_pc_ne (by decide : Reg.x7 ≠ .x27)).trans hz2_27
      have hz1m : z1.mem = t1s.mem := (mem_exec_ld m2s .x5 .x27 576).trans hm2_mem
      have hz2m : z2.mem = t1s.mem := (mem_exec_ld z1 .x6 .x27 584).trans hz1m
      have hz3m : z3.mem = t1s.mem := (mem_exec_ld z2 .x7 .x27 592).trans hz2m
      have hz4_5 : z4.getReg .x5 = z1.getReg .x5 :=
        (gr_pc_ne (by decide : Reg.x28 ≠ .x5)).trans <| (gr_pc_ne (by decide : Reg.x7 ≠ .x5)).trans
        (gr_pc_ne (by decide : Reg.x6 ≠ .x5))
      have hz4_6 : z4.getReg .x6 = z2.getReg .x6 :=
        (gr_pc_ne (by decide : Reg.x28 ≠ .x6)).trans (gr_pc_ne (by decide : Reg.x7 ≠ .x6))
      have hz4_7 : z4.getReg .x7 = z3.getReg .x7 := gr_pc_ne (by decide : Reg.x28 ≠ .x7)
      have h5 : z4.getReg .x5 = v0 := by
        rw [hz4_5,
            b_ld_val m2s .x5 .x27 576 (sb + 576) (by rw [hm2_27]; exact hv_ad 576 (by decide)) (by decide),
            show rdW m2s (sb + 576) = rdW t1s (sb + 576) by simp only [rdW, MachineState.getMem, hm2_mem]]
        simpa only [Nat.add_zero, ite_true] using ht1_w 0 (by decide)
      have h6 : z4.getReg .x6 = v1 := by
        rw [hz4_6,
            b_ld_val z1 .x6 .x27 584 (sb + 584) (by rw [hz1_27, hm2_27]; exact hv_ad 584 (by decide)) (by decide),
            show rdW z1 (sb + 584) = rdW t1s (sb + 584) by simp only [rdW, MachineState.getMem, hz1m]]
        simpa using ht1_w 8 (by decide)
      have h7 : z4.getReg .x7 = v2 := by
        rw [hz4_7,
            b_ld_val z2 .x7 .x27 592 (sb + 592) (by rw [hz2_27, hm2_27]; exact hv_ad 592 (by decide)) (by decide),
            show rdW z2 (sb + 592) = rdW t1s (sb + 592) by simp only [rdW, MachineState.getMem, hz2m]]
        simpa using ht1_w 16 (by decide)
      have h28 : z4.getReg .x28 = v3 := by
        rw [b_ld_val z3 .x28 .x27 600 (sb + 600) (by rw [hz3_27, hm2_27]; exact hv_ad 600 (by decide)) (by decide),
            show rdW z3 (sb + 600) = rdW t1s (sb + 600) by simp only [rdW, MachineState.getMem, hz3m]]
        simpa using ht1_w 24 (by decide)
      rw [h5, h6, h7, h28]; exact hm1_prod
    have hbd1 : |bD G (m + 1)| ≤ 2 ^ (36 * (m + 1)) := by
      rw [abs_of_pos (hb.D_pos (m + 1) (by omega))]; exact hb.D_le (m + 1) (by omega)
    have hbu1 : |bminor G i j m| ≤ 2 ^ (36 * m + 37) := hb.b_le hm2 hi (by omega) (by omega) hml.le
    have hbl1 : |bLam G i m| ≤ 2 ^ (36 * m + 37) := hb.b_le hm2 hi (by omega) (by omega) le_rfl
    have hbl2 : |bLam G j m| ≤ 2 ^ (36 * m + 37) := hb.b_le hm2 (by omega) (by omega) hml.le le_rfl
    have hdiff_bd : -(HALF256 : Int) < bD G (m + 1) * bminor G i j m - bLam G i m * bLam G j m ∧
        bD G (m + 1) * bminor G i j m - bLam G i m * bLam G j m < HALF256 := by
      have p1 : |bD G (m + 1) * bminor G i j m| ≤ 2 ^ 217 := by
        have he1 : 36 * (m + 1) + (36 * m + 37) = 72 * m + 73 := by omega
        rw [abs_mul]
        calc |bD G (m + 1)| * |bminor G i j m|
            ≤ (2 : Int) ^ (36 * (m + 1)) * 2 ^ (36 * m + 37) := mul_le_mul hbd1 hbu1 (abs_nonneg _) (by positivity)
          _ = (2 : Int) ^ (72 * m + 73) := by rw [← pow_add, he1]
          _ ≤ (2 : Int) ^ 217 := pow_le_pow_right₀ (by norm_num) (by omega)
      have p2 : |bLam G i m * bLam G j m| ≤ 2 ^ 218 := by
        have he2 : 36 * m + 37 + (36 * m + 37) = 72 * m + 74 := by omega
        rw [abs_mul]
        calc |bLam G i m| * |bLam G j m|
            ≤ (2 : Int) ^ (36 * m + 37) * 2 ^ (36 * m + 37) := mul_le_mul hbl1 hbl2 (abs_nonneg _) (by positivity)
          _ = (2 : Int) ^ (72 * m + 74) := by rw [← pow_add, he2]
          _ ≤ (2 : Int) ^ 218 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 := abs_le.mp p1; have h2 := abs_le.mp p2
      have hcap : (2 : Int) ^ 217 + 2 ^ 218 < HALF256 := by unfold HALF256; norm_num
      constructor <;> linarith
    have hmod := sub256_mod_spec (z4.getReg .x5) (z4.getReg .x6) (z4.getReg .x7) (z4.getReg .x28)
      (z4.getReg .x10) (z4.getReg .x11) (z4.getReg .x12) (z4.getReg .x13)
    have hsub_u : toU256 (q14.getReg .x5) (q14.getReg .x6) (q14.getReg .x7) (q14.getReg .x28) =
        (toU256 (z4.getReg .x5) (z4.getReg .x6) (z4.getReg .x7) (z4.getReg .x28) + B256 -
         toU256 (z4.getReg .x10) (z4.getReg .x11) (z4.getReg .x12) (z4.getReg .x13)) % B256 := by
      simpa [q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, execInstrBr,
        MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, BitVec.ult] using hmod
    have hza : toI256 (z4.getReg .x10) (z4.getReg .x11) (z4.getReg .x12) (z4.getReg .x13) = bLam G i m * bLam G j m := by
      simpa [z4, z3, z2, z1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC] using hm2_prod
    exact toI256_of_sub_mod hsub_u (by rw [ht1_eq, hza]; exact hdiff_bd.1) (by rw [ht1_eq, hza]; exact hdiff_bd.2) |>
      fun h => by rwa [ht1_eq, hza] at h
  have hq14_keep : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
      q14.getReg r = st.getReg r := by
    intro r h1 h5 h6 h7 h28 h29 h30 h31 h10 h11 h12 h13 h14 h15 h16 h17
    have hq_z : q14.getReg r = z4.getReg r :=
      (gr_pc_ne h28.symm).trans <| (gr_pc_ne h28.symm).trans <| (gr_pc_ne h29.symm).trans <|
      (gr_pc_ne h7.symm).trans <| (gr_pc_ne h31.symm).trans <| (gr_pc_ne h7.symm).trans <|
      (gr_pc_ne h30.symm).trans <| (gr_pc_ne h29.symm).trans <| (gr_pc_ne h6.symm).trans <|
      (gr_pc_ne h31.symm).trans <| (gr_pc_ne h6.symm).trans <| (gr_pc_ne h30.symm).trans <|
      (gr_pc_ne h5.symm).trans (gr_pc_ne h29.symm)
    have hz_m : z4.getReg r = m2s.getReg r :=
      (gr_pc_ne h28.symm).trans <| (gr_pc_ne h7.symm).trans <|
      (gr_pc_ne h6.symm).trans (gr_pc_ne h5.symm)
    exact (hq_z.trans hz_m).trans (hm2_keep r h1 h5 h6 h7 h28 h29 h30 h31 h10 h11 h12 h13 h14 h15 h16 h17)
  -- Divide by `D[m]` if `m > 0`, else skip (605..620 -> 621).
  have hq14_mem : q14.mem = t1s.mem := by
    have hz4m : z4.mem = t1s.mem :=
      (mem_exec_ld z3 .x28 .x27 600).trans <| (mem_exec_ld z2 .x7 .x27 592).trans <|
      (mem_exec_ld z1 .x6 .x27 584).trans <| (mem_exec_ld m2s .x5 .x27 576).trans hm2_mem
    have hqm : q14.mem = z4.mem := rfl
    exact hqm.trans hz4m
  have hq14_m : ∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW q14 a = rdW st a := fun a ha ho => by
    rw [show rdW q14 a = rdW t1s a by simp only [rdW, MachineState.getMem, hq14_mem]]
    exact ht1s_mem a ha ho
  have h1 : GuardedRuns regions image m2s q14 18 18 := by
    have h := r_ld5.thenDo r_sub
    simp only [instructionCycles] at h
    exact h
  exact ⟨q14, h1, pq14, hq14_m, hnum_eq, hq14_keep⟩

private theorem run_m_div {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hperm : DimPerms p k regions) (hb : BareissBounds B)
    (st q14 : State) (i j m : Nat) (hi : i < k) (hj : j ≤ i) (hml : m < j)
    (pq14 : q14.pc = BitVec.ofNat 64 (4096 + 4 * 605))
    (g19 : st.getReg .x19 = BitVec.ofNat 64 i) (g20 : st.getReg .x20 = BitVec.ofNat 64 j)
    (g21 : st.getReg .x21 = BitVec.ofNat 64 m) (g23 : st.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (g24 : st.getReg .x24 = BitVec.ofNat 64 BBase) (g25 : st.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (g26 : st.getReg .x26 = BitVec.ofNat 64 k) (g27 : st.getReg .x27 = BitVec.ofNat 64 sb)
    (hq14_m : ∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW q14 a = rdW st a)
    (hnum_eq : toI256 (q14.getReg .x5) (q14.getReg .x6) (q14.getReg .x7) (q14.getReg .x28) =
      bD (gramMat B) (m + 1) * bminor (gramMat B) i j m - bLam (gramMat B) i m * bLam (gramMat B) j m)
    (hq14_keep : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
      q14.getReg r = st.getReg r)
    (hDs : HasD st sb i (gramMat B)) :
    let G := gramMat B
    ∃ ds : State,
      GuardedRunsLe regions image q14 ds 12086 12086 ∧
      ds.pc = BitVec.ofNat 64 (4096 + 4 * 621) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW ds a = rdW st a) ∧
      toI256 (ds.getReg .x5) (ds.getReg .x6) (ds.getReg .x7) (ds.getReg .x28) = bminor G i j (m + 1) ∧
      ds.getReg .x19 = BitVec.ofNat 64 i ∧ ds.getReg .x20 = BitVec.ofNat 64 j ∧ ds.getReg .x21 = BitVec.ofNat 64 m ∧
      ds.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ ds.getReg .x24 = BitVec.ofNat 64 BBase ∧
      ds.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ ds.getReg .x26 = BitVec.ofNat 64 k ∧
      ds.getReg .x27 = BitVec.ofNat 64 sb := by
  intro G
  have hm2 : m ≤ 2 := by omega
  have hq14_g21 : q14.getReg .x21 = BitVec.ofNat 64 m :=
    (hq14_keep .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g21
  have hq14_g27 : q14.getReg .x27 = BitVec.ofNat 64 sb :=
    (hq14_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g27
  by_cases hm0 : m = 0
  · subst hm0
    let ds := execInstrBr q14 (.BEQ .x21 .x0 64)
    have r_br := b_pure (regions := regions) q14 605 _ (by decide) pq14 dec_605
    have hpd : ds.pc = BitVec.ofNat 64 (4096 + 4 * 621) := by
      have heq : (q14.getReg .x21 == q14.getReg .x0) = true := beq_iff_eq.mpr (by rw [hq14_g21]; simp [MachineState.getReg])
      have hq14pc : q14.pc = BitVec.ofNat 64 (4096 + 4 * 605) := pq14
      dsimp only [ds, execInstrBr]; rw [ite_eq_left heq]; simp only [MachineState.setPC, hq14pc]; exact pc_beq_605_621
    have hds_m : ∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW ds a = rdW st a := fun a ha ho => by
      have hdm' : ds.mem = q14.mem := mem_exec_beq q14 .x21 .x0 64
      rw [show rdW ds a = rdW q14 a by simp only [rdW, MachineState.getMem, hdm']]
      exact hq14_m a ha ho
    have hds_r : ∀ r : Reg, ds.getReg r = q14.getReg r := getReg_exec_beq q14 .x21 .x0 64
    refine ⟨ds, (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_br)).mono (by omega) (by omega),
      hpd, hds_m, ?_,
      (hds_r .x19).trans ((hq14_keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g19),
      (hds_r .x20).trans ((hq14_keep .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g20),
      (hds_r .x21).trans hq14_g21,
      (hds_r .x23).trans ((hq14_keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g23),
      (hds_r .x24).trans ((hq14_keep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g24),
      (hds_r .x25).trans ((hq14_keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g25),
      (hds_r .x26).trans ((hq14_keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g26),
      (hds_r .x27).trans hq14_g27⟩
    have hid := bareiss_step_0 (i := i) (j := j) G hb.symm (by omega) hi (by omega)
    rw [hds_r .x5, hds_r .x6, hds_r .x7, hds_r .x28, hnum_eq, hid, one_mul]
  · have hnz : q14.getReg .x21 ≠ 0#64 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [hq14_g21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact hm0 this
    let e0 := execInstrBr q14 (.BEQ .x21 .x0 64)
    let e1 := execInstrBr e0 (.ADDI .x10 .x5 0)
    let e2 := execInstrBr e1 (.ADDI .x11 .x6 0)
    let e3 := execInstrBr e2 (.ADDI .x12 .x7 0)
    let e4 := execInstrBr e3 (.ADDI .x13 .x28 0)
    let e5 := execInstrBr e4 (.SLLI .x29 .x21 5)
    let e6 := execInstrBr e5 (.ADD .x29 .x27 .x29)
    let e7 := execInstrBr e6 (.LD .x14 .x29 128)
    let e8 := execInstrBr e7 (.LD .x15 .x29 136)
    let e9 := execInstrBr e8 (.LD .x16 .x29 144)
    let e10 := execInstrBr e9 (.LD .x17 .x29 152)
    let ec := execInstrBr e10 (.JAL .x1 576)
    have pe0 : e0.pc = BitVec.ofNat 64 (4096 + 4 * 606) := by
      have hne : (q14.getReg .x21 == q14.getReg .x0) = false := beq_eq_false_iff_ne.mpr (by rw [show q14.getReg .x0 = 0#64 by simp [MachineState.getReg]]; exact hnz)
      dsimp only [e0, execInstrBr]; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, MachineState.setPC]
      exact b_pc_adv q14 605 pq14
    have pe1 := b_pc_adv e0 606 pe0; have pe2 := b_pc_adv e1 607 pe1; have pe3 := b_pc_adv e2 608 pe2
    have pe4 := b_pc_adv e3 609 pe3; have pe5 := b_pc_adv e4 610 pe4; have pe6 := b_pc_adv e5 611 pe5
    have pe7 := b_pc_adv e6 612 pe6; have pe8 := b_pc_adv e7 613 pe7; have pe9 := b_pc_adv e8 614 pe8
    have pe10 := b_pc_adv e9 615 pe9
    have he0_r : ∀ r : Reg, e0.getReg r = q14.getReg r := getReg_exec_beq q14 .x21 .x0 64
    have he4_k : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → e4.getReg r = q14.getReg r :=
      fun r h10 h11 h12 h13 =>
        (gr_pc_ne h13.symm).trans <| (gr_pc_ne h12.symm).trans <|
        (gr_pc_ne h11.symm).trans <| (gr_pc_ne h10.symm).trans (he0_r r)
    have he6_29 : e6.getReg .x29 = BitVec.ofNat 64 (sb + 32 * m) := by
      have hm_lt : m < 2 ^ 59 := by omega
      have he5_29 : e5.getReg .x29 = BitVec.ofNat 64 (32 * m) := by
        have h1 : e5.getReg .x29 = e4.getReg .x21 <<< 5 := gr_pc_eq (by decide : Reg.x29 ≠ .x0)
        rw [h1, he4_k .x21 (by decide) (by decide) (by decide) (by decide), hq14_g21]
        exact bv64_slli5_of_lt m hm_lt
      have he5_27 : e5.getReg .x27 = BitVec.ofNat 64 sb :=
        (gr_pc_ne (by decide : Reg.x29 ≠ .x27)).trans <|
        (he4_k .x27 (by decide) (by decide) (by decide) (by decide)).trans hq14_g27
      have h6 : e6.getReg .x29 = e5.getReg .x27 + e5.getReg .x29 := gr_pc_eq (by decide : Reg.x29 ≠ .x0)
      rw [h6, he5_27, he5_29, bv64_add_nat]
    have hd_off : ∀ off : Nat, off ≤ 160 → e6.getReg .x29 + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + 32 * m + off) :=
      fun off ho => by
        rw [he6_29]
        have hhi := hsb.hi; unfold SCRATCH_BYTES at hhi
        exact bv64_add_off _ _ (by omega) (by omega)
    have he7_29 : e7.getReg .x29 = e6.getReg .x29 := gr_pc_ne (by decide : Reg.x14 ≠ .x29)
    have he8_29 : e8.getReg .x29 = e6.getReg .x29 := (gr_pc_ne (by decide : Reg.x15 ≠ .x29)).trans he7_29
    have he9_29 : e9.getReg .x29 = e6.getReg .x29 := (gr_pc_ne (by decide : Reg.x16 ≠ .x29)).trans he8_29
    have hdm_mem : sb + 32 * m + 160 < MEMORY_BYTES := by
      unfold MEMORY_BYTES; have hhi := hsb.hi; unfold SCRATCH_BYTES at hhi; omega
    have hr_d : ∀ off : Nat, off = 128 ∨ off = 136 ∨ off = 144 ∨ off = 152 →
        regions.permits image (sb + 32 * m + off) 8 false = true := fun off ho => by
      rw [hsb.sb_eq, show scratchBase p k + 32 * m + off = scratchBase p k + (32 * m + off) by omega]
      exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)
    have r_dp := ((((((((((b_pure (regions := regions) q14 605 _ (by decide) pq14 dec_605).thenDo
      (b_pure (regions := regions) e0 606 _ (by decide) pe0 dec_606)).thenDo (b_pure (regions := regions) e1 607 _ (by decide) pe1 dec_607)).thenDo
      (b_pure (regions := regions) e2 608 _ (by decide) pe2 dec_608)).thenDo (b_pure (regions := regions) e3 609 _ (by decide) pe3 dec_609)).thenDo
      (b_pure (regions := regions) e4 610 _ (by decide) pe4 dec_610)).thenDo (b_pure (regions := regions) e5 611 _ (by decide) pe5 dec_611)).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pe6 dec_612 (hd_off 128 (by decide))
        (by omega) (by have := hsb.align; omega) (hr_d 128 (by decide)))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pe7 dec_613 (by rw [he7_29]; exact hd_off 136 (by decide))
        (by omega) (by have := hsb.align; omega) (hr_d 136 (by decide)))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pe8 dec_614 (by rw [he8_29]; exact hd_off 144 (by decide))
        (by omega) (by have := hsb.align; omega) (hr_d 144 (by decide)))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pe9 dec_615 (by rw [he9_29]; exact hd_off 152 (by decide))
        (by omega) (by have := hsb.align; omega) (hr_d 152 (by decide))) |>.thenDo
      (b_pure (regions := regions) e10 616 _ (by decide) pe10 dec_616)
    have pec : ec.pc = BitVec.ofNat 64 (4096 + 4 * 760) := by
      have h1 : ec.pc = e10.pc + signExtend21 (576 : BitVec 21) := rfl
      have h2 : e10.pc = BitVec.ofNat 64 (4096 + 4 * 616) := pe10
      rw [h1, h2]; exact pc_jal_616_760
    have hra_ec : ec.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 617) :=
      (gr_pc_eq (by decide : Reg.x1 ≠ .x0)).trans (b_pc_adv e10 616 pe10)
    have hec_e4 : ∀ r : Reg, r ≠ .x1 → r ≠ .x29 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → ec.getReg r = e4.getReg r :=
      fun r h1 h29 h14 h15 h16 h17 =>
        (gr_pc_ne h1.symm).trans <| (gr_pc_ne h17.symm).trans <| (gr_pc_ne h16.symm).trans <|
        (gr_pc_ne h15.symm).trans <| (gr_pc_ne h14.symm).trans <| (gr_pc_ne h29.symm).trans (gr_pc_ne h29.symm)
    have hec_n : toI256 (ec.getReg .x10) (ec.getReg .x11) (ec.getReg .x12) (ec.getReg .x13) =
        bD G (m + 1) * bminor G i j m - bLam G i m * bLam G j m := by
      have h10 : ec.getReg .x10 = q14.getReg .x5 := by
        have ha : e4.getReg .x10 = e1.getReg .x10 :=
          (gr_pc_ne (by decide : Reg.x13 ≠ .x10)).trans <| (gr_pc_ne (by decide : Reg.x12 ≠ .x10)).trans (gr_pc_ne (by decide : Reg.x11 ≠ .x10))
        have hb' : e1.getReg .x10 = e0.getReg .x5 + signExtend12 0 := gr_pc_eq (by decide : Reg.x10 ≠ .x0)
        rw [hec_e4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            ha, hb', he0_r .x5, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
      have h11 : ec.getReg .x11 = q14.getReg .x6 := by
        have ha : e4.getReg .x11 = e2.getReg .x11 :=
          (gr_pc_ne (by decide : Reg.x13 ≠ .x11)).trans (gr_pc_ne (by decide : Reg.x12 ≠ .x11))
        have hb' : e2.getReg .x11 = e1.getReg .x6 + signExtend12 0 := gr_pc_eq (by decide : Reg.x11 ≠ .x0)
        have hc : e1.getReg .x6 = e0.getReg .x6 := gr_pc_ne (by decide : Reg.x10 ≠ .x6)
        rw [hec_e4 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            ha, hb', hc, he0_r .x6, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
      have h12 : ec.getReg .x12 = q14.getReg .x7 := by
        have ha : e4.getReg .x12 = e3.getReg .x12 := gr_pc_ne (by decide : Reg.x13 ≠ .x12)
        have hb' : e3.getReg .x12 = e2.getReg .x7 + signExtend12 0 := gr_pc_eq (by decide : Reg.x12 ≠ .x0)
        have hc : e2.getReg .x7 = e0.getReg .x7 :=
          (gr_pc_ne (by decide : Reg.x11 ≠ .x7)).trans (gr_pc_ne (by decide : Reg.x10 ≠ .x7))
        rw [hec_e4 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            ha, hb', hc, he0_r .x7, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
      have h13 : ec.getReg .x13 = q14.getReg .x28 := by
        have hb' : e4.getReg .x13 = e3.getReg .x28 + signExtend12 0 := gr_pc_eq (by decide : Reg.x13 ≠ .x0)
        have hc : e3.getReg .x28 = e0.getReg .x28 :=
          (gr_pc_ne (by decide : Reg.x12 ≠ .x28)).trans <| (gr_pc_ne (by decide : Reg.x11 ≠ .x28)).trans (gr_pc_ne (by decide : Reg.x10 ≠ .x28))
        rw [hec_e4 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hb', hc, he0_r .x28, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
      rw [h10, h11, h12, h13]; exact hnum_eq
    have he6_m : e6.mem = q14.mem := by
      have h0 : e0.mem = q14.mem := mem_exec_beq q14 .x21 .x0 64
      have h1 : e1.mem = e0.mem := mem_exec_addi e0 .x10 .x5 0
      have h2 : e2.mem = e1.mem := mem_exec_addi e1 .x11 .x6 0
      have h3 : e3.mem = e2.mem := mem_exec_addi e2 .x12 .x7 0
      have h4 : e4.mem = e3.mem := mem_exec_addi e3 .x13 .x28 0
      have h5 : e5.mem = e4.mem := mem_exec_slli e4 .x29 .x21 5
      have h6 : e6.mem = e5.mem := mem_exec_add e5 .x29 .x27 .x29
      exact h6.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans h0)))))
    have hec_d : toI256 (ec.getReg .x14) (ec.getReg .x15) (ec.getReg .x16) (ec.getReg .x17) = bD G m := by
      have he7m : e7.mem = q14.mem := (mem_exec_ld e6 .x14 .x29 128).trans he6_m
      have he8m : e8.mem = q14.mem := (mem_exec_ld e7 .x15 .x29 136).trans he7m
      have he9m : e9.mem = q14.mem := (mem_exec_ld e8 .x16 .x29 144).trans he8m
      have hw : ∀ off, off < 32 → rdW q14 (dAddr sb m 0 + off) = rdW st (dAddr sb m 0 + off) := fun off ho =>
        hq14_m _ (by unfold dAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (Or.inl (by unfold dAddr; omega))
      have hda0 : sb + 32 * m + 128 = dAddr sb m 0 := by unfold dAddr; omega
      have hda8 : sb + 32 * m + 136 = dAddr sb m 0 + 8 := by unfold dAddr; omega
      have hda16 : sb + 32 * m + 144 = dAddr sb m 0 + 16 := by unfold dAddr; omega
      have hda24 : sb + 32 * m + 152 = dAddr sb m 0 + 24 := by unfold dAddr; omega
      have hec_14 : ec.getReg .x14 = e7.getReg .x14 :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x14)).trans <| (gr_pc_ne (by decide : Reg.x17 ≠ .x14)).trans <|
        (gr_pc_ne (by decide : Reg.x16 ≠ .x14)).trans (gr_pc_ne (by decide : Reg.x15 ≠ .x14))
      have hec_15 : ec.getReg .x15 = e8.getReg .x15 :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x15)).trans <| (gr_pc_ne (by decide : Reg.x17 ≠ .x15)).trans (gr_pc_ne (by decide : Reg.x16 ≠ .x15))
      have hec_16 : ec.getReg .x16 = e9.getReg .x16 :=
        (gr_pc_ne (by decide : Reg.x1 ≠ .x16)).trans (gr_pc_ne (by decide : Reg.x17 ≠ .x16))
      have hec_17 : ec.getReg .x17 = e10.getReg .x17 := gr_pc_ne (by decide : Reg.x1 ≠ .x17)
      have h14 : ec.getReg .x14 = rdW st (dAddr sb m 0) := by
        rw [hec_14,
            b_ld_val e6 .x14 .x29 128 (sb + 32 * m + 128) (hd_off 128 (by decide)) (by decide),
            hda0, show rdW e6 (dAddr sb m 0) = rdW q14 (dAddr sb m 0) by simp only [rdW, MachineState.getMem, he6_m]]
        simpa only [Nat.add_zero] using hw 0 (by decide)
      have h15 : ec.getReg .x15 = rdW st (dAddr sb m 0 + 8) := by
        rw [hec_15,
            b_ld_val e7 .x15 .x29 136 (sb + 32 * m + 136) (by rw [he7_29]; exact hd_off 136 (by decide)) (by decide),
            hda8, show rdW e7 (dAddr sb m 0 + 8) = rdW q14 (dAddr sb m 0 + 8) by simp only [rdW, MachineState.getMem, he7m]]
        exact hw 8 (by decide)
      have h16 : ec.getReg .x16 = rdW st (dAddr sb m 0 + 16) := by
        rw [hec_16,
            b_ld_val e8 .x16 .x29 144 (sb + 32 * m + 144) (by rw [he8_29]; exact hd_off 144 (by decide)) (by decide),
            hda16, show rdW e8 (dAddr sb m 0 + 16) = rdW q14 (dAddr sb m 0 + 16) by simp only [rdW, MachineState.getMem, he8m]]
        exact hw 16 (by decide)
      have h17 : ec.getReg .x17 = rdW st (dAddr sb m 0 + 24) := by
        rw [hec_17,
            b_ld_val e9 .x17 .x29 152 (sb + 32 * m + 152) (by rw [he9_29]; exact hd_off 152 (by decide)) (by decide),
            hda24, show rdW e9 (dAddr sb m 0 + 24) = rdW q14 (dAddr sb m 0 + 24) by simp only [rdW, MachineState.getMem, he9m]]
        exact hw 24 (by decide)
      rw [h14, h15, h16, h17]; exact hDs m (by omega)
    have hid : bD G (m + 1) * bminor G i j m - bLam G i m * bLam G j m = bD G m * bminor G i j (m + 1) := by
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl
      · exact bareiss_step_1 (i := i) (j := j) G hb.symm (by omega) hi (by omega)
      · exact bareiss_step_2 (i := i) (j := j) G hb.symm (by omega) hi (by omega)
    have hn_gt : -(HALF256 : Int) < toI256 (ec.getReg .x10) (ec.getReg .x11) (ec.getReg .x12) (ec.getReg .x13) := by
      rw [hec_n]
      have hbd1 : |bD G (m + 1)| ≤ 2 ^ (36 * (m + 1)) := by rw [abs_of_pos (hb.D_pos (m + 1) (by omega))]; exact hb.D_le (m + 1) (by omega)
      have hbu1 : |bminor G i j m| ≤ 2 ^ (36 * m + 37) := hb.b_le hm2 hi (by omega) (by omega) hml.le
      have hbl1 : |bLam G i m| ≤ 2 ^ (36 * m + 37) := hb.b_le hm2 hi (by omega) (by omega) le_rfl
      have hbl2 : |bLam G j m| ≤ 2 ^ (36 * m + 37) := hb.b_le hm2 (by omega) (by omega) hml.le le_rfl
      have p1 : |bD G (m + 1) * bminor G i j m| ≤ 2 ^ 217 := by
        have he1 : 36 * (m + 1) + (36 * m + 37) = 72 * m + 73 := by omega
        rw [abs_mul]
        calc |bD G (m + 1)| * |bminor G i j m|
            ≤ (2 : Int) ^ (36 * (m + 1)) * 2 ^ (36 * m + 37) := mul_le_mul hbd1 hbu1 (abs_nonneg _) (by positivity)
          _ = (2 : Int) ^ (72 * m + 73) := by rw [← pow_add, he1]
          _ ≤ (2 : Int) ^ 217 := pow_le_pow_right₀ (by norm_num) (by omega)
      have p2 : |bLam G i m * bLam G j m| ≤ 2 ^ 218 := by
        have he2 : 36 * m + 37 + (36 * m + 37) = 72 * m + 74 := by omega
        rw [abs_mul]
        calc |bLam G i m| * |bLam G j m|
            ≤ (2 : Int) ^ (36 * m + 37) * 2 ^ (36 * m + 37) := mul_le_mul hbl1 hbl2 (abs_nonneg _) (by positivity)
          _ = (2 : Int) ^ (72 * m + 74) := by rw [← pow_add, he2]
          _ ≤ (2 : Int) ^ 218 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 := abs_le.mp p1; have h2 := abs_le.mp p2
      have hcap : (2 : Int) ^ 217 + 2 ^ 218 < HALF256 := by unfold HALF256; norm_num
      linarith
    obtain ⟨dv, r_dv, pdv, mdv, hq_dv, grdv⟩ :=
      run_div_exact_s256 (regions := regions) ec pec hn_gt (by rw [hec_d]; exact hb.D_pos m (by omega))
        (by rw [hec_n, hec_d, hid]; exact dvd_mul_right _ _)
    have pdv' : dv.pc = BitVec.ofNat 64 (4096 + 4 * 617) := by
      rw [pdv, hra_ec]; exact even_pc_mask (by decide) (by decide)
    let f1 := execInstrBr dv (.ADDI .x5 .x10 0)
    let f2 := execInstrBr f1 (.ADDI .x6 .x11 0)
    let f3 := execInstrBr f2 (.ADDI .x7 .x12 0)
    let f4 := execInstrBr f3 (.ADDI .x28 .x13 0)
    have pf1 := b_pc_adv dv 617 pdv'; have pf2 := b_pc_adv f1 618 pf1
    have pf3 := b_pc_adv f2 619 pf2; have pf4 := b_pc_adv f3 620 pf3
    have r_mv := (((b_pure (regions := regions) dv 617 _ (by decide) pdv' dec_617).thenDo
      (b_pure (regions := regions) f1 618 _ (by decide) pf1 dec_618)).thenDo
      (b_pure (regions := regions) f2 619 _ (by decide) pf2 dec_619)).thenDo
      (b_pure (regions := regions) f3 620 _ (by decide) pf3 dec_620)
    have hdv_keep : ∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 →
        r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → f4.getReg r = q14.getReg r := by
      intro r h10 h11 h12 h13 h14 h15 h16 h17 h1 h5 h6 h7 h28 h29 h30 h31 h8 h9 h18
      have hf_dv : f4.getReg r = dv.getReg r :=
        (gr_pc_ne h28.symm).trans <| (gr_pc_ne h7.symm).trans <| (gr_pc_ne h6.symm).trans (gr_pc_ne h5.symm)
      rw [hf_dv, grdv r h10 h11 h12 h13 h1 h5 h6 h7 h28 h29 h30 h31 h8 h9 h18,
          hec_e4 r h1 h29 h14 h15 h16 h17, he4_k r h10 h11 h12 h13]
    have hf4_m : f4.mem = q14.mem := by
      have hm1 : f1.mem = dv.mem := mem_exec_addi dv .x5 .x10 0
      have hm2 : f2.mem = f1.mem := mem_exec_addi f1 .x6 .x11 0
      have hm3 : f3.mem = f2.mem := mem_exec_addi f2 .x7 .x12 0
      have hm4 : f4.mem = f3.mem := mem_exec_addi f3 .x28 .x13 0
      have hmc : ec.mem = e10.mem := mem_exec_jal e10 .x1 576
      have hm10 : e10.mem = q14.mem :=
        (mem_exec_ld e9 .x17 .x29 152).trans <| (mem_exec_ld e8 .x16 .x29 144).trans <|
        (mem_exec_ld e7 .x15 .x29 136).trans <| (mem_exec_ld e6 .x14 .x29 128).trans he6_m
      exact hm4.trans (hm3.trans (hm2.trans (hm1.trans (mdv.trans (hmc.trans hm10)))))
    have hdp_r : GuardedRuns regions image q14 ec 12 12 := by
      simpa only [instructionCycles] using r_dp
    have hmv_r : GuardedRuns regions image dv f4 4 4 := by
      simpa only [instructionCycles] using r_mv
    refine ⟨f4, ((GuardedRunsLe.of_exact hdp_r).thenDo r_dv).thenDo (GuardedRunsLe.of_exact hmv_r) |>.mono (by omega) (by omega),
      pf4, fun a ha ho => by
        rw [show rdW f4 a = rdW q14 a by simp only [rdW, MachineState.getMem, hf4_m]]
        exact hq14_m a ha ho, ?_,
      (hdv_keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hq14_keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g19),
      (hdv_keep .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hq14_keep .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g20),
      (hdv_keep .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hq14_g21,
      (hdv_keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hq14_keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g23),
      (hdv_keep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hq14_keep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g24),
      (hdv_keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hq14_keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g25),
      (hdv_keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hq14_keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g26),
      (hdv_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hq14_g27⟩
    have h5 : f4.getReg .x5 = dv.getReg .x10 := by
      have ha : f4.getReg .x5 = f1.getReg .x5 :=
        (gr_pc_ne (by decide : Reg.x28 ≠ .x5)).trans <| (gr_pc_ne (by decide : Reg.x7 ≠ .x5)).trans (gr_pc_ne (by decide : Reg.x6 ≠ .x5))
      have hb' : f1.getReg .x5 = dv.getReg .x10 + signExtend12 0 := gr_pc_eq (by decide : Reg.x5 ≠ .x0)
      rw [ha, hb', show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have h6 : f4.getReg .x6 = dv.getReg .x11 := by
      have ha : f4.getReg .x6 = f2.getReg .x6 :=
        (gr_pc_ne (by decide : Reg.x28 ≠ .x6)).trans (gr_pc_ne (by decide : Reg.x7 ≠ .x6))
      have hb' : f2.getReg .x6 = f1.getReg .x11 + signExtend12 0 := gr_pc_eq (by decide : Reg.x6 ≠ .x0)
      have hc : f1.getReg .x11 = dv.getReg .x11 := gr_pc_ne (by decide : Reg.x5 ≠ .x11)
      rw [ha, hb', hc, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have h7 : f4.getReg .x7 = dv.getReg .x12 := by
      have ha : f4.getReg .x7 = f3.getReg .x7 := gr_pc_ne (by decide : Reg.x28 ≠ .x7)
      have hb' : f3.getReg .x7 = f2.getReg .x12 + signExtend12 0 := gr_pc_eq (by decide : Reg.x7 ≠ .x0)
      have hc : f2.getReg .x12 = dv.getReg .x12 :=
        (gr_pc_ne (by decide : Reg.x6 ≠ .x12)).trans (gr_pc_ne (by decide : Reg.x5 ≠ .x12))
      rw [ha, hb', hc, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have h28 : f4.getReg .x28 = dv.getReg .x13 := by
      have hb' : f4.getReg .x28 = f3.getReg .x13 + signExtend12 0 := gr_pc_eq (by decide : Reg.x28 ≠ .x0)
      have hc : f3.getReg .x13 = dv.getReg .x13 :=
        (gr_pc_ne (by decide : Reg.x7 ≠ .x13)).trans <| (gr_pc_ne (by decide : Reg.x6 ≠ .x13)).trans (gr_pc_ne (by decide : Reg.x5 ≠ .x13))
      rw [hb', hc, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    rw [h5, h6, h7, h28, hq_dv, hec_n, hec_d, hid, Int.mul_ediv_cancel_left _ (hb.D_pos m (by omega)).ne']

private theorem run_m_sub_div {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hperm : DimPerms p k regions) (hb : BareissBounds B)
    (st t1s m2s : State) (v0 v1 v2 v3 : Limb) (i j m : Nat) (hi : i < k) (hj : j ≤ i) (hml : m < j)
    (pm2' : m2s.pc = BitVec.ofNat 64 (4096 + 4 * 587))
    (hm2_mem : m2s.mem = t1s.mem)
    (hm2_27 : m2s.getReg .x27 = BitVec.ofNat 64 sb)
    (g19 : st.getReg .x19 = BitVec.ofNat 64 i) (g20 : st.getReg .x20 = BitVec.ofNat 64 j)
    (g21 : st.getReg .x21 = BitVec.ofNat 64 m) (g23 : st.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (g24 : st.getReg .x24 = BitVec.ofNat 64 BBase) (g25 : st.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (g26 : st.getReg .x26 = BitVec.ofNat 64 k) (g27 : st.getReg .x27 = BitVec.ofNat 64 sb)
    (ht1s_mem : ∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW t1s a = rdW st a)
    (ht1_w : ∀ off : Nat, off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 →
      rdW t1s (sb + 576 + off) = if off = 0 then v0 else if off = 8 then v1 else if off = 16 then v2 else v3)
    (hm1_prod : toI256 v0 v1 v2 v3 = bD (gramMat B) (m + 1) * bminor (gramMat B) i j m)
    (hm2_prod : toI256 (m2s.getReg .x10) (m2s.getReg .x11) (m2s.getReg .x12) (m2s.getReg .x13) =
      bLam (gramMat B) i m * bLam (gramMat B) j m)
    (hm2_keep : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 →
      m2s.getReg r = st.getReg r)
    (hDs : HasD st sb i (gramMat B)) :
    let G := gramMat B
    ∃ ds : State,
      GuardedRunsLe regions image m2s ds 12104 12104 ∧
      ds.pc = BitVec.ofNat 64 (4096 + 4 * 621) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 576 ∨ sb + 608 ≤ a) → rdW ds a = rdW st a) ∧
      toI256 (ds.getReg .x5) (ds.getReg .x6) (ds.getReg .x7) (ds.getReg .x28) = bminor G i j (m + 1) ∧
      ds.getReg .x19 = BitVec.ofNat 64 i ∧ ds.getReg .x20 = BitVec.ofNat 64 j ∧ ds.getReg .x21 = BitVec.ofNat 64 m ∧
      ds.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ ds.getReg .x24 = BitVec.ofNat 64 BBase ∧
      ds.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ ds.getReg .x26 = BitVec.ofNat 64 k ∧
      ds.getReg .x27 = BitVec.ofNat 64 sb := by
  obtain ⟨q14, h1, pq14, hq14_m, hnum_eq, hq14_keep⟩ :=
    run_m_sub hk hsb hperm hb st t1s m2s v0 v1 v2 v3 i j m hi hj hml pm2' hm2_mem hm2_27 ht1s_mem ht1_w hm1_prod hm2_prod hm2_keep
  obtain ⟨ds, r_div, pds, mds, hds_u, ds19, ds20, ds21, ds23, ds24, ds25, ds26, ds27⟩ :=
    run_m_div hk hsb hperm hb st q14 i j m hi hj hml pq14 g19 g20 g21 g23 g24 g25 g26 g27 hq14_m hnum_eq hq14_keep hDs
  exact ⟨ds, ((GuardedRunsLe.of_exact h1).thenDo r_div).mono (by omega) (by omega),
    pds, mds, hds_u, ds19, ds20, ds21, ds23, ds24, ds25, ds26, ds27⟩

theorem run_bareiss_m {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hb : BareissBounds B) :
    let G := gramMat B
    ∀ (rem : Nat) (st : State) (i j m : Nat) (hi : i < k) (hj : j ≤ i),
    m + rem = j →
    st.pc = BitVec.ofNat 64 (4096 + 4 * 549) →
    st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
    st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
    st.getReg .x27 = BitVec.ofNat 64 sb →
    st.getReg .x19 = BitVec.ofNat 64 i → st.getReg .x20 = BitVec.ofNat 64 j →
    st.getReg .x21 = BitVec.ofNat 64 m →
    HasB st k B → HasG st sb k G → HasD st sb i G → HasLamBefore st sb i j G →
    readI256 st (t0Addr sb 0) = bminor G i j m →
    ∃ st', GuardedRunsLe regions image st st' (rem * 12250 + 1) (rem * 12300 + 1) ∧
      st'.pc = BitVec.ofNat 64 (4096 + 4 * 627) ∧
      HasB st' k B ∧ HasG st' sb k G ∧ HasD st' sb i G ∧ HasLamBefore st' sb i j G ∧
      readI256 st' (t0Addr sb 0) = bminor G i j j ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 608 ≤ a) → rdW st' a = rdW st a) ∧
      st'.getReg .x19 = BitVec.ofNat 64 i ∧ st'.getReg .x20 = BitVec.ofNat 64 j ∧
      st'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ st'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      st'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ st'.getReg .x26 = BitVec.ofNat 64 k ∧
      st'.getReg .x27 = BitVec.ofNat 64 sb := by
  intro G rem
  induction rem with
  | zero =>
    intro st i j m hi hj hmj hps g23 g24 g25 g26 g27 g19 g20 g21 hBs hGs hDs hLs ht0
    have hmj' : m = j := by omega
    let t1 := execInstrBr st (.BGE .x21 .x20 312)
    have r1 := b_pure (regions := regions) st 549 _ (by decide) hps dec_549
    have hge : ¬(st.getReg .x21).slt (st.getReg .x20) := by rw [g21, g20, hmj']; simp [BitVec.slt]
    have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 627) := by
      dsimp only [t1, execInstrBr]; rw [ite_eq_left hge]; simp only [MachineState.setPC, hps]; exact pc_bge_549_627
    have ht1_mem : t1.mem = st.mem := by dsimp only [t1, execInstrBr]; split_ifs <;> rfl
    exact ⟨t1, (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r1)).mono (by omega) (by omega),
      pt1,
      fun a b => by rw [show rdW t1 (bAddr k a.val b.val) = rdW st (bAddr k a.val b.val) by simp only [rdW, MachineState.getMem, ht1_mem]]; exact hBs a b,
      fun a b => by rw [show rdW t1 (gAddr sb a.val b.val) = rdW st (gAddr sb a.val b.val) by simp only [rdW, MachineState.getMem, ht1_mem]]; exact hGs a b,
      fun m' hm' => by rw [show readI256 t1 (dAddr sb m' 0) = readI256 st (dAddr sb m' 0) by simp only [readI256, rdW, MachineState.getMem, ht1_mem]]; exact hDs m' hm',
      fun i' j' hji' hi' hord => by rw [show readI256 t1 (lamAddr sb i' j' 0) = readI256 st (lamAddr sb i' j' 0) by simp only [readI256, rdW, MachineState.getMem, ht1_mem]]; exact hLs i' j' hji' hi' hord,
      by rw [show readI256 t1 (t0Addr sb 0) = readI256 st (t0Addr sb 0) by simp only [readI256, rdW, MachineState.getMem, ht1_mem]]; simpa [hmj'] using ht0,
      fun _ _ _ => by simp only [rdW, MachineState.getMem, ht1_mem],
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g19,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g20,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g23,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g24,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g25,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g26,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g27⟩
  | succ rem' ih =>
    intro st i j m hi hj hmj hps g23 g24 g25 g26 g27 g19 g20 g21 hBs hGs hDs hLs ht0
    have hml : m < j := by omega
    have hm2 : m ≤ 2 := by omega
    have hi4 : i < 4 := by omega
    have hj4 : j < 4 := by omega
    have hm4 : m < 4 := by omega
    have hlt : (st.getReg .x21).slt (st.getReg .x20) = true := by
      rw [g21, g20]; exact b_slt_of_nat_lt (by omega) (by omega) hml
    -- Branch not taken at 549, load `D[m+1]` into `a0..a3` and `T0` into `a4..a7`, call `mul256`, store `T1` (549..565).
    obtain ⟨t1s, v0, v1, v2, v3, r_t1, pt1s, ht1s_r, ht1s_mem, ht1_w, hm1_prod⟩ :=
      run_m_t1 hk hsb hperm hb st i j m hi hj hml hps g20 g21 g27 hDs ht0
    obtain ⟨m2s, r_t2, pm2', hm2_mem, hm2_27, hm2_prod, hm2_keep⟩ :=
      run_m_t2 hk hsb hperm hb st t1s i j m hi hj hml pt1s g19 g20 g21 g27 ht1s_r ht1s_mem hLs
    obtain ⟨ds, r_sd, pds, mds, hds_u, ds19, ds20, ds21, ds23, ds24, ds25, ds26, ds27⟩ :=
      run_m_sub_div hk hsb hperm hb st t1s m2s v0 v1 v2 v3 i j m hi hj hml pm2' hm2_mem hm2_27
        g19 g20 g21 g23 g24 g25 g26 g27 ht1s_mem ht1_w hm1_prod hm2_prod hm2_keep hDs
    obtain ⟨ms1, r_st0, pms1, grms1, mms1⟩ :=
      run_sd256 hsb hperm (idx := 621) (rs1 := .x27) (r0 := .x5) (r1 := .x6) (r2 := .x7) (r3 := .x28)
        (base := 544) (soff := 0) (by decide) pds (by simpa using ds27) rfl rfl rfl rfl
        (by unfold SCRATCH_BYTES; decide) (by decide) (by decide) (by decide) dec_621 dec_622 dec_623 dec_624
    let ms2 := execInstrBr ms1 (.ADDI .x21 .x21 1)
    let ms3 := execInstrBr ms2 (.JAL .x0 2096844)
    have pms2 := b_pc_adv ms1 625 pms1
    have pms3 : ms3.pc = BitVec.ofNat 64 (4096 + 4 * 549) := by
      have h1 : ms3.pc = ms2.pc + signExtend21 (2096844 : BitVec 21) := rfl
      have h2 : ms2.pc = BitVec.ofNat 64 (4096 + 4 * 626) := pms2
      rw [h1, h2]; exact pc_jal_626_549
    have r_tail := (b_pure (regions := regions) ms1 625 _ (by decide) pms1 dec_625).thenDo (b_pure (regions := regions) ms2 626 _ (by decide) pms2 dec_626)
    have hms3_m1 : ms3.mem = ms1.mem := (mem_exec_jal ms2 .x0 2096844).trans (mem_exec_addi ms1 .x21 .x21 1)
    have hms3_mem : ∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 608 ≤ a) → rdW ms3 a = rdW st a := fun a ha ho => by
      rw [show rdW ms3 a = rdW ms1 a by simp only [rdW, MachineState.getMem, hms3_m1], mms1 a ha]
      split_ifs <;> try omega
      exact mds a ha (by omega)
    have hms3_t0 : readI256 ms3 (t0Addr sb 0) = bminor G i j (m + 1) := by
      have hw : ∀ limb < 4, rdW ms3 (t0Addr sb limb) =
          if limb = 0 then ds.getReg .x5 else if limb = 1 then ds.getReg .x6
          else if limb = 2 then ds.getReg .x7 else ds.getReg .x28 := fun limb hl => by
        rw [show rdW ms3 (t0Addr sb limb) = rdW ms1 (t0Addr sb limb) by simp only [rdW, MachineState.getMem, hms3_m1],
            mms1 _ (by unfold t0Addr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega)]
        interval_cases limb <;> simp [t0Addr, grms1]
      simp only [readI256, show t0Addr sb 0 + 8 = t0Addr sb 1 by unfold t0Addr; ring,
        show t0Addr sb 0 + 16 = t0Addr sb 2 by unfold t0Addr; ring,
        show t0Addr sb 0 + 24 = t0Addr sb 3 by unfold t0Addr; ring,
        hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]
      exact hds_u
    have hms3_regs : ms3.getReg .x19 = BitVec.ofNat 64 i ∧ ms3.getReg .x20 = BitVec.ofNat 64 j ∧
        ms3.getReg .x21 = BitVec.ofNat 64 (m + 1) ∧ ms3.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
        ms3.getReg .x24 = BitVec.ofNat 64 BBase ∧ ms3.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
        ms3.getReg .x26 = BitVec.ofNat 64 k ∧ ms3.getReg .x27 = BitVec.ofNat 64 sb := by
      have hm_lt : m + 1 < 2 ^ 64 := by omega
      have hkeep : ∀ r : Reg, r ≠ .x21 → ms3.getReg r = ds.getReg r := fun r hr => by
        have hms3_r : ms3.getReg r = ms2.getReg r := getReg_exec_jal_x0 ms2 2096844 r
        rw [hms3_r]
        by_cases h0 : r = .x0
        · subst h0; simp [MachineState.getReg]
        · exact (gr_pc_ne hr.symm).trans (grms1 r)
      have h21 : ms3.getReg .x21 = BitVec.ofNat 64 (m + 1) := by
        have hms3_21 : ms3.getReg .x21 = ms2.getReg .x21 := getReg_exec_jal_x0 ms2 2096844 .x21
        have hms2_21 : ms2.getReg .x21 = ms1.getReg .x21 + signExtend12 1 := gr_pc_eq (by decide : Reg.x21 ≠ .x0)
        rw [hms3_21, hms2_21, grms1 .x21, ds21]
        exact bv64_add_off m 1 hm_lt (by decide)
      exact ⟨(hkeep .x19 (by decide)).trans ds19, (hkeep .x20 (by decide)).trans ds20, h21,
        (hkeep .x23 (by decide)).trans ds23, (hkeep .x24 (by decide)).trans ds24,
        (hkeep .x25 (by decide)).trans ds25, (hkeep .x26 (by decide)).trans ds26,
        (hkeep .x27 (by decide)).trans ds27⟩
    obtain ⟨st', r_rest, p_end, hB', hG', hD', hL', ht0', hm', s19', s20', s23', s24', s25', s26', s27'⟩ :=
      ih ms3 i j (m + 1) hi hj (by omega) pms3 hms3_regs.2.2.2.1 hms3_regs.2.2.2.2.1 hms3_regs.2.2.2.2.2.1
        hms3_regs.2.2.2.2.2.2.1 hms3_regs.2.2.2.2.2.2.2 hms3_regs.1 hms3_regs.2.1 hms3_regs.2.2.1
        (fun a b => by
          have hlt : bAddr k a.val b.val < sb + 544 := by
            have := hsb.lo; unfold outAddr outBase riscvDimensionOutputBase inputBytes at this
            have hkw : inputLimbs p = 1 := by interval_cases p <;> decide
            rw [hkw] at this
            have hk2 : k * a.val + b.val < k * k := by
              have := Nat.mul_le_mul_left k (show a.val + 1 ≤ k by omega); rw [Nat.mul_succ] at this; omega
            unfold bAddr BBase; omega
          rw [hms3_mem _ (by unfold bAddr BBase at *; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (Or.inl hlt)]; exact hBs a b)
        (fun a b => by
          rw [hms3_mem _ (by unfold gAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega)
            (Or.inl (by unfold gAddr; omega))]; exact hGs a b)
        (fun m' hm' => readI256_eq_of_words
          (hms3_mem _ (by unfold dAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (Or.inl (by unfold dAddr; omega)))
          (hms3_mem _ (by unfold dAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (Or.inl (by unfold dAddr; omega)))
          (hms3_mem _ (by unfold dAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (Or.inl (by unfold dAddr; omega)))
          (hms3_mem _ (by unfold dAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (Or.inl (by unfold dAddr; omega)))
          |>.trans (hDs m' hm'))
        (fun i' j' hji' hi' hord => by
          have hi4' : i' < 4 := by omega
          have hj4' : j' < 4 := by omega
          exact readI256_eq_of_words
            (hms3_mem _ (by unfold lamAddr lamIdx; have := hsb.hi; unfold SCRATCH_BYTES at this; interval_cases i' <;> interval_cases j' <;> omega)
              (Or.inl (by unfold lamAddr lamIdx; interval_cases i' <;> interval_cases j' <;> omega)))
            (hms3_mem _ (by unfold lamAddr lamIdx; have := hsb.hi; unfold SCRATCH_BYTES at this; interval_cases i' <;> interval_cases j' <;> omega)
              (Or.inl (by unfold lamAddr lamIdx; interval_cases i' <;> interval_cases j' <;> omega)))
            (hms3_mem _ (by unfold lamAddr lamIdx; have := hsb.hi; unfold SCRATCH_BYTES at this; interval_cases i' <;> interval_cases j' <;> omega)
              (Or.inl (by unfold lamAddr lamIdx; interval_cases i' <;> interval_cases j' <;> omega)))
            (hms3_mem _ (by unfold lamAddr lamIdx; have := hsb.hi; unfold SCRATCH_BYTES at this; interval_cases i' <;> interval_cases j' <;> omega)
              (Or.inl (by unfold lamAddr lamIdx; interval_cases i' <;> interval_cases j' <;> omega)))
            |>.trans (hLs i' j' hji' hi' hord))
        hms3_t0
    have htot := ((((GuardedRunsLe.of_exact r_t1).thenDo (GuardedRunsLe.of_exact r_t2)).thenDo r_sd).thenDo
      (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_st0.thenDo r_tail))).thenDo r_rest
    exact ⟨st', htot.mono (by omega) (by omega), p_end, hB', hG', hD', hL', ht0',
      fun a hlt ha => (hm' a hlt ha).trans (hms3_mem a hlt ha),
      s19', s20', s23', s24', s25', s26', s27'⟩

end HermiteSVP.Dim4
