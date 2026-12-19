import Submission.Dim4LLLHelpers

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem gr_addi_eq {s : State} {rd rs : Reg} {imm : BitVec 12} (h : rd ≠ .x0) :
    (execInstrBr s (.ADDI rd rs imm)).getReg rd = s.getReg rs + signExtend12 imm := gr_pc_eq h
private theorem gr_addi_ne {s : State} {rd rs r : Reg} {imm : BitVec 12} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_slli_eq {s : State} {rd rs : Reg} {sh : BitVec 6} (h : rd ≠ .x0) :
    (execInstrBr s (.SLLI rd rs sh)).getReg rd = s.getReg rs <<< sh.toNat := gr_pc_eq h
private theorem gr_slli_ne {s : State} {rd rs r : Reg} {sh : BitVec 6} (h : rd ≠ r) :
    (execInstrBr s (.SLLI rd rs sh)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_srli_eq {s : State} {rd rs : Reg} {sh : BitVec 6} (h : rd ≠ .x0) :
    (execInstrBr s (.SRLI rd rs sh)).getReg rd = s.getReg rs >>> sh.toNat := gr_pc_eq h
private theorem gr_srli_ne {s : State} {rd rs r : Reg} {sh : BitVec 6} (h : rd ≠ r) :
    (execInstrBr s (.SRLI rd rs sh)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_add_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg rd = s.getReg rs1 + s.getReg rs2 := gr_pc_eq h
private theorem gr_add_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_sub_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.SUB rd rs1 rs2)).getReg rd = s.getReg rs1 - s.getReg rs2 := gr_pc_eq h
private theorem gr_sub_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.SUB rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_mul_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg rd = s.getReg rs1 * s.getReg rs2 := gr_pc_eq h
private theorem gr_mul_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_ld_ne {s : State} {rd rs1 r : Reg} {off : BitVec 12} (h : rd ≠ r) :
    (execInstrBr s (.LD rd rs1 off)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_sd {s : State} {rs1 rs2 r : Reg} {off : BitVec 12} :
    (execInstrBr s (.SD rs1 rs2 off)).getReg r = s.getReg r := rfl
private theorem gr_jal_eq {s : State} {rd : Reg} {imm : BitVec 21} (h : rd ≠ .x0) :
    (execInstrBr s (.JAL rd imm)).getReg rd = s.pc + 4 := gr_pc_eq h
private theorem gr_jal_ne {s : State} {rd r : Reg} {imm : BitVec 21} (h : rd ≠ r) :
    (execInstrBr s (.JAL rd imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_jal_x0 {s : State} {imm : BitVec 21} {r : Reg} :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; rw [MachineState.getReg_setPC]
  by_cases h : r = .x0
  · subst h; simp [MachineState.getReg]
  · exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
private theorem gr_bge {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BGE rs1 rs2 imm)).getReg r = s.getReg r := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem gr_blt {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BLT rs1 rs2 imm)).getReg r = s.getReg r := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem gr_bltu {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BLTU rs1 rs2 imm)).getReg r = s.getReg r := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem gr_bne {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BNE rs1 rs2 imm)).getReg r = s.getReg r := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem mem_addi {s : State} {rd rs : Reg} {imm : BitVec 12} : (execInstrBr s (.ADDI rd rs imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_slli {s : State} {rd rs : Reg} {sh : BitVec 6} : (execInstrBr s (.SLLI rd rs sh)).mem = s.mem := by cases rd <;> rfl
private theorem mem_srli {s : State} {rd rs : Reg} {sh : BitVec 6} : (execInstrBr s (.SRLI rd rs sh)).mem = s.mem := by cases rd <;> rfl
private theorem mem_add {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_sub {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.SUB rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_mul {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.MUL rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_ld {s : State} {rd rs1 : Reg} {off : BitVec 12} : (execInstrBr s (.LD rd rs1 off)).mem = s.mem := by cases rd <;> rfl
private theorem mem_jal {s : State} {rd : Reg} {imm : BitVec 21} : (execInstrBr s (.JAL rd imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_bge {s : State} {rs1 rs2 : Reg} {imm : BitVec 13} : (execInstrBr s (.BGE rs1 rs2 imm)).mem = s.mem := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem mem_blt {s : State} {rs1 rs2 : Reg} {imm : BitVec 13} : (execInstrBr s (.BLT rs1 rs2 imm)).mem = s.mem := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem mem_bltu {s : State} {rs1 rs2 : Reg} {imm : BitVec 13} : (execInstrBr s (.BLTU rs1 rs2 imm)).mem = s.mem := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem mem_bne {s : State} {rs1 rs2 : Reg} {imm : BitVec 13} : (execInstrBr s (.BNE rs1 rs2 imm)).mem = s.mem := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem pc_jal {s : State} {rd : Reg} {imm : BitVec 21} :
    (execInstrBr s (.JAL rd imm)).pc = s.pc + signExtend21 imm := by dsimp only [execInstrBr]; cases rd <;> rfl
private theorem pc_addi {s : State} {rd rs : Reg} {imm : BitVec 12} : (execInstrBr s (.ADDI rd rs imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_slli {s : State} {rd rs : Reg} {sh : BitVec 6} : (execInstrBr s (.SLLI rd rs sh)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_srli {s : State} {rd rs : Reg} {sh : BitVec 6} : (execInstrBr s (.SRLI rd rs sh)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_add {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.ADD rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_sub {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.SUB rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_mul {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.MUL rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_ld {s : State} {rd rs1 : Reg} {off : BitVec 12} : (execInstrBr s (.LD rd rs1 off)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_sd {s : State} {rs1 rs2 : Reg} {off : BitVec 12} : (execInstrBr s (.SD rs1 rs2 off)).pc = s.pc + 4 := rfl
private theorem rdW_mem_eq {s s' : State} (h : s'.mem = s.mem) (a : Nat) : rdW s' a = rdW s a := by
  simp [rdW, MachineState.getMem, h]

private theorem sr_done_pc_off (i off dst : Nat) (ho : off < 256) (heq : 4 * i + off = 4 * dst) :
    BitVec.ofNat 64 (4096 + 4 * i) + signExtend13 (BitVec.ofNat 13 off) = BitVec.ofNat 64 (4096 + 4 * dst) := by
  have hse : signExtend13 (BitVec.ofNat 13 off) = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    have hmsb : (BitVec.ofNat 13 off).msb = false := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hse, ← BitVec.ofNat_add]; congr 1; omega

private theorem run_ld256_b {regions : MemoryRegions} {p k sb : Nat} {s : State}
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    {idx : Nat} {rs1 : Reg} {off0 off1 off2 off3 : BitVec 12} {base soff : Nat}
    (hidx : idx + 4 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hbase : s.getReg rs1 = BitVec.ofNat 64 (sb + soff))
    (hsoff : soff + 32 ≤ SCRATCH_BYTES) (hal : soff % 8 = 0)
    (hrs1 : rs1 ≠ .x14 ∧ rs1 ≠ .x15 ∧ rs1 ≠ .x16 ∧ rs1 ≠ .x17)
    (ho0 : off0 = BitVec.ofNat 12 base) (ho1 : off1 = BitVec.ofNat 12 (base + 8))
    (ho2 : off2 = BitVec.ofNat 12 (base + 16)) (ho3 : off3 = BitVec.ofNat 12 (base + 24))
    (hbo : base + soff + 32 ≤ SCRATCH_BYTES) (hba : base % 8 = 0) (hbhi : base + 24 < 2048)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x14 rs1 off0)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.LD .x15 rs1 off1)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.LD .x16 rs1 off2)))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.LD .x17 rs1 off3))) :
    ∃ s', GuardedRuns regions image s s' 4 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x14 = rdW s (sb + soff + base) ∧
      s'.getReg .x15 = rdW s (sb + soff + base + 8) ∧
      s'.getReg .x16 = rdW s (sb + soff + base + 16) ∧
      s'.getReg .x17 = rdW s (sb + soff + base + 24) ∧
      (∀ r : Reg, r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → s'.getReg r = s.getReg r) := by
  let _ := hsoff
  let s1 := execInstrBr s (.LD .x14 rs1 off0)
  let s2 := execInstrBr s1 (.LD .x15 rs1 off1)
  let s3 := execInstrBr s2 (.LD .x16 rs1 off2)
  let s4 := execInstrBr s3 (.LD .x17 rs1 off3)
  have p1 := b_pc_adv s idx hpc; have p2 := b_pc_adv s1 (idx+1) p1
  have p3 := b_pc_adv s2 (idx+2) p2; have p4 := b_pc_adv s3 (idx+3) p3
  have ha0 : s.getReg rs1 + signExtend12 off0 = BitVec.ofNat 64 (sb + soff + base) := by
    rw [hbase, ho0, bv64_add_off _ _ (by have := hsb.hi; omega) (by omega)]
  have ha1 : s1.getReg rs1 + signExtend12 off1 = BitVec.ofNat 64 (sb + soff + base + 8) := by
    have : s1.getReg rs1 = s.getReg rs1 := (gr_ld_ne hrs1.1.symm)
    rw [this, hbase, ho1]
    exact (bv64_add_off (sb + soff) (base + 8) (by have := hsb.hi; omega) (by omega)).trans (by congr 1)
  have ha2 : s2.getReg rs1 + signExtend12 off2 = BitVec.ofNat 64 (sb + soff + base + 16) := by
    have : s2.getReg rs1 = s.getReg rs1 := (gr_ld_ne hrs1.2.1.symm).trans (gr_ld_ne hrs1.1.symm)
    rw [this, hbase, ho2]
    exact (bv64_add_off (sb + soff) (base + 16) (by have := hsb.hi; omega) (by omega)).trans (by congr 1)
  have ha3 : s3.getReg rs1 + signExtend12 off3 = BitVec.ofNat 64 (sb + soff + base + 24) := by
    have : s3.getReg rs1 = s.getReg rs1 := (gr_ld_ne hrs1.2.2.1.symm).trans ((gr_ld_ne hrs1.2.1.symm).trans (gr_ld_ne hrs1.1.symm))
    rw [this, hbase, ho3]
    exact (bv64_add_off (sb + soff) (base + 24) (by have := hsb.hi; omega) (by omega)).trans (by congr 1)
  have r0 := GuardedRuns.step_ld (regions := regions) (by omega) hpc d0 ha0
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base = sb + (soff + base) by omega, hsb.sb_eq]; exact hperm.scr_r _ (by omega) (by omega))
  have r1 := GuardedRuns.step_ld (regions := regions) (by omega) p1 d1 ha1
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base + 8 = sb + (soff + base + 8) by omega, hsb.sb_eq]; exact hperm.scr_r _ (by omega) (by omega))
  have r2 := GuardedRuns.step_ld (regions := regions) (by omega) p2 d2 ha2
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base + 16 = sb + (soff + base + 16) by omega, hsb.sb_eq]; exact hperm.scr_r _ (by omega) (by omega))
  have r3 := GuardedRuns.step_ld (regions := regions) (by omega) p3 d3 ha3
    (by unfold MEMORY_BYTES; have := hsb.hi; omega) (by have := hsb.align; omega)
    (by rw [show sb + soff + base + 24 = sb + (soff + base + 24) by omega, hsb.sb_eq]; exact hperm.scr_r _ (by omega) (by omega))
  have hm : s4.mem = s.mem := mem_ld.trans (mem_ld.trans (mem_ld.trans mem_ld))
  have hg0 : s1.getReg .x14 = rdW s (sb + soff + base) := b_ld_val s .x14 rs1 off0 _ ha0 (by decide)
  have hg1 : s2.getReg .x15 = rdW s (sb + soff + base + 8) :=
    (b_ld_val s1 .x15 rs1 off1 _ ha1 (by decide)).trans (rdW_mem_eq mem_ld _)
  have hg2 : s3.getReg .x16 = rdW s (sb + soff + base + 16) :=
    (b_ld_val s2 .x16 rs1 off2 _ ha2 (by decide)).trans (rdW_mem_eq (mem_ld.trans mem_ld) _)
  have hg3 : s4.getReg .x17 = rdW s (sb + soff + base + 24) :=
    (b_ld_val s3 .x17 rs1 off3 _ ha3 (by decide)).trans (rdW_mem_eq (mem_ld.trans (mem_ld.trans mem_ld)) _)
  refine ⟨s4, by simpa only [Nat.reduceAdd] using ((r0.thenDo r1).thenDo r2).thenDo r3, p4, hm, ?_, ?_, ?_, hg3, ?_⟩
  · exact (gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hg0))
  · exact (gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hg1)
  · exact (gr_ld_ne (by decide)).trans hg2
  · intro r h14 h15 h16 h17
    exact (gr_ld_ne h17.symm).trans ((gr_ld_ne h16.symm).trans ((gr_ld_ne h15.symm).trans (gr_ld_ne h14.symm)))

private theorem sr_done_load_d {regions : MemoryRegions} {p k sb s_idx : Nat} {B : Fin k → Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hs1 : 1 ≤ s_idx) (hsk : s_idx < k)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 165))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 s_idx)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hD : HasD s sb k (gramMat B)) :
    let G := gramMat B
    ∃ b8 : State,
      GuardedRunsLe regions image s b8 15 15 ∧
      b8.pc = BitVec.ofNat 64 (4096 + 4 * 656) ∧
      b8.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 180) ∧
      b8.mem = s.mem ∧
      toI256 (b8.getReg .x10) (b8.getReg .x11) (b8.getReg .x12) (b8.getReg .x13) = bD G (s_idx + 1) ∧
      toI256 (b8.getReg .x14) (b8.getReg .x15) (b8.getReg .x16) (b8.getReg .x17) = bD G (s_idx - 1) ∧
      (∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → b8.getReg r = s.getReg r) := by
  intro G
  have hsbl := hsb.hi; have hsba := hsb.align; have hsbb := hsb.sb_eq
  have hsbl' : sb + 640 < 2 ^ 64 := by unfold SCRATCH_BYTES at hsbl; omega
  -- 165..171: load D[s+1] into a0..a3
  let a1 := execInstrBr s (.ADDI .x5 .x19 1)
  let a2 := execInstrBr a1 (.SLLI .x5 .x5 5)
  let a3 := execInstrBr a2 (.ADD .x5 .x27 .x5)
  have pa1 : a1.pc = _ := pc_addi.trans (b_pc_adv s 165 hpc); have pa2 : a2.pc = _ := pc_slli.trans (b_pc_adv a1 166 pa1); have pa3 : a3.pc = _ := pc_add.trans (b_pc_adv a2 167 pa2)
  have ha3_5 : a3.getReg .x5 = BitVec.ofNat 64 (sb + 32 * (s_idx + 1)) := by
    have ha1_5 : a1.getReg .x5 = BitVec.ofNat 64 (s_idx + 1) := by
      rw [gr_addi_eq (by decide), hs3, bv64_sext_1_l]; exact (BitVec.ofNat_add s_idx 1).symm
    have ha2_5 : a2.getReg .x5 = BitVec.ofNat 64 ((s_idx + 1) * 32) := by
      rw [gr_slli_eq (by decide), ha1_5]; change BitVec.ofNat 64 (s_idx + 1) <<< 5 = _
      rw [bv64_slli (s_idx + 1) 5 (by decide)]; rfl
    rw [gr_add_eq (by decide), (gr_slli_ne (by decide)).trans ((gr_addi_ne (by decide)).trans hs11), ha2_5, bv64_add_nat]
    congr 1; omega
  obtain ⟨a4, r_ld1, pa4, hma4, ha4_10, ha4_11, ha4_12, ha4_13, hra4⟩ :=
    run_ld256_a hsb hperm (idx := 168) (rs1 := .x5) (base := 128) (soff := 32 * (s_idx + 1))
      (by decide) pa3 ha3_5 (by unfold SCRATCH_BYTES; omega) (by omega) (by decide)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) dec_168 dec_169 dec_170 dec_171
  -- 172..178: load D[s-1] into a4..a7
  let b1 := execInstrBr a4 (.ADDI .x5 .x19 4095)
  let b2 := execInstrBr b1 (.SLLI .x5 .x5 5)
  let b3 := execInstrBr b2 (.ADD .x5 .x27 .x5)
  have pb1 : b1.pc = _ := pc_addi.trans (b_pc_adv a4 172 pa4); have pb2 : b2.pc = _ := pc_slli.trans (b_pc_adv b1 173 pb1); have pb3 : b3.pc = _ := pc_add.trans (b_pc_adv b2 174 pb2)
  have hb3_5 : b3.getReg .x5 = BitVec.ofNat 64 (sb + 32 * (s_idx - 1)) := by
    have h19a : a4.getReg .x19 = BitVec.ofNat 64 s_idx := (hra4 .x19 (by decide) (by decide) (by decide) (by decide)).trans hs3
    have h27a : a4.getReg .x27 = BitVec.ofNat 64 sb := (hra4 .x27 (by decide) (by decide) (by decide) (by decide)).trans hs11
    have hsm : BitVec.ofNat 64 s_idx + signExtend12 (4095 : BitVec 12) = BitVec.ofNat 64 (s_idx - 1) := by
      rw [bv64_sext_4095_l]
      exact (show ∀ x : Nat, 1 ≤ x → x < 4 → BitVec.ofNat 64 x + BitVec.ofInt 64 (-1) = BitVec.ofNat 64 (x - 1) from
        fun x h1 h4 => by interval_cases x <;> decide) s_idx hs1 (by omega)
    have hb1_5 : b1.getReg .x5 = BitVec.ofNat 64 (s_idx - 1) := by rw [gr_addi_eq (by decide), h19a, hsm]
    have hb2_5 : b2.getReg .x5 = BitVec.ofNat 64 ((s_idx - 1) * 32) := by
      rw [gr_slli_eq (by decide), hb1_5]; change BitVec.ofNat 64 (s_idx - 1) <<< 5 = _
      rw [bv64_slli (s_idx - 1) 5 (by decide)]; rfl
    rw [gr_add_eq (by decide), (gr_slli_ne (by decide)).trans ((gr_addi_ne (by decide)).trans h27a), hb2_5, bv64_add_nat]
    congr 1; omega
  obtain ⟨b7, r_ld2, pb7, hmb7, hb7_14, hb7_15, hb7_16, hb7_17, hrb7⟩ :=
    run_ld256_b hsb hperm (idx := 175) (rs1 := .x5) (base := 128) (soff := 32 * (s_idx - 1))
      (by decide) pb3 hb3_5 (by unfold SCRATCH_BYTES; omega) (by omega) (by decide)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) dec_175 dec_176 dec_177 dec_178
  have hmem_a3 : a3.mem = s.mem := mem_add.trans (mem_slli.trans mem_addi)
  have hmem_b3 : b3.mem = s.mem := mem_add.trans (mem_slli.trans (mem_addi.trans (hma4.trans hmem_a3)))
  have hmem_b7 : b7.mem = s.mem := hmb7.trans hmem_b3
  -- 179: jal mul256 -> D[s+1]*D[s-1]
  let b8 := execInstrBr b7 (.JAL .x1 1908)
  have pb8 : b8.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
    have hb7pc : b7.pc = BitVec.ofNat 64 (4096 + 4 * 179) := pb7
    rw [pc_jal, hb7pc, show signExtend21 (1908 : BitVec 21) = BitVec.ofNat 64 1908 by decide, ← BitVec.ofNat_add]
  have hrb8 : b8.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 180) := by
    rw [gr_jal_eq (by decide)]; exact b_pc_adv b7 179 pb7
  have hmem_b8 : b8.mem = s.mem := mem_jal.trans hmem_b7
  have hb8_a : toI256 (b8.getReg .x10) (b8.getReg .x11) (b8.getReg .x12) (b8.getReg .x13) = bD G (s_idx + 1) := by
    have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → b8.getReg r = a4.getReg r := fun r hr => by
      have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (gr_jal_ne h1).trans ((hrb7 r (by rcases hr with rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl <;> decide)).trans
        ((gr_add_ne h5).trans ((gr_slli_ne h5).trans (gr_addi_ne h5))))
    rw [hkeep .x10 (by simp), hkeep .x11 (by simp), hkeep .x12 (by simp), hkeep .x13 (by simp), ha4_10, ha4_11, ha4_12, ha4_13]
    have hread := readI256_eq_of_words
      (rdW_mem_eq hmem_a3 (dAddr sb (s_idx + 1) 0))
      (rdW_mem_eq hmem_a3 (dAddr sb (s_idx + 1) 0 + 8))
      (rdW_mem_eq hmem_a3 (dAddr sb (s_idx + 1) 0 + 16))
      (rdW_mem_eq hmem_a3 (dAddr sb (s_idx + 1) 0 + 24))
    have haddr : sb + 32 * (s_idx + 1) + 128 = dAddr sb (s_idx + 1) 0 := by unfold dAddr; omega
    rw [haddr]
    exact hread.trans (hD (s_idx + 1) (by omega))
  have hb8_b : toI256 (b8.getReg .x14) (b8.getReg .x15) (b8.getReg .x16) (b8.getReg .x17) = bD G (s_idx - 1) := by
    rw [gr_jal_ne (by decide), gr_jal_ne (by decide), gr_jal_ne (by decide), gr_jal_ne (by decide),
      hb7_14, hb7_15, hb7_16, hb7_17]
    have hread := readI256_eq_of_words
      (rdW_mem_eq hmem_b3 (dAddr sb (s_idx - 1) 0))
      (rdW_mem_eq hmem_b3 (dAddr sb (s_idx - 1) 0 + 8))
      (rdW_mem_eq hmem_b3 (dAddr sb (s_idx - 1) 0 + 16))
      (rdW_mem_eq hmem_b3 (dAddr sb (s_idx - 1) 0 + 24))
    have haddr : sb + 32 * (s_idx - 1) + 128 = dAddr sb (s_idx - 1) 0 := by unfold dAddr; omega
    rw [haddr]
    exact hread.trans (hD (s_idx - 1) (by omega))
  have hb8_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → b8.getReg r = s.getReg r := fun r hr => by
    have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (gr_jal_ne h1).trans ((hrb7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((gr_add_ne h5).trans ((gr_slli_ne h5).trans ((gr_addi_ne h5).trans
      ((hra4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
               (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((gr_add_ne h5).trans ((gr_slli_ne h5).trans (gr_addi_ne h5))))))))
  have r_a := GuardedRunsLe.of_exact ((((b_pure (regions := regions) s 165 _ (by decide) hpc dec_165).thenDo
    (b_pure (regions := regions) a1 166 _ (by decide) pa1 dec_166)).thenDo
    (b_pure (regions := regions) a2 167 _ (by decide) pa2 dec_167)).thenDo r_ld1)
  have r_b := GuardedRunsLe.of_exact ((((b_pure (regions := regions) a4 172 _ (by decide) pa4 dec_172).thenDo
    (b_pure (regions := regions) b1 173 _ (by decide) pb1 dec_173)).thenDo
    (b_pure (regions := regions) b2 174 _ (by decide) pb2 dec_174)).thenDo r_ld2)
  have r_all := (r_a.thenDo r_b).thenDo (GuardedRunsLe.of_exact (b_pure (regions := regions) b7 179 _ (by decide) pb7 dec_179))
  exact ⟨b8, r_all.mono (by omega) (by simp only [instructionCycles]; omega), pb8, hrb8, hmem_b8, hb8_a, hb8_b, hb8_keep⟩

private theorem sr_done_prod {regions : MemoryRegions} {p k sb s_idx : Nat} {B : Fin k → Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hs1 : 1 ≤ s_idx) (hsk : s_idx < k)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 165))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 s_idx)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hD : HasD s sb k (gramMat B))
    (hDp1 : 0 < bD (gramMat B) (s_idx + 1) ∧ bD (gramMat B) (s_idx + 1) ≤ 2 ^ 144)
    (hDm1 : 0 < bD (gramMat B) (s_idx - 1) ∧ bD (gramMat B) (s_idx - 1) ≤ 2 ^ 72)
    (hprod_d : 0 ≤ bD (gramMat B) (s_idx + 1) * bD (gramMat B) (s_idx - 1) ∧ bD (gramMat B) (s_idx + 1) * bD (gramMat B) (s_idx - 1) ≤ 2 ^ 216) :
    let G := gramMat B
    ∃ c1 : State,
      GuardedRunsLe regions image s c1 70 86 ∧
      c1.pc = BitVec.ofNat 64 (4096 + 4 * 184) ∧
      readI256 c1 (sb + 544) = bD G (s_idx + 1) * bD G (s_idx - 1) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW c1 a = rdW s a) ∧
      (∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → c1.getReg r = s.getReg r) := by
  intro G
  have hsbl := hsb.hi; have hsba := hsb.align; have hsbb := hsb.sb_eq
  have hsbl' : sb + 640 < 2 ^ 64 := by unfold SCRATCH_BYTES at hsbl; omega
  obtain ⟨b8, r_pre, pb8, hrb8, hmem_b8, hb8_a, hb8_b, hb8_keep⟩ :=
    sr_done_load_d s hk hs1 hsk hsb hperm hpc hs3 hs11 hD
  obtain ⟨c0, r_m1, pc0, hmc0, hc0_u, hrc0⟩ := run_mul256 (regions := regions) b8 pb8
  have pc0' : c0.pc = BitVec.ofNat 64 (4096 + 4 * 180) := by rw [pc0, hrb8]; exact even_pc_mask (by omega) (by omega)
  have hmem_c0 : c0.mem = s.mem := hmc0.trans hmem_b8
  have hc0_p : toI256 (c0.getReg .x10) (c0.getReg .x11) (c0.getReg .x12) (c0.getReg .x13) = bD G (s_idx + 1) * bD G (s_idx - 1) :=
    (toI256_mul_of_bounds hc0_u (by rw [hb8_a, hb8_b, abs_of_nonneg hprod_d.1]; unfold HALF256; omega)).trans (by rw [hb8_a, hb8_b])
  have hc0_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → c0.getReg r = s.getReg r := fun r hr => by
    rw [hrc0 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    exact hb8_keep r hr
  -- 180..183: store D[s+1]*D[s-1] at sb+544
  obtain ⟨c1, r_sd1, pc1, hrc1, hmc1⟩ :=
    run_sd256 hsb hperm (idx := 180) (rs1 := .x27) (r0 := .x10) (r1 := .x11) (r2 := .x12) (r3 := .x13)
      (base := 544) (soff := 0) (by decide) pc0' (by rw [Nat.add_zero]; exact (hc0_keep .x27 (by simp)).trans hs11)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) (by decide) dec_180 dec_181 dec_182 dec_183
  have hc1_tmp : readI256 c1 (sb + 544) = bD G (s_idx + 1) * bD G (s_idx - 1) := by
    have w0 : rdW c1 (sb + 544) = c0.getReg .x10 := by
      have h := hmc1 (sb + 544) (by omega); rw [Nat.add_zero, if_pos rfl] at h; exact h
    have w1 : rdW c1 (sb + 544 + 8) = c0.getReg .x11 := by
      have h := hmc1 (sb + 544 + 8) (by omega); rw [Nat.add_zero, if_neg (by omega), if_pos rfl] at h; exact h
    have w2 : rdW c1 (sb + 544 + 16) = c0.getReg .x12 := by
      have h := hmc1 (sb + 544 + 16) (by omega); rw [Nat.add_zero, if_neg (by omega), if_neg (by omega), if_pos rfl] at h; exact h
    have w3 : rdW c1 (sb + 544 + 24) = c0.getReg .x13 := by
      have h := hmc1 (sb + 544 + 24) (by omega); rw [Nat.add_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at h; exact h
    rw [readI256, w0, w1, w2, w3]; exact hc0_p
  have hc1_mem_out : ∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW c1 a = rdW s a := fun a ha ho => by
    have h := hmc1 a ha; simp only [Nat.add_zero, show a ≠ sb + 544 by omega, show a ≠ sb + 552 by omega,
      show a ≠ sb + 560 by omega, show a ≠ sb + 568 by omega, ite_false] at h
    exact h.trans (rdW_mem_eq hmem_c0 a)
  have r2 := (r_pre.thenDo (GuardedRunsLe.of_exact r_m1)).thenDo (GuardedRunsLe.of_exact r_sd1)
  exact ⟨c1, r2.mono (by omega) (by omega), pc1, hc1_tmp, hc1_mem_out,
    fun r hr => (hrc1 r).trans (hc0_keep r hr)⟩

private theorem sr_done_lhs {regions : MemoryRegions} {p k sb s_idx : Nat} {B : Fin k → Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hs1 : 1 ≤ s_idx) (hsk : s_idx < k)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 165))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 s_idx)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hD : HasD s sb k (gramMat B)) (hL : HasLamUpTo s sb s_idx (gramMat B))
    (hdetB : (Matrix.of B).det ≠ 0)
    (hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ))
    (hred : ∀ i m : Nat, m < i → i ≤ s_idx → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1)) :
    let G := gramMat B
    let lhsVal : Int := 4 * (bD G (s_idx + 1) * bD G (s_idx - 1) + bLam G s_idx (s_idx - 1) ^ 2)
    ∃ f11 : State,
      GuardedRunsLe regions image s f11 221 271 ∧
      f11.pc = BitVec.ofNat 64 (4096 + 4 * 233) ∧
      readI256 f11 (sb + 544) = lhsVal ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW f11 a = rdW s a) ∧
      (∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → f11.getReg r = s.getReg r) := by
  intro G lhsVal
  have hsbl := hsb.hi; have hsba := hsb.align; have hsbb := hsb.sb_eq
  have hsbl' : sb + 640 < 2 ^ 64 := by unfold SCRATCH_BYTES at hsbl; omega
  have hpos : ∀ m ≤ k, 0 < bD G m := fun m hm => bD_pos B hdetB ⟨by omega, hk.2⟩ hm
  have hDbd : ∀ m ≤ k, bD G m ≤ 2 ^ (36 * m) := fun m hm => bD_le_pow G hpos hgs hm
  have hDp1 : 0 < bD G (s_idx + 1) ∧ bD G (s_idx + 1) ≤ 2 ^ 144 := ⟨hpos (s_idx + 1) (by omega), (hDbd (s_idx + 1) (by omega)).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩
  have hDm1 : 0 < bD G (s_idx - 1) ∧ bD G (s_idx - 1) ≤ 2 ^ 72 := ⟨hpos (s_idx - 1) (by omega), (hDbd (s_idx - 1) (by omega)).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩
  have hDs : 0 < bD G s_idx ∧ bD G s_idx ≤ 2 ^ 108 := ⟨hpos s_idx (by omega), (hDbd s_idx (by omega)).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩
  have hprod_d : 0 ≤ bD G (s_idx + 1) * bD G (s_idx - 1) ∧ bD G (s_idx + 1) * bD G (s_idx - 1) ≤ 2 ^ 216 := by
    refine ⟨mul_nonneg hDp1.1.le hDm1.1.le, ?_⟩
    have h1 := hDbd (s_idx + 1) (by omega)
    have h2 := hDbd (s_idx - 1) (by omega)
    calc bD G (s_idx + 1) * bD G (s_idx - 1) ≤ 2 ^ (36 * (s_idx + 1)) * 2 ^ (36 * (s_idx - 1)) :=
          mul_le_mul h1 h2 hDm1.1.le (by positivity)
      _ = 2 ^ (72 * s_idx) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ 216 := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hlam_bd : |bLam G s_idx (s_idx - 1)| ≤ 2 ^ 107 := by
    have hr := hred s_idx (s_idx - 1) (by omega) le_rfl
    rw [show s_idx - 1 + 1 = s_idx by omega] at hr
    change |2 * bLam G s_idx (s_idx - 1)| ≤ bD G s_idx at hr
    have := abs_le.mp hr; rw [abs_le]; omega
  have hlam_sq : 0 ≤ bLam G s_idx (s_idx - 1) ^ 2 ∧ bLam G s_idx (s_idx - 1) ^ 2 ≤ 2 ^ 214 := by
    refine ⟨sq_nonneg _, ?_⟩; have := abs_le.mp hlam_bd; nlinarith
  have hsum_bd : 0 ≤ bD G (s_idx + 1) * bD G (s_idx - 1) + bLam G s_idx (s_idx - 1) ^ 2 ∧
      bD G (s_idx + 1) * bD G (s_idx - 1) + bLam G s_idx (s_idx - 1) ^ 2 ≤ 2 ^ 217 := by omega
  have hlhs_bd : 0 ≤ lhsVal ∧ lhsVal < 2 ^ 219 := by change 0 ≤ 4 * _ ∧ 4 * _ < _; omega
  obtain ⟨c1, r2, pc1, hc1_tmp, hc1_mem_out, hc1_keep⟩ :=
    sr_done_prod s hk hs1 hsk hsb hperm hpc hs3 hs7 hs8 hs9 hs10 hs11 hD hDp1 hDm1 hprod_d
  have hrc1 : ∀ r : Reg, c1.getReg r = c1.getReg r := fun _ => rfl
  have hc0_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → c1.getReg r = s.getReg r := hc1_keep
  -- 184..190: t0 := sb + 32 * lamIdx s_idx (s_idx - 1)
  let d1 := execInstrBr c1 (.ADDI .x5 .x19 4095)
  let d2 := execInstrBr d1 (.MUL .x5 .x19 .x5)
  let d3 := execInstrBr d2 (.SRLI .x5 .x5 1)
  let d4 := execInstrBr d3 (.ADD .x5 .x5 .x19)
  let d5 := execInstrBr d4 (.ADDI .x5 .x5 4095)
  let d6 := execInstrBr d5 (.SLLI .x5 .x5 5)
  let d7 := execInstrBr d6 (.ADD .x5 .x27 .x5)
  have pd1 : d1.pc = _ := pc_addi.trans (b_pc_adv c1 184 pc1); have pd2 : d2.pc = _ := pc_mul.trans (b_pc_adv d1 185 pd1); have pd3 : d3.pc = _ := pc_srli.trans (b_pc_adv d2 186 pd2)
  have pd4 : d4.pc = _ := pc_add.trans (b_pc_adv d3 187 pd3); have pd5 : d5.pc = _ := pc_addi.trans (b_pc_adv d4 188 pd4); have pd6 : d6.pc = _ := pc_slli.trans (b_pc_adv d5 189 pd5); have pd7 : d7.pc = _ := pc_add.trans (b_pc_adv d6 190 pd6)
  have hd7_5 : d7.getReg .x5 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx (s_idx - 1)) := by
    have h19c : c1.getReg .x19 = BitVec.ofNat 64 s_idx := (hrc1 .x19).trans ((hc0_keep .x19 (by simp)).trans hs3)
    have h27c : c1.getReg .x27 = BitVec.ofNat 64 sb := (hrc1 .x27).trans ((hc0_keep .x27 (by simp)).trans hs11)
    have hd1_5 : d1.getReg .x5 = c1.getReg .x19 + signExtend12 4095 := gr_addi_eq (by decide)
    have hd1_19 : d1.getReg .x19 = c1.getReg .x19 := gr_addi_ne (by decide)
    have hd2_5 : d2.getReg .x5 = c1.getReg .x19 * (c1.getReg .x19 + signExtend12 4095) := by
      rw [gr_mul_eq (by decide), hd1_19, hd1_5]
    have hd3_5 : d3.getReg .x5 = (c1.getReg .x19 * (c1.getReg .x19 + signExtend12 4095)) >>> 1 := by
      rw [gr_srli_eq (by decide), hd2_5]; rfl
    have hd3_19 : d3.getReg .x19 = c1.getReg .x19 := (gr_srli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans hd1_19)
    have hd4_5 : d4.getReg .x5 = (c1.getReg .x19 * (c1.getReg .x19 + signExtend12 4095)) >>> 1 + c1.getReg .x19 := by
      rw [gr_add_eq (by decide), hd3_5, hd3_19]
    have hd5_5 : d5.getReg .x5 = ((c1.getReg .x19 * (c1.getReg .x19 + signExtend12 4095)) >>> 1 + c1.getReg .x19) + signExtend12 4095 := by
      rw [gr_addi_eq (by decide), hd4_5]
    have hd6_5 : d6.getReg .x5 = (((c1.getReg .x19 * (c1.getReg .x19 + signExtend12 4095)) >>> 1 + c1.getReg .x19) + signExtend12 4095) <<< 5 := by
      rw [gr_slli_eq (by decide), hd5_5]; rfl
    have hd6_27 : d6.getReg .x27 = c1.getReg .x27 :=
      (gr_slli_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_srli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans (gr_addi_ne (by decide))))))
    rw [gr_add_eq (by decide), hd6_27, hd6_5, h27c, h19c]
    have hbv : (((BitVec.ofNat 64 s_idx * (BitVec.ofNat 64 s_idx + signExtend12 4095)) >>> 1 + BitVec.ofNat 64 s_idx) + signExtend12 4095) <<< 5 =
        BitVec.ofNat 64 (32 * lamIdx s_idx (s_idx - 1)) := by
      have hs4 : s_idx < 4 := by omega
      interval_cases s_idx <;> decide
    rw [hbv, bv64_add_nat]
  -- 191..198: load LAM[s][s-1] into a0..a3, copy to a4..a7
  have hlsj : lamIdx s_idx (s_idx - 1) < 6 := by
    have hs4 : s_idx < 4 := by omega
    unfold lamIdx; interval_cases s_idx <;> decide
  obtain ⟨d8, r_ldL, pd8, hmd8, hd8_10, hd8_11, hd8_12, hd8_13, hrd8⟩ :=
    run_ld256_a hsb hperm (idx := 191) (rs1 := .x5) (base := 288) (soff := 32 * lamIdx s_idx (s_idx - 1))
      (by decide) pd7 hd7_5 (by unfold SCRATCH_BYTES; omega) (by omega) (by decide)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) dec_191 dec_192 dec_193 dec_194
  let d9 := execInstrBr d8 (.ADDI .x14 .x10 0)
  let d10 := execInstrBr d9 (.ADDI .x15 .x11 0)
  let d11 := execInstrBr d10 (.ADDI .x16 .x12 0)
  let d12 := execInstrBr d11 (.ADDI .x17 .x13 0)
  let d13 := execInstrBr d12 (.JAL .x1 1828)
  have pd9 : d9.pc = _ := pc_addi.trans (b_pc_adv d8 195 pd8); have pd10 : d10.pc = _ := pc_addi.trans (b_pc_adv d9 196 pd9); have pd11 : d11.pc = _ := pc_addi.trans (b_pc_adv d10 197 pd10); have pd12 : d12.pc = _ := pc_addi.trans (b_pc_adv d11 198 pd11)
  have pd13 : d13.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
    have hd12pc : d12.pc = BitVec.ofNat 64 (4096 + 4 * 199) := pd12
    rw [pc_jal, hd12pc, show signExtend21 (1828 : BitVec 21) = BitVec.ofNat 64 1828 by decide, ← BitVec.ofNat_add]
  have hrd13 : d13.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 200) := by
    rw [gr_jal_eq (by decide)]; exact b_pc_adv d12 199 pd12
  obtain ⟨e0, r_m2, pe0, hme0, he0_u, hre0⟩ := run_mul256 (regions := regions) d13 pd13
  have pe0' : e0.pc = BitVec.ofNat 64 (4096 + 4 * 200) := by rw [pe0, hrd13]; exact even_pc_mask (by omega) (by omega)
  have hmem_d7 : d7.mem = c1.mem :=
    mem_add.trans (mem_slli.trans (mem_addi.trans (mem_add.trans (mem_srli.trans (mem_mul.trans mem_addi)))))
  have hmem_e0 : e0.mem = c1.mem :=
    hme0.trans (mem_jal.trans (mem_addi.trans (mem_addi.trans (mem_addi.trans (mem_addi.trans (hmd8.trans hmem_d7))))))
  have hd13_a : toI256 (d13.getReg .x10) (d13.getReg .x11) (d13.getReg .x12) (d13.getReg .x13) = bLam G s_idx (s_idx - 1) := by
    have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → d13.getReg r = d8.getReg r := fun r hr => by
      have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (gr_jal_ne h1).trans ((gr_addi_ne h17).trans ((gr_addi_ne h16).trans ((gr_addi_ne h15).trans (gr_addi_ne h14))))
    rw [hkeep .x10 (by simp), hkeep .x11 (by simp), hkeep .x12 (by simp), hkeep .x13 (by simp), hd8_10, hd8_11, hd8_12, hd8_13]
    have hread1 := readI256_eq_of_words
      (rdW_mem_eq hmem_d7 (lamAddr sb s_idx (s_idx - 1) 0))
      (rdW_mem_eq hmem_d7 (lamAddr sb s_idx (s_idx - 1) 0 + 8))
      (rdW_mem_eq hmem_d7 (lamAddr sb s_idx (s_idx - 1) 0 + 16))
      (rdW_mem_eq hmem_d7 (lamAddr sb s_idx (s_idx - 1) 0 + 24))
    have hread2 := readI256_eq_of_words
      (hc1_mem_out (lamAddr sb s_idx (s_idx - 1) 0) (by unfold lamAddr; omega) (Or.inl (by unfold lamAddr; omega)))
      (hc1_mem_out (lamAddr sb s_idx (s_idx - 1) 0 + 8) (by unfold lamAddr; omega) (Or.inl (by unfold lamAddr; omega)))
      (hc1_mem_out (lamAddr sb s_idx (s_idx - 1) 0 + 16) (by unfold lamAddr; omega) (Or.inl (by unfold lamAddr; omega)))
      (hc1_mem_out (lamAddr sb s_idx (s_idx - 1) 0 + 24) (by unfold lamAddr; omega) (Or.inl (by unfold lamAddr; omega)))
    have haddr : sb + 32 * lamIdx s_idx (s_idx - 1) + 288 = lamAddr sb s_idx (s_idx - 1) 0 := by unfold lamAddr; omega
    rw [haddr]
    exact hread1.trans (hread2.trans (hL s_idx (s_idx - 1) (by omega) le_rfl))
  have hd13_b : toI256 (d13.getReg .x14) (d13.getReg .x15) (d13.getReg .x16) (d13.getReg .x17) = bLam G s_idx (s_idx - 1) := by
    have hz : signExtend12 (0 : BitVec 12) = 0#64 := by decide
    have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → d13.getReg r = d8.getReg r := fun r hr => by
      have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (gr_jal_ne h1).trans ((gr_addi_ne h17).trans ((gr_addi_ne h16).trans ((gr_addi_ne h15).trans (gr_addi_ne h14))))
    have hv14 : d13.getReg .x14 = d13.getReg .x10 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide))))), hz, BitVec.add_zero, hkeep .x10 (by simp)]
    have hv15 : d13.getReg .x15 = d13.getReg .x11 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide)))), hz, BitVec.add_zero, gr_addi_ne (by decide), hkeep .x11 (by simp)]
    have hv16 : d13.getReg .x16 = d13.getReg .x12 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide))), hz, BitVec.add_zero, gr_addi_ne (by decide), gr_addi_ne (by decide), hkeep .x12 (by simp)]
    have hv17 : d13.getReg .x17 = d13.getReg .x13 := by
      rw [(gr_jal_ne (by decide)).trans (gr_addi_eq (by decide)), hz, BitVec.add_zero, gr_addi_ne (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide), hkeep .x13 (by simp)]
    rw [hv14, hv15, hv16, hv17]; exact hd13_a
  have he0_sq : toI256 (e0.getReg .x10) (e0.getReg .x11) (e0.getReg .x12) (e0.getReg .x13) = bLam G s_idx (s_idx - 1) ^ 2 := by
    have h := toI256_mul_of_bounds he0_u (by rw [hd13_a, hd13_b, ← sq, abs_of_nonneg hlam_sq.1]; unfold HALF256; omega)
    rw [hd13_a, hd13_b] at h; simpa [sq] using h
  have he0_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → e0.getReg r = s.getReg r := fun r hr => by
    have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hre0 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    exact (gr_jal_ne h1).trans ((gr_addi_ne h17).trans ((gr_addi_ne h16).trans ((gr_addi_ne h15).trans ((gr_addi_ne h14).trans
      ((hrd8 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
             (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((gr_add_ne h5).trans ((gr_slli_ne h5).trans ((gr_addi_ne h5).trans ((gr_add_ne h5).trans
        ((gr_srli_ne h5).trans ((gr_mul_ne h5).trans ((gr_addi_ne h5).trans ((hrc1 r).trans (hc0_keep r hr))))))))))))))
  -- 200..203: load tmp into t0..t3; 204..219: add256; 220..228: mul by 4; 229..232: store tmp
  have he0_27 := (he0_keep .x27 (by simp)).trans hs11
  let e1 := execInstrBr e0 (.LD .x5 .x27 544)
  let e2 := execInstrBr e1 (.LD .x6 .x27 552)
  let e3 := execInstrBr e2 (.LD .x7 .x27 560)
  let e4 := execInstrBr e3 (.LD .x28 .x27 568)
  have pe1 : e1.pc = _ := pc_ld.trans (b_pc_adv e0 200 pe0'); have pe2 : e2.pc = _ := pc_ld.trans (b_pc_adv e1 201 pe1); have pe3 : e3.pc = _ := pc_ld.trans (b_pc_adv e2 202 pe2); have pe4 : e4.pc = _ := pc_ld.trans (b_pc_adv e3 203 pe3)
  have he200 : e0.getReg .x27 + signExtend12 544 = BitVec.ofNat 64 (sb + 544) := by
    rw [he0_27, show (544 : BitVec 12) = BitVec.ofNat 12 544 from rfl, bv64_add_off sb 544 (by omega) (by decide)]
  have he201 : e1.getReg .x27 + signExtend12 552 = BitVec.ofNat 64 (sb + 552) := by
    rw [(gr_ld_ne (by decide)).trans he0_27, show (552 : BitVec 12) = BitVec.ofNat 12 552 from rfl, bv64_add_off sb 552 (by omega) (by decide)]
  have he202 : e2.getReg .x27 + signExtend12 560 = BitVec.ofNat 64 (sb + 560) := by
    rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans he0_27), show (560 : BitVec 12) = BitVec.ofNat 12 560 from rfl, bv64_add_off sb 560 (by omega) (by decide)]
  have he203 : e3.getReg .x27 + signExtend12 568 = BitVec.ofNat 64 (sb + 568) := by
    rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans he0_27)), show (568 : BitVec 12) = BitVec.ofNat 12 568 from rfl, bv64_add_off sb 568 (by omega) (by decide)]
  have r_ldt := (((GuardedRuns.step_ld (regions := regions) (by decide) pe0' dec_200 he200 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 544 (by unfold SCRATCH_BYTES; omega) (by decide))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pe1 dec_201 he201 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 552 (by unfold SCRATCH_BYTES; omega) (by decide)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pe2 dec_202 he202 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 560 (by unfold SCRATCH_BYTES; omega) (by decide)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pe3 dec_203 he203 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 568 (by unfold SCRATCH_BYTES; omega) (by decide)))
  have he4_t : toI256 (e4.getReg .x5) (e4.getReg .x6) (e4.getReg .x7) (e4.getReg .x28) = bD G (s_idx + 1) * bD G (s_idx - 1) := by
    have hv5 : e4.getReg .x5 = rdW c1 (sb + 544) := by
      rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_ld_ne (by decide))),
        b_ld_val e0 .x5 .x27 544 (sb + 544) he200 (by decide), rdW_mem_eq hmem_e0]
    have hv6 : e4.getReg .x6 = rdW c1 (sb + 552) := by
      rw [(gr_ld_ne (by decide)).trans (gr_ld_ne (by decide)),
        b_ld_val e1 .x6 .x27 552 (sb + 552) he201 (by decide), rdW_mem_eq (mem_ld.trans hmem_e0)]
    have hv7 : e4.getReg .x7 = rdW c1 (sb + 560) := by
      rw [gr_ld_ne (by decide),
        b_ld_val e2 .x7 .x27 560 (sb + 560) he202 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans hmem_e0))]
    have hv28 : e4.getReg .x28 = rdW c1 (sb + 568) := by
      rw [b_ld_val e3 .x28 .x27 568 (sb + 568) he203 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_e0)))]
    rw [hv5, hv6, hv7, hv28]; exact hc1_tmp
  have he4_a : toI256 (e4.getReg .x10) (e4.getReg .x11) (e4.getReg .x12) (e4.getReg .x13) = bLam G s_idx (s_idx - 1) ^ 2 := by
    have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → e4.getReg r = e0.getReg r := fun r hr => by
      have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h6 : .x6 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h7 : .x7 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h28 : .x28 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (gr_ld_ne h28).trans ((gr_ld_ne h7).trans ((gr_ld_ne h6).trans (gr_ld_ne h5)))
    rw [hkeep .x10 (by simp), hkeep .x11 (by simp), hkeep .x12 (by simp), hkeep .x13 (by simp)]; exact he0_sq
  obtain ⟨e5, r_add, pe5, hme5, he5_sum, hre5⟩ :=
    run_add256_tmp (regions := regions) (s := e4) (idx := 204) (by decide) pe4
      (by rw [he4_t, he4_a]; unfold HALF256; omega) (by rw [he4_t, he4_a]; unfold HALF256; omega)
      dec_204 dec_205 dec_206 dec_207 dec_208 dec_209 dec_210 dec_211 dec_212 dec_213 dec_214 dec_215 dec_216 dec_217 dec_218 dec_219
  let f1 := execInstrBr e5 (.ADDI .x10 .x5 0)
  let f2 := execInstrBr f1 (.ADDI .x11 .x6 0)
  let f3 := execInstrBr f2 (.ADDI .x12 .x7 0)
  let f4 := execInstrBr f3 (.ADDI .x13 .x28 0)
  let f5 := execInstrBr f4 (.ADDI .x14 .x0 4)
  let f6 := execInstrBr f5 (.ADDI .x15 .x0 0)
  let f7 := execInstrBr f6 (.ADDI .x16 .x0 0)
  let f8 := execInstrBr f7 (.ADDI .x17 .x0 0)
  let f9 := execInstrBr f8 (.JAL .x1 1712)
  have pf1 : f1.pc = _ := pc_addi.trans (b_pc_adv e5 220 pe5); have pf2 : f2.pc = _ := pc_addi.trans (b_pc_adv f1 221 pf1); have pf3 : f3.pc = _ := pc_addi.trans (b_pc_adv f2 222 pf2); have pf4 : f4.pc = _ := pc_addi.trans (b_pc_adv f3 223 pf3)
  have pf5 : f5.pc = _ := pc_addi.trans (b_pc_adv f4 224 pf4); have pf6 : f6.pc = _ := pc_addi.trans (b_pc_adv f5 225 pf5); have pf7 : f7.pc = _ := pc_addi.trans (b_pc_adv f6 226 pf6); have pf8 : f8.pc = _ := pc_addi.trans (b_pc_adv f7 227 pf7)
  have pf9 : f9.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
    have hf8pc : f8.pc = BitVec.ofNat 64 (4096 + 4 * 228) := pf8
    rw [pc_jal, hf8pc, show signExtend21 (1712 : BitVec 21) = BitVec.ofNat 64 1712 by decide, ← BitVec.ofNat_add]
  have hrf9 : f9.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 229) := by
    rw [gr_jal_eq (by decide)]; exact b_pc_adv f8 228 pf8
  obtain ⟨f10, r_m3, pf10, hmf10, hf10_u, hrf10⟩ := run_mul256 (regions := regions) f9 pf9
  have pf10' : f10.pc = BitVec.ofNat 64 (4096 + 4 * 229) := by rw [pf10, hrf9]; exact even_pc_mask (by omega) (by omega)
  have hcopy : f9.getReg .x10 = e5.getReg .x5 ∧ f9.getReg .x11 = e5.getReg .x6 ∧
      f9.getReg .x12 = e5.getReg .x7 ∧ f9.getReg .x13 = e5.getReg .x28 := by
    have hz : signExtend12 (0 : BitVec 12) = 0#64 := by decide
    have hcopy_aux : ∀ (s0 : State),
        let s1 := execInstrBr s0 (.ADDI .x10 .x5 0)
        let s2 := execInstrBr s1 (.ADDI .x11 .x6 0)
        let s3 := execInstrBr s2 (.ADDI .x12 .x7 0)
        let s4 := execInstrBr s3 (.ADDI .x13 .x28 0)
        let s5 := execInstrBr s4 (.ADDI .x14 .x0 4)
        let s6 := execInstrBr s5 (.ADDI .x15 .x0 0)
        let s7 := execInstrBr s6 (.ADDI .x16 .x0 0)
        let s8 := execInstrBr s7 (.ADDI .x17 .x0 0)
        let s9 := execInstrBr s8 (.JAL .x1 1712)
        s9.getReg .x10 = s0.getReg .x5 ∧ s9.getReg .x11 = s0.getReg .x6 ∧
        s9.getReg .x12 = s0.getReg .x7 ∧ s9.getReg .x13 = s0.getReg .x28 := fun s0 => by
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (gr_jal_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <|
          (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <|
          (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <|
          (gr_addi_eq (by decide)).trans (by rw [hz, BitVec.add_zero])
      · exact (gr_jal_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <|
          (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <|
          (gr_addi_ne (by decide)).trans <| (gr_addi_eq (by decide)).trans <|
          (by rw [hz, BitVec.add_zero]; exact gr_addi_ne (by decide))
      · exact (gr_jal_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <|
          (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <|
          (gr_addi_eq (by decide)).trans <|
          (by rw [hz, BitVec.add_zero]; exact (gr_addi_ne (by decide)).trans (gr_addi_ne (by decide)))
      · exact (gr_jal_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <|
          (gr_addi_ne (by decide)).trans <| (gr_addi_ne (by decide)).trans <| (gr_addi_eq (by decide)).trans <|
          (by rw [hz, BitVec.add_zero]; exact (gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_ne (by decide))))
    exact hcopy_aux e5
  have hf9_a : toI256 (f9.getReg .x10) (f9.getReg .x11) (f9.getReg .x12) (f9.getReg .x13) =
      bD G (s_idx + 1) * bD G (s_idx - 1) + bLam G s_idx (s_idx - 1) ^ 2 := by
    rw [hcopy.1, hcopy.2.1, hcopy.2.2.1, hcopy.2.2.2, he5_sum, he4_t, he4_a]
  have hf9_b : toI256 (f9.getReg .x14) (f9.getReg .x15) (f9.getReg .x16) (f9.getReg .x17) = 4 := by
    have hz : signExtend12 (0 : BitVec 12) = 0#64 := by decide
    have hv14 : f9.getReg .x14 = 4#64 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide))))),
        show f4.getReg .x0 = 0#64 by simp [MachineState.getReg], show signExtend12 (4 : BitVec 12) = 4#64 by decide]; decide
    have hv15 : f9.getReg .x15 = 0#64 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide)))),
        show f5.getReg .x0 = 0#64 by simp [MachineState.getReg], hz]; decide
    have hv16 : f9.getReg .x16 = 0#64 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide))),
        show f6.getReg .x0 = 0#64 by simp [MachineState.getReg], hz]; decide
    have hv17 : f9.getReg .x17 = 0#64 := by
      rw [(gr_jal_ne (by decide)).trans (gr_addi_eq (by decide)),
        show f7.getReg .x0 = 0#64 by simp [MachineState.getReg], hz]; decide
    rw [hv14, hv15, hv16, hv17]; decide
  have hf10_lhs : toI256 (f10.getReg .x10) (f10.getReg .x11) (f10.getReg .x12) (f10.getReg .x13) = lhsVal := by
    have h := toI256_mul_of_bounds hf10_u (by rw [hf9_a, hf9_b, show (bD G (s_idx + 1) * bD G (s_idx - 1) + bLam G s_idx (s_idx - 1) ^ 2) * 4 = lhsVal by ring, abs_of_nonneg hlhs_bd.1]; unfold HALF256; omega)
    rw [hf9_a, hf9_b] at h; simpa [lhsVal, mul_comm] using h
  have hf10_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → f10.getReg r = s.getReg r := fun r hr => by
    have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h6 : .x6 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h7 : .x7 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h10 : .x10 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : .x11 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : .x12 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : .x13 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h28 : .x28 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hrf10 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    exact (gr_jal_ne h1).trans ((gr_addi_ne h17).trans ((gr_addi_ne h16).trans ((gr_addi_ne h15).trans ((gr_addi_ne h14).trans
      ((gr_addi_ne h13).trans ((gr_addi_ne h12).trans ((gr_addi_ne h11).trans ((gr_addi_ne h10).trans
      ((hre5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
             (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
             (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((gr_ld_ne h28).trans ((gr_ld_ne h7).trans ((gr_ld_ne h6).trans ((gr_ld_ne h5).trans (he0_keep r hr))))))))))))))
  obtain ⟨f11, r_sd3, pf11, hrf11, hmf11⟩ :=
    run_sd256 hsb hperm (idx := 229) (rs1 := .x27) (r0 := .x10) (r1 := .x11) (r2 := .x12) (r3 := .x13)
      (base := 544) (soff := 0) (by decide) pf10' (by simpa using (hf10_keep .x27 (by simp)).trans hs11)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) (by decide) dec_229 dec_230 dec_231 dec_232
  have hf11_lhs : readI256 f11 (sb + 544) = lhsVal := by
    rw [readI256,
      show rdW f11 (sb + 544) = f10.getReg .x10 by simpa using hmf11 (sb + 544) (by omega),
      show rdW f11 (sb + 544 + 8) = f10.getReg .x11 by simpa [show sb + 544 + 8 = sb + 552 by omega] using hmf11 (sb + 552) (by omega),
      show rdW f11 (sb + 544 + 16) = f10.getReg .x12 by simpa [show sb + 544 + 16 = sb + 560 by omega] using hmf11 (sb + 560) (by omega),
      show rdW f11 (sb + 544 + 24) = f10.getReg .x13 by simpa [show sb + 544 + 24 = sb + 568 by omega] using hmf11 (sb + 568) (by omega)]
    exact hf10_lhs
  have hmem_f10 : f10.mem = c1.mem :=
    hmf10.trans (mem_jal.trans (mem_addi.trans (mem_addi.trans (mem_addi.trans (mem_addi.trans
      (mem_addi.trans (mem_addi.trans (mem_addi.trans (mem_addi.trans
      (hme5.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_e0))))))))))))))
  have hf11_mem_out : ∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW f11 a = rdW s a := fun a ha ho => by
    have h := hmf11 a ha; simp only [Nat.add_zero, show a ≠ sb + 544 by omega, show a ≠ sb + 552 by omega,
      show a ≠ sb + 560 by omega, show a ≠ sb + 568 by omega, ite_false] at h
    exact h.trans ((rdW_mem_eq hmem_f10 a).trans (hc1_mem_out a ha ho))
  have r3 := ((((((b_pure (regions := regions) c1 184 _ (by decide) pc1 dec_184).thenDo
    (b_pure (regions := regions) d1 185 _ (by decide) pd1 dec_185)).thenDo
    (b_pure (regions := regions) d2 186 _ (by decide) pd2 dec_186)).thenDo
    (b_pure (regions := regions) d3 187 _ (by decide) pd3 dec_187)).thenDo
    (b_pure (regions := regions) d4 188 _ (by decide) pd4 dec_188)).thenDo
    (b_pure (regions := regions) d5 189 _ (by decide) pd5 dec_189)).thenDo
    (b_pure (regions := regions) d6 190 _ (by decide) pd6 dec_190)
  have r4 := ((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r_ldL)).thenDo
    (GuardedRunsLe.of_exact (((((b_pure (regions := regions) d8 195 _ (by decide) pd8 dec_195).thenDo
      (b_pure (regions := regions) d9 196 _ (by decide) pd9 dec_196)).thenDo
      (b_pure (regions := regions) d10 197 _ (by decide) pd10 dec_197)).thenDo
      (b_pure (regions := regions) d11 198 _ (by decide) pd11 dec_198)).thenDo
      (b_pure (regions := regions) d12 199 _ (by decide) pd12 dec_199)))).thenDo
    (GuardedRunsLe.of_exact r_m2)).thenDo (GuardedRunsLe.of_exact r_ldt)).thenDo
    (GuardedRunsLe.of_exact r_add)).thenDo
    (((GuardedRunsLe.of_exact (((((((((b_pure (regions := regions) e5 220 _ (by decide) pe5 dec_220).thenDo
      (b_pure (regions := regions) f1 221 _ (by decide) pf1 dec_221)).thenDo
      (b_pure (regions := regions) f2 222 _ (by decide) pf2 dec_222)).thenDo
      (b_pure (regions := regions) f3 223 _ (by decide) pf3 dec_223)).thenDo
      (b_pure (regions := regions) f4 224 _ (by decide) pf4 dec_224)).thenDo
      (b_pure (regions := regions) f5 225 _ (by decide) pf5 dec_225)).thenDo
      (b_pure (regions := regions) f6 226 _ (by decide) pf6 dec_226)).thenDo
      (b_pure (regions := regions) f7 227 _ (by decide) pf7 dec_227)).thenDo
      (b_pure (regions := regions) f8 228 _ (by decide) pf8 dec_228))).thenDo
      (GuardedRunsLe.of_exact r_m3)).thenDo (GuardedRunsLe.of_exact r_sd3))
  exact ⟨f11, (r2.thenDo r4).mono (by omega) (by simp only [instructionCycles]; omega), pf11, hf11_lhs, hf11_mem_out,
    fun r hr => (hrf11 r).trans (hf10_keep r hr)⟩

private theorem sr_done_cmp {regions : MemoryRegions} (j4 : State) (lhsVal rhsVal : Int)
    (hlhs_bd : 0 ≤ lhsVal ∧ lhsVal < 2 ^ 219) (hrhs_bd : 0 ≤ rhsVal ∧ rhsVal < 2 ^ 218)
    (pj4 : j4.pc = BitVec.ofNat 64 (4096 + 4 * 253))
    (hj4_lhs : toI256 (j4.getReg .x5) (j4.getReg .x6) (j4.getReg .x7) (j4.getReg .x28) = lhsVal)
    (hj4_rhs : toI256 (j4.getReg .x10) (j4.getReg .x11) (j4.getReg .x12) (j4.getReg .x13) = rhsVal) :
    ∃ stc, GuardedRunsLe regions image j4 stc 8 8 ∧
      stc.mem = j4.mem ∧
      (∀ r : Reg, stc.getReg r = j4.getReg r) ∧
      ((lhsVal < rhsVal ∧ stc.pc = BitVec.ofNat 64 (4096 + 4 * 261)) ∨
       (rhsVal ≤ lhsVal ∧ stc.pc = BitVec.ofNat 64 (4096 + 4 * 279))) := by
  have hlu : toU256 (j4.getReg .x5) (j4.getReg .x6) (j4.getReg .x7) (j4.getReg .x28) = lhsVal.toNat := by
    have h := toI256_mod_eq (j4.getReg .x5) (j4.getReg .x6) (j4.getReg .x7) (j4.getReg .x28)
    rw [hj4_lhs] at h
    have hlt := toU256_lt (j4.getReg .x5) (j4.getReg .x6) (j4.getReg .x7) (j4.getReg .x28)
    unfold B256 at h hlt
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    have : (lhsVal % (2 ^ 256 : Int)) = lhsVal := Int.emod_eq_of_lt hlhs_bd.1 (by
      have hcap : (2 : Int) ^ 219 < 2 ^ 256 := by norm_num
      linarith [hlhs_bd.2])
    rw [this] at h; omega
  have hru : toU256 (j4.getReg .x10) (j4.getReg .x11) (j4.getReg .x12) (j4.getReg .x13) = rhsVal.toNat := by
    have h := toI256_mod_eq (j4.getReg .x10) (j4.getReg .x11) (j4.getReg .x12) (j4.getReg .x13)
    rw [hj4_rhs] at h
    have hlt := toU256_lt (j4.getReg .x10) (j4.getReg .x11) (j4.getReg .x12) (j4.getReg .x13)
    unfold B256 at h hlt
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    have : (rhsVal % (2 ^ 256 : Int)) = rhsVal := Int.emod_eq_of_lt hrhs_bd.1 (by
      have hcap : (2 : Int) ^ 218 < 2 ^ 256 := by norm_num
      linarith [hrhs_bd.2])
    rw [this] at h; omega
  have h3_l : (j4.getReg .x28).toNat < 2 ^ 63 := by
    have hle : B64 ^ 3 * (j4.getReg .x28).toNat ≤ toU256 (j4.getReg .x5) (j4.getReg .x6) (j4.getReg .x7) (j4.getReg .x28) := by
      unfold toU256 B64; omega
    have hb64 : B64 ^ 3 = 2 ^ 192 := by unfold B64; norm_num
    rw [hb64, hlu] at hle
    by_contra hc; push Not at hc
    have hm := Nat.mul_le_mul_left (2 ^ 192) hc
    have : lhsVal.toNat < 2 ^ 219 := by omega
    omega
  have h3_r : (j4.getReg .x13).toNat < 2 ^ 63 := by
    have hle : B64 ^ 3 * (j4.getReg .x13).toNat ≤ toU256 (j4.getReg .x10) (j4.getReg .x11) (j4.getReg .x12) (j4.getReg .x13) := by
      unfold toU256 B64; omega
    have hb64 : B64 ^ 3 = 2 ^ 192 := by unfold B64; norm_num
    rw [hb64, hru] at hle
    by_contra hc; push Not at hc
    have hm := Nat.mul_le_mul_left (2 ^ 192) hc
    have : rhsVal.toNat < 2 ^ 218 := by omega
    omega
  have hiff := bv64_lt_u256_branch (j4.getReg .x5) (j4.getReg .x6) (j4.getReg .x7) (j4.getReg .x28)
    (j4.getReg .x10) (j4.getReg .x11) (j4.getReg .x12) (j4.getReg .x13) h3_l h3_r
  dsimp only at hiff
  have hs_eq : ∀ (x y : Limb), x.toNat < 2 ^ 63 → y.toNat < 2 ^ 63 → (x.slt y = true ↔ x.toNat < y.toNat) := fun x y hx hy => by
    simp [BitVec.slt, BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
  have hu_eq : ∀ (x y : Limb), x.ult y = true ↔ x.toNat < y.toNat := fun x y => by simp [BitVec.ult]
  set t0 := j4.getReg .x5; set t1 := j4.getReg .x6; set t2 := j4.getReg .x7; set t3 := j4.getReg .x28
  set a0 := j4.getReg .x10; set a1 := j4.getReg .x11; set a2 := j4.getReg .x12; set a3 := j4.getReg .x13
  -- Step through 253..260 directly by cases
  let c0 := execInstrBr j4 (.BLT .x28 .x13 32)
  have r253 : GuardedRunsLe regions image j4 c0 1 1 :=
    (GuardedRunsLe.of_exact (b_pure (regions := regions) j4 253 _ (by decide) pj4 dec_253)).mono le_rfl (by simp only [instructionCycles]; omega)
  have hc0_reg : ∀ r, c0.getReg r = j4.getReg r := fun _ => gr_blt
  have hc0_mem : c0.mem = j4.mem := mem_blt
  by_cases h3lt : t3.toNat < a3.toNat
  · have hbr : t3.slt a3 = true := (hs_eq t3 a3 h3_l h3_r).mpr h3lt
    have pc0 : c0.pc = BitVec.ofNat 64 (4096 + 4 * 261) := by
      dsimp only [c0, execInstrBr]; rw [ite_eq_left hbr]; dsimp only [MachineState.setPC]; rw [pj4]
      exact sr_done_pc_off 253 32 261 (by decide) (by decide)
    have hlt_u : toU256 t0 t1 t2 t3 < toU256 a0 a1 a2 a3 := hiff.mp (by rw [hbr]; rfl)
    exact ⟨c0, r253.mono (by omega) (by omega), hc0_mem, hc0_reg, Or.inl ⟨by omega, pc0⟩⟩
  · have hbr3 : t3.slt a3 = false := by cases h : t3.slt a3; rfl; exact absurd ((hs_eq t3 a3 h3_l h3_r).mp h) h3lt
    have pc0 : c0.pc = BitVec.ofNat 64 (4096 + 4 * 254) := by
      dsimp only [c0, execInstrBr]; rw [hbr3, ite_eq_right Bool.false_ne_true]; dsimp only [MachineState.setPC]
      exact b_pc_adv j4 253 pj4
    let c1 := execInstrBr c0 (.BNE .x28 .x13 100)
    have r01 : GuardedRunsLe regions image j4 c1 2 2 :=
      (r253.thenDo (GuardedRunsLe.of_exact (b_pure (regions := regions) c0 254 _ (by decide) pc0 dec_254))).mono le_rfl (by simp only [instructionCycles]; omega)
    have hc1_reg : ∀ r, c1.getReg r = j4.getReg r := fun r => gr_bne.trans (hc0_reg r)
    have hc1_mem : c1.mem = j4.mem := mem_bne.trans hc0_mem
    by_cases h3ne : t3 ≠ a3
    · have hbn3 : (t3 != a3) = true := bne_iff_ne.mpr h3ne
      have pc1 : c1.pc = BitVec.ofNat 64 (4096 + 4 * 279) := by
        dsimp only [c1, execInstrBr]; rw [hc0_reg .x28, hc0_reg .x13, ite_eq_left hbn3]; dsimp only [MachineState.setPC]; rw [pc0]
        exact sr_done_pc_off 254 100 279 (by decide) (by decide)
      have hge : rhsVal ≤ lhsVal := by
        have hnot : ¬(toU256 t0 t1 t2 t3 < toU256 a0 a1 a2 a3) := fun hlt => by
          have hb := hiff.mpr hlt
          rw [hbr3, beq_eq_false_iff_ne.mpr h3ne] at hb; cases hb
        omega
      exact ⟨c1, r01.mono (by omega) (by omega), hc1_mem, hc1_reg, Or.inr ⟨hge, pc1⟩⟩
    · have h3eq : t3 = a3 := not_not.mp h3ne
      have hbe3 : (t3 != a3) = false := by rw [h3eq]; simp
      have pc1 : c1.pc = BitVec.ofNat 64 (4096 + 4 * 255) := by
        dsimp only [c1, execInstrBr]; rw [hc0_reg .x28, hc0_reg .x13, hbe3, ite_eq_right Bool.false_ne_true]; dsimp only [MachineState.setPC]
        exact b_pc_adv c0 254 pc0
      let c2 := execInstrBr c1 (.BLTU .x7 .x12 24)
      have r02 : GuardedRunsLe regions image j4 c2 3 3 :=
        (r01.thenDo (GuardedRunsLe.of_exact (b_pure (regions := regions) c1 255 _ (by decide) pc1 dec_255))).mono le_rfl (by simp only [instructionCycles]; omega)
      have hc2_reg : ∀ r, c2.getReg r = j4.getReg r := fun r => gr_bltu.trans (hc1_reg r)
      have hc2_mem : c2.mem = j4.mem := mem_bltu.trans hc1_mem
      by_cases h2lt : t2.toNat < a2.toNat
      · have hbr : t2.ult a2 = true := (hu_eq t2 a2).mpr h2lt
        have pc2 : c2.pc = BitVec.ofNat 64 (4096 + 4 * 261) := by
          dsimp only [c2, execInstrBr]; rw [hc1_reg .x7, hc1_reg .x12, ite_eq_left hbr]; dsimp only [MachineState.setPC]; rw [pc1]
          exact sr_done_pc_off 255 24 261 (by decide) (by decide)
        have hlt_u : toU256 t0 t1 t2 t3 < toU256 a0 a1 a2 a3 :=
          hiff.mp (by rw [hbr3, h3eq, beq_self_eq_true, hbr]; simp only [Bool.true_and, Bool.false_or, Bool.true_or, Bool.or_true])
        exact ⟨c2, r02.mono (by omega) (by omega), hc2_mem, hc2_reg, Or.inl ⟨by omega, pc2⟩⟩
      · have hbr2 : t2.ult a2 = false := by cases h : t2.ult a2; rfl; exact absurd ((hu_eq t2 a2).mp h) h2lt
        have pc2 : c2.pc = BitVec.ofNat 64 (4096 + 4 * 256) := by
          dsimp only [c2, execInstrBr]; rw [hc1_reg .x7, hc1_reg .x12, hbr2, ite_eq_right Bool.false_ne_true]; dsimp only [MachineState.setPC]
          exact b_pc_adv c1 255 pc1
        let c3 := execInstrBr c2 (.BNE .x7 .x12 92)
        have r03 : GuardedRunsLe regions image j4 c3 4 4 :=
          (r02.thenDo (GuardedRunsLe.of_exact (b_pure (regions := regions) c2 256 _ (by decide) pc2 dec_256))).mono le_rfl (by simp only [instructionCycles]; omega)
        have hc3_reg : ∀ r, c3.getReg r = j4.getReg r := fun r => gr_bne.trans (hc2_reg r)
        have hc3_mem : c3.mem = j4.mem := mem_bne.trans hc2_mem
        by_cases h2ne : t2 ≠ a2
        · have hbn2 : (t2 != a2) = true := bne_iff_ne.mpr h2ne
          have pc3 : c3.pc = BitVec.ofNat 64 (4096 + 4 * 279) := by
            dsimp only [c3, execInstrBr]; rw [hc2_reg .x7, hc2_reg .x12, ite_eq_left hbn2]; dsimp only [MachineState.setPC]; rw [pc2]
            exact sr_done_pc_off 256 92 279 (by decide) (by decide)
          have hge : rhsVal ≤ lhsVal := by
            have hnot : ¬(toU256 t0 t1 t2 t3 < toU256 a0 a1 a2 a3) := fun hlt => by
              have hb := hiff.mpr hlt
              rw [hbr3, h3eq, beq_self_eq_true, hbr2, beq_eq_false_iff_ne.mpr h2ne] at hb; cases hb
            omega
          exact ⟨c3, r03.mono (by omega) (by omega), hc3_mem, hc3_reg, Or.inr ⟨hge, pc3⟩⟩
        · have h2eq : t2 = a2 := not_not.mp h2ne
          have hbe2 : (t2 != a2) = false := by rw [h2eq]; simp
          have pc3 : c3.pc = BitVec.ofNat 64 (4096 + 4 * 257) := by
            dsimp only [c3, execInstrBr]; rw [hc2_reg .x7, hc2_reg .x12, hbe2, ite_eq_right Bool.false_ne_true]; dsimp only [MachineState.setPC]
            exact b_pc_adv c2 256 pc2
          let c4 := execInstrBr c3 (.BLTU .x6 .x11 16)
          have r04 : GuardedRunsLe regions image j4 c4 5 5 :=
            (r03.thenDo (GuardedRunsLe.of_exact (b_pure (regions := regions) c3 257 _ (by decide) pc3 dec_257))).mono le_rfl (by simp only [instructionCycles]; omega)
          have hc4_reg : ∀ r, c4.getReg r = j4.getReg r := fun r => gr_bltu.trans (hc3_reg r)
          have hc4_mem : c4.mem = j4.mem := mem_bltu.trans hc3_mem
          by_cases h1lt : t1.toNat < a1.toNat
          · have hbr : t1.ult a1 = true := (hu_eq t1 a1).mpr h1lt
            have pc4 : c4.pc = BitVec.ofNat 64 (4096 + 4 * 261) := by
              dsimp only [c4, execInstrBr]; rw [hc3_reg .x6, hc3_reg .x11, ite_eq_left hbr]; dsimp only [MachineState.setPC]; rw [pc3]
              exact sr_done_pc_off 257 16 261 (by decide) (by decide)
            have hlt_u : toU256 t0 t1 t2 t3 < toU256 a0 a1 a2 a3 :=
              hiff.mp (by rw [hbr3, h3eq, beq_self_eq_true, hbr2, h2eq, beq_self_eq_true, hbr]; simp only [Bool.true_and, Bool.false_or, Bool.true_or, Bool.or_true])
            exact ⟨c4, r04.mono (by omega) (by omega), hc4_mem, hc4_reg, Or.inl ⟨by omega, pc4⟩⟩
          · have hbr1 : t1.ult a1 = false := by cases h : t1.ult a1; rfl; exact absurd ((hu_eq t1 a1).mp h) h1lt
            have pc4 : c4.pc = BitVec.ofNat 64 (4096 + 4 * 258) := by
              dsimp only [c4, execInstrBr]; rw [hc3_reg .x6, hc3_reg .x11, hbr1, ite_eq_right Bool.false_ne_true]; dsimp only [MachineState.setPC]
              exact b_pc_adv c3 257 pc3
            let c5 := execInstrBr c4 (.BNE .x6 .x11 84)
            have r05 : GuardedRunsLe regions image j4 c5 6 6 :=
              (r04.thenDo (GuardedRunsLe.of_exact (b_pure (regions := regions) c4 258 _ (by decide) pc4 dec_258))).mono le_rfl (by simp only [instructionCycles]; omega)
            have hc5_reg : ∀ r, c5.getReg r = j4.getReg r := fun r => gr_bne.trans (hc4_reg r)
            have hc5_mem : c5.mem = j4.mem := mem_bne.trans hc4_mem
            by_cases h1ne : t1 ≠ a1
            · have hbn1 : (t1 != a1) = true := bne_iff_ne.mpr h1ne
              have pc5 : c5.pc = BitVec.ofNat 64 (4096 + 4 * 279) := by
                dsimp only [c5, execInstrBr]; rw [hc4_reg .x6, hc4_reg .x11, ite_eq_left hbn1]; dsimp only [MachineState.setPC]; rw [pc4]
                exact sr_done_pc_off 258 84 279 (by decide) (by decide)
              have hge : rhsVal ≤ lhsVal := by
                have hnot : ¬(toU256 t0 t1 t2 t3 < toU256 a0 a1 a2 a3) := fun hlt => by
                  have hb := hiff.mpr hlt
                  rw [hbr3, h3eq, beq_self_eq_true, hbr2, h2eq, beq_self_eq_true, hbr1, beq_eq_false_iff_ne.mpr h1ne] at hb
                  cases hb
                omega
              exact ⟨c5, r05.mono (by omega) (by omega), hc5_mem, hc5_reg, Or.inr ⟨hge, pc5⟩⟩
            · have h1eq : t1 = a1 := not_not.mp h1ne
              have hbe1 : (t1 != a1) = false := by rw [h1eq]; simp
              have pc5 : c5.pc = BitVec.ofNat 64 (4096 + 4 * 259) := by
                dsimp only [c5, execInstrBr]; rw [hc4_reg .x6, hc4_reg .x11, hbe1, ite_eq_right Bool.false_ne_true]; dsimp only [MachineState.setPC]
                exact b_pc_adv c4 258 pc4
              let c6 := execInstrBr c5 (.BLTU .x5 .x10 8)
              have r06 : GuardedRunsLe regions image j4 c6 7 7 :=
                (r05.thenDo (GuardedRunsLe.of_exact (b_pure (regions := regions) c5 259 _ (by decide) pc5 dec_259))).mono le_rfl (by simp only [instructionCycles]; omega)
              have hc6_reg : ∀ r, c6.getReg r = j4.getReg r := fun r => gr_bltu.trans (hc5_reg r)
              have hc6_mem : c6.mem = j4.mem := mem_bltu.trans hc5_mem
              by_cases h0lt : t0.toNat < a0.toNat
              · have hbr : t0.ult a0 = true := (hu_eq t0 a0).mpr h0lt
                have pc6 : c6.pc = BitVec.ofNat 64 (4096 + 4 * 261) := by
                  dsimp only [c6, execInstrBr]; rw [hc5_reg .x5, hc5_reg .x10, ite_eq_left hbr]; dsimp only [MachineState.setPC]; rw [pc5]
                  exact sr_done_pc_off 259 8 261 (by decide) (by decide)
                have hlt_u : toU256 t0 t1 t2 t3 < toU256 a0 a1 a2 a3 :=
                  hiff.mp (by rw [hbr3, h3eq, beq_self_eq_true, hbr2, h2eq, beq_self_eq_true, hbr1, h1eq, beq_self_eq_true, hbr]; simp only [Bool.true_and, Bool.false_or, Bool.true_or, Bool.or_true])
                exact ⟨c6, r06.mono (by omega) (by omega), hc6_mem, hc6_reg, Or.inl ⟨by omega, pc6⟩⟩
              · have hbr0 : t0.ult a0 = false := by cases h : t0.ult a0; rfl; exact absurd ((hu_eq t0 a0).mp h) h0lt
                have pc6 : c6.pc = BitVec.ofNat 64 (4096 + 4 * 260) := by
                  dsimp only [c6, execInstrBr]; rw [hc5_reg .x5, hc5_reg .x10, hbr0, ite_eq_right Bool.false_ne_true]; dsimp only [MachineState.setPC]
                  exact b_pc_adv c5 259 pc5
                let c7 := execInstrBr c6 (.JAL .x0 76)
                have r07 : GuardedRunsLe regions image j4 c7 8 8 :=
                  (r06.thenDo (GuardedRunsLe.of_exact (b_pure (regions := regions) c6 260 _ (by decide) pc6 dec_260))).mono le_rfl (by simp only [instructionCycles]; omega)
                have pc7 : c7.pc = BitVec.ofNat 64 (4096 + 4 * 279) := by
                  rw [pc_jal, pc6, show signExtend21 (76 : BitVec 21) = BitVec.ofNat 64 76 by decide, ← BitVec.ofNat_add]
                have hge : rhsVal ≤ lhsVal := by
                  have hnot : ¬(toU256 t0 t1 t2 t3 < toU256 a0 a1 a2 a3) := fun hlt => by
                    have hb := hiff.mpr hlt
                    rw [hbr3, h3eq, beq_self_eq_true, hbr2, h2eq, beq_self_eq_true, hbr1, h1eq, beq_self_eq_true, hbr0] at hb
                    cases hb
                  omega
                exact ⟨c7, r07.mono (by omega) (by omega), mem_jal.trans hc6_mem, fun r => gr_jal_x0.trans (hc6_reg r), Or.inr ⟨hge, pc7⟩⟩

private theorem sr_done_swap_mem {regions : MemoryRegions} {p k s_idx r : Nat}
    (z0 : State) (hs1 : 1 ≤ s_idx) (hsk : s_idx < k) (hrlt : r < k)
    (hperm : DimPerms p k regions) (hB_mem : BBase + 8 * (k * k) ≤ MEMORY_BYTES) (hB_mod : BBase % 8 = 0)
    (hs_idx_lt : k * s_idx + r < k * k) (hm_idx_lt : k * (s_idx - 1) + r < k * k)
    (pz0 : z0.pc = BitVec.ofNat 64 (4096 + 4 * 266))
    (h5 : z0.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx r))
    (h6 : z0.getReg .x6 = BitVec.ofNat 64 (bAddr k (s_idx - 1) r)) :
    ∃ z4 : State,
      GuardedRuns regions image z0 z4 4 4 ∧
      z4.pc = BitVec.ofNat 64 (4096 + 4 * 270) ∧
      (∀ a, a < 2 ^ 64 → rdW z4 a =
        if a = bAddr k (s_idx - 1) r then rdW z0 (bAddr k s_idx r)
        else if a = bAddr k s_idx r then rdW z0 (bAddr k (s_idx - 1) r)
        else rdW z0 a) ∧
      (∀ rg : Reg, rg ≠ .x28 → rg ≠ .x29 → z4.getReg rg = z0.getReg rg) := by
  let z1 := execInstrBr z0 (.LD .x28 .x5 0)
  let z2 := execInstrBr z1 (.LD .x29 .x6 0)
  let z3 := execInstrBr z2 (.SD .x5 .x29 0)
  let z4 := execInstrBr z3 (.SD .x6 .x28 0)
  have pz1 : z1.pc = _ := pc_ld.trans (b_pc_adv z0 266 pz0)
  have pz2 : z2.pc = _ := pc_ld.trans (b_pc_adv z1 267 pz1)
  have pz3 : z3.pc = _ := pc_sd.trans (b_pc_adv z2 268 pz2)
  have pz4 : z4.pc = _ := pc_sd.trans (b_pc_adv z3 269 pz3)
  have hz0 : signExtend12 (0 : BitVec 12) = 0#64 := by decide
  have ha_s : z0.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (bAddr k s_idx r) := by rw [h5, hz0]; simp
  have ha_m : z1.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k (s_idx - 1) r) := by rw [gr_ld_ne (by decide), h6, hz0]; simp
  have ha_s2 : z2.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (bAddr k s_idx r) := by rw [gr_ld_ne (by decide), gr_ld_ne (by decide), h5, hz0]; simp
  have ha_m2 : z3.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k (s_idx - 1) r) := by rw [gr_sd, gr_ld_ne (by decide), gr_ld_ne (by decide), h6, hz0]; simp
  have r0 := GuardedRuns.step_ld (regions := regions) (by decide) pz0 dec_266 ha_s (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_r s_idx hsk r hrlt)
  have r1 := GuardedRuns.step_ld (regions := regions) (by decide) pz1 dec_267 ha_m (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_r (s_idx - 1) (by omega) r hrlt)
  have r2 := GuardedRuns.step_sd (regions := regions) (by decide) pz2 dec_268 ha_s2 (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_w s_idx hsk r hrlt)
  have r3 := GuardedRuns.step_sd (regions := regions) (by decide) pz3 dec_269 ha_m2 (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_w (s_idx - 1) (by omega) r hrlt)
  have hmem : ∀ a, a < 2 ^ 64 → rdW z4 a =
      if a = bAddr k (s_idx - 1) r then rdW z0 (bAddr k s_idx r)
      else if a = bAddr k s_idx r then rdW z0 (bAddr k (s_idx - 1) r)
      else rdW z0 a := fun a ha => by
    have hv28 : z3.getReg .x28 = rdW z0 (bAddr k s_idx r) := by
      rw [gr_sd.trans (gr_ld_ne (by decide)), b_ld_val z0 .x28 .x5 0 (bAddr k s_idx r) ha_s (by decide)]
    have hv29 : z2.getReg .x29 = rdW z0 (bAddr k (s_idx - 1) r) := by
      rw [b_ld_val z1 .x29 .x6 0 (bAddr k (s_idx - 1) r) ha_m (by decide), rdW_mem_eq mem_ld]
    have hmem_eq : MEMORY_BYTES = 2 ^ 64 := rfl
    rw [rdW_exec_sd z3 .x6 .x28 0 (bAddr k (s_idx - 1) r) a ha_m2 (by unfold bAddr; omega) ha,
      rdW_exec_sd z2 .x5 .x29 0 (bAddr k s_idx r) a ha_s2 (by unfold bAddr; omega) ha,
      hv28, hv29, rdW_mem_eq (mem_ld.trans mem_ld)]
  refine ⟨z4, by simpa only [Nat.reduceAdd] using ((r0.thenDo r1).thenDo r2).thenDo r3, pz4, hmem, ?_⟩
  intro rg h28 h29
  exact gr_sd.trans (gr_sd.trans ((gr_ld_ne h29.symm).trans (gr_ld_ne h28.symm)))

private theorem sext13_7212 : signExtend13 (7212 : BitVec 13) = BitVec.ofNat 64 (2 ^ 64 - 980) := by
  apply BitVec.eq_of_toNat_eq
  unfold signExtend13
  have hm : (7212 : BitVec 13).msb = true := by rw [BitVec.msb_eq_toNat]; norm_num
  rw [BitVec.toNat_signExtend, hm, BitVec.toNat_ofNat]
  simp only [ite_true]
  norm_num

private theorem sext21_2096164 : signExtend21 (2096164 : BitVec 21) = BitVec.ofNat 64 (2 ^ 64 - 988) := by
  apply BitVec.eq_of_toNat_eq
  unfold signExtend21
  have hm : (2096164 : BitVec 21).msb = true := by rw [BitVec.msb_eq_toNat]; norm_num
  rw [BitVec.toNat_signExtend, hm, BitVec.toNat_ofNat]
  simp only [ite_true]
  norm_num

private theorem pc_bge_taken {s : State} {rs1 rs2 : Reg} {imm : BitVec 13}
    (h : ¬((s.getReg rs1).slt (s.getReg rs2) = true)) :
    (execInstrBr s (.BGE rs1 rs2 imm)).pc = s.pc + signExtend13 imm := by
  dsimp only [execInstrBr]; rw [ite_eq_left h]; rfl

private theorem pc_bge_not_taken {s : State} {rs1 rs2 : Reg} {imm : BitVec 13}
    (h : (s.getReg rs1).slt (s.getReg rs2) = true) :
    (execInstrBr s (.BGE rs1 rs2 imm)).pc = s.pc + 4 := by
  dsimp only [execInstrBr]; rw [ite_eq_right (by simp [h])]; rfl

private theorem step_addi_ex {regions : MemoryRegions} (s : State) (idx : Nat) (rd rs : Reg) (imm : BitVec 12)
    (hidx : idx < 2 ^ 40) (hrd : rd ≠ .x0) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs imm))) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = s.getReg rs + signExtend12 imm ∧
      (∀ r : Reg, rd ≠ r → s'.getReg r = s.getReg r) := by
  let s' := execInstrBr s (.ADDI rd rs imm)
  refine ⟨s', (GuardedRunsLe.of_exact (b_pure (regions := regions) s idx _ hidx hpc hdec)).mono le_rfl (by simp only [instructionCycles]; omega),
    pc_addi.trans (b_pc_adv s idx hpc), mem_addi, gr_addi_eq hrd, fun _ h => gr_addi_ne h⟩

private theorem sr_done_swap_fin {regions : MemoryRegions} {p k s_idx : Nat} {B B' : Fin k → Fin k → Int}
    (s u0 : State) (hk : 2 ≤ k ∧ k ≤ 4) (hs1 : 1 ≤ s_idx) (hsk : s_idx < k)
    (pu0 : u0.pc = BitVec.ofNat 64 (4096 + 4 * 274))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 s_idx)
    (hu0_reg : ∀ rg : Reg, rg = .x19 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → u0.getReg rg = s.getReg rg)
    (hu0_B : HasB u0 k B') :
    ∃ uf : State, GuardedRunsLe regions image u0 uf 5 5 ∧ uf.pc = BitVec.ofNat 64 (4096 + 4 * 31) ∧
      uf.getReg .x19 = BitVec.ofNat 64 (max 1 (s_idx - 1)) ∧
      (∀ rg : Reg, rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → uf.getReg rg = s.getReg rg) ∧
      HasB uf k B' := by
  let _ := B
  obtain ⟨u1, r274, pu1, hm1, hu1_19_raw, hu1_ne⟩ :=
    step_addi_ex (regions := regions) u0 274 .x19 .x19 4095 (by decide) (by decide) pu0 dec_274
  obtain ⟨u2, r275, pu2, hm2, hu2_5_raw, hu2_ne⟩ :=
    step_addi_ex (regions := regions) u1 275 .x5 .x0 1 (by decide) (by decide) pu1 dec_275
  have hu1_19 : u1.getReg .x19 = BitVec.ofNat 64 (s_idx - 1) := by
    rw [hu1_19_raw, (hu0_reg .x19 (Or.inl rfl)).trans hs3, bv64_sext_4095_l,
      show BitVec.ofInt 64 (-1) = BitVec.ofNat 64 (2 ^ 64 - 1) by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; norm_num,
      ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 1 := by
    rw [hu2_5_raw, show u1.getReg .x0 = 0#64 by simp [MachineState.getReg], bv64_sext_1_l]
    apply BitVec.eq_of_toNat_eq; simp
  have hu2_19 : u2.getReg .x19 = BitVec.ofNat 64 (s_idx - 1) := (hu2_ne .x19 (by decide)).trans hu1_19
  have hu2_reg : ∀ rg : Reg, rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → u2.getReg rg = s.getReg rg := fun rg hrg => by
    have h5 : .x5 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl <;> decide
    have h19 : .x19 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hu2_ne rg h5).trans ((hu1_ne rg h19).trans (hu0_reg rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl <;> simp)))
  have r276 := GuardedRunsLe.of_exact (b_pure (regions := regions) u2 276 _ (by decide) pu2 dec_276)
  have r03 : GuardedRunsLe regions image u0 (execInstrBr u2 (.BGE .x19 .x5 7212)) 3 3 :=
    ((r274.thenDo r275).thenDo r276).mono le_rfl (by simp only [instructionCycles]; omega)
  by_cases hge2 : 2 ≤ s_idx
  · have hbr : ¬((u2.getReg .x19).slt (u2.getReg .x5) = true) := by
      rw [hu2_19, hu2_5]
      simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
    have pu3 : (execInstrBr u2 (.BGE .x19 .x5 7212)).pc = BitVec.ofNat 64 (4096 + 4 * 31) := by
      rw [pc_bge_taken hbr, pu2, sext13_7212, ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; norm_num
    exact ⟨execInstrBr u2 (.BGE .x19 .x5 7212), r03.mono (by omega) (by omega), pu3,
      by rw [gr_bge, hu2_19, show max 1 (s_idx - 1) = s_idx - 1 by omega],
      fun rg hrg => gr_bge.trans (hu2_reg rg hrg),
      hu0_B.of_eq fun a _ _ => rdW_mem_eq (mem_bge.trans (hm2.trans hm1)) a⟩
  · have hs1_eq : s_idx = 1 := by omega
    have hbr : (u2.getReg .x19).slt (u2.getReg .x5) = true := by
      rw [hu2_19, hu2_5, hs1_eq]
      simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
    let u3 := execInstrBr u2 (.BGE .x19 .x5 7212)
    have pu3 : u3.pc = BitVec.ofNat 64 (4096 + 4 * 277) := by
      rw [pc_bge_not_taken hbr]; exact b_pc_adv u2 276 pu2
    obtain ⟨u4, r277, pu4, hm4, hu4_19, hu4_ne⟩ :=
      step_addi_ex (regions := regions) u3 277 .x19 .x0 1 (by decide) (by decide) pu3 dec_277
    have pu5 : (execInstrBr u4 (.JAL .x0 2096164)).pc = BitVec.ofNat 64 (4096 + 4 * 31) := by
      rw [pc_jal, pu4, sext21_2096164, ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; norm_num
    have r278 := GuardedRunsLe.of_exact (b_pure (regions := regions) u4 278 _ (by decide) pu4 dec_278)
    have r05 : GuardedRunsLe regions image u0 (execInstrBr u4 (.JAL .x0 2096164)) 5 5 :=
      ((r03.thenDo r277).thenDo r278).mono le_rfl (by simp only [instructionCycles]; omega)
    exact ⟨execInstrBr u4 (.JAL .x0 2096164), r05, pu5,
      by rw [gr_jal_ne (by decide), hu4_19, show u3.getReg .x0 = 0#64 by simp [MachineState.getReg], bv64_sext_1_l, hs1_eq]; apply BitVec.eq_of_toNat_eq; simp,
      fun rg hrg => by
        have h0 : .x0 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl <;> decide
        have h19 : .x19 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl <;> decide
        exact (gr_jal_ne h0).trans ((hu4_ne rg h19).trans (gr_bge.trans (hu2_reg rg hrg))),
      hu0_B.of_eq fun a _ _ => rdW_mem_eq (mem_jal.trans (hm4.trans (mem_bge.trans (hm2.trans hm1)))) a⟩

private theorem sr_done_swap_math {k s_idx swaps : Nat} {B0 B : Fin k → Fin k → Int}
    (hk : 2 ≤ k ∧ k ≤ 4) (hs1 : 1 ≤ s_idx) (hsk : s_idx < k)
    (hdetB : (Matrix.of B).det ≠ 0) (hdet_eq : (Matrix.of B).det ^ 2 = (Matrix.of B0).det ^ 2)
    (hpot_drop : 4 ^ swaps * lllPot B ≤ 3 ^ swaps * lllPot B0)
    (hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ))
    (hdiag : ∀ i : Fin k, gramMat B i i ≤ 2 ^ 37)
    (hred : ∀ i m : Nat, m < i → i ≤ s_idx → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1))
    (hlov : ∀ u : Nat, 1 ≤ u → u < s_idx →
      3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2))
    (hfail : 4 * (bD (gramMat B) (s_idx + 1) * bD (gramMat B) (s_idx - 1) + bLam (gramMat B) s_idx (s_idx - 1) ^ 2) <
      3 * bD (gramMat B) s_idx ^ 2) :
    let B' := rowSwap B ⟨s_idx - 1, by omega⟩ ⟨s_idx, hsk⟩
    (Matrix.of B').det ^ 2 = (Matrix.of B0).det ^ 2 ∧
    4 ^ (swaps + 1) * lllPot B' ≤ 3 ^ (swaps + 1) * lllPot B0 ∧
    (∀ l < k, gsNorm (gramMat B') l ≤ (2 ^ 36 : ℚ)) ∧
    (∀ i : Fin k, gramMat B' i i ≤ 2 ^ 37) ∧
    (∀ i m : Nat, m < i → i < max 1 (s_idx - 1) → |2 * bLam (gramMat B') i m| ≤ bD (gramMat B') (m + 1)) ∧
    (∀ u : Nat, 1 ≤ u → u < max 1 (s_idx - 1) →
      3 * bD (gramMat B') u ^ 2 ≤ 4 * (bD (gramMat B') (u + 1) * bD (gramMat B') (u - 1) + bLam (gramMat B') u (u - 1) ^ 2)) := by
  intro B'
  let G := gramMat B
  have hne : (⟨s_idx - 1, by omega⟩ : Fin k) ≠ ⟨s_idx, hsk⟩ := fun e => by simp [Fin.ext_iff] at e; omega
  have hpot' : 4 ^ (swaps + 1) * lllPot B' ≤ 3 ^ (swaps + 1) * lllPot B0 := by
    have hd := lllPot_rowSwap_drop B hdetB hk hs1 hsk hfail
    calc 4 ^ (swaps + 1) * lllPot B' = 4 ^ swaps * (4 * lllPot B') := by ring
      _ ≤ 4 ^ swaps * (3 * lllPot B) := Nat.mul_le_mul_left _ hd
      _ = 3 * (4 ^ swaps * lllPot B) := by ring
      _ ≤ 3 * (3 ^ swaps * lllPot B0) := Nat.mul_le_mul_left _ hpot_drop
      _ = 3 ^ (swaps + 1) * lllPot B0 := by ring
  have hdet' : (Matrix.of B').det ^ 2 = (Matrix.of B0).det ^ 2 := by
    rw [det_rowSwap B ⟨s_idx - 1, by omega⟩ ⟨s_idx, hsk⟩ hne, neg_sq]; exact hdet_eq
  have hgs' := rowSwap_gsNorm_le B hdetB ⟨by omega, hk.2⟩ hs1 hsk hgs hfail
  have hdiag' : ∀ i : Fin k, gramMat B' i i ≤ 2 ^ 37 := fun i => by
    by_cases h1 : i = ⟨s_idx - 1, by omega⟩
    · subst h1; simpa [B', gramMat, Matrix.of_apply, vdot, rowSwap] using hdiag ⟨s_idx, hsk⟩
    · by_cases h2 : i = ⟨s_idx, hsk⟩
      · subst h2; simpa [B', gramMat, Matrix.of_apply, vdot, rowSwap, hne.symm] using hdiag ⟨s_idx - 1, by omega⟩
      · simpa [B', gramMat, Matrix.of_apply, vdot, rowSwap, h1, h2] using hdiag i
  have hpre_G : ∀ a b : Fin k, a.val < s_idx - 1 → b.val < s_idx - 1 → gramMat B' a b = G a b := fun a b ha hb => by
    have h1 : a ≠ ⟨s_idx - 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
    have h2 : a ≠ ⟨s_idx, hsk⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
    have h3 : b ≠ ⟨s_idx - 1, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
    have h4 : b ≠ ⟨s_idx, hsk⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
    simp [B', G, gramMat, Matrix.of_apply, vdot, rowSwap, h1, h2, h3, h4]
  have hpre_lam : ∀ i m : Nat, m < i → i < max 1 (s_idx - 1) → bLam (gramMat B') i m = bLam G i m := fun i m hmi hi => by
    have his : i < s_idx - 1 := by omega
    have h0k : 0 < k := by omega
    have hm3 : m < 3 := by omega
    interval_cases m
    · simp only [bLam, bminor, show i < k by omega, h0k, and_self, dite_true]
      exact hpre_G ⟨i, by omega⟩ ⟨0, h0k⟩ his (Nat.lt_trans hmi his)
    · have h1k : 1 < k := by omega
      simp only [bLam, bminor, det2, show i < k by omega, h0k, h1k, and_self, dite_true,
        hpre_G ⟨0, h0k⟩ ⟨0, h0k⟩ (by omega) (by omega), hpre_G ⟨0, h0k⟩ ⟨1, h1k⟩ (by omega) (by omega),
        hpre_G ⟨i, by omega⟩ ⟨0, h0k⟩ his (by omega), hpre_G ⟨i, by omega⟩ ⟨1, h1k⟩ his (by omega)]
    · exfalso; omega
  have hred' : ∀ i m : Nat, m < i → i < max 1 (s_idx - 1) → |2 * bLam (gramMat B') i m| ≤ bD (gramMat B') (m + 1) := fun i m hmi hi => by
    have his : i < s_idx - 1 := by omega
    rw [hpre_lam i m hmi hi, bareiss_swap_d_other B hs1 hsk hk.2 (by omega) (by omega)]
    exact hred i m hmi (by omega)
  have hlov' : ∀ u : Nat, 1 ≤ u → u < max 1 (s_idx - 1) →
      3 * bD (gramMat B') u ^ 2 ≤ 4 * (bD (gramMat B') (u + 1) * bD (gramMat B') (u - 1) + bLam (gramMat B') u (u - 1) ^ 2) := fun u hu1 hus => by
    have hus' : u < s_idx - 1 := by omega
    rw [bareiss_swap_d_other B hs1 hsk hk.2 (by omega) (by omega),
      bareiss_swap_d_other B hs1 hsk hk.2 (by omega) (by omega),
      bareiss_swap_d_other B hs1 hsk hk.2 (by omega) (by omega),
      hpre_lam u (u - 1) (by omega) hus]
    exact hlov u hu1 (by omega)
  exact ⟨hdet', hpot', hgs', hdiag', hred', hlov'⟩

private theorem sr_done_swap {regions : MemoryRegions} {p k s_idx : Nat} {B : Fin k → Fin k → Int}
    (s stc : State) (hk : 2 ≤ k ∧ k ≤ 4) (hs1 : 1 ≤ s_idx) (hsk : s_idx < k)
    (hperm : DimPerms p k regions) (hB_mem : BBase + 8 * (k * k) ≤ MEMORY_BYTES) (hB_mod : BBase % 8 = 0)
    (pstc : stc.pc = BitVec.ofNat 64 (4096 + 4 * 261))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 s_idx)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hstc_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → stc.getReg r = s.getReg r)
    (hstc_B : HasB stc k B) :
    let B' := rowSwap B ⟨s_idx - 1, by omega⟩ ⟨s_idx, hsk⟩
    ∃ uf : State,
      GuardedRunsLe regions image stc uf 46 47 ∧
      uf.pc = BitVec.ofNat 64 (4096 + 4 * 31) ∧
      uf.getReg .x19 = BitVec.ofNat 64 (max 1 (s_idx - 1)) ∧
      (∀ rg : Reg, rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → uf.getReg rg = s.getReg rg) ∧
      HasB uf k B' := by
  intro B'
  let w1 := execInstrBr stc (.MUL .x5 .x19 .x23)
  let w2 := execInstrBr w1 (.ADD .x5 .x24 .x5)
  let w3 := execInstrBr w2 (.SUB .x6 .x5 .x23)
  let w4 := execInstrBr w3 (.ADDI .x7 .x0 0)
  have pw1 : w1.pc = _ := pc_mul.trans (b_pc_adv stc 261 pstc); have pw2 : w2.pc = _ := pc_add.trans (b_pc_adv w1 262 pw1); have pw3 : w3.pc = _ := pc_sub.trans (b_pc_adv w2 263 pw2); have pw4 : w4.pc = _ := pc_addi.trans (b_pc_adv w3 264 pw3)
  have r_spre := (((b_pure (regions := regions) stc 261 _ (by decide) pstc dec_261).thenDo
    (b_pure (regions := regions) w1 262 _ (by decide) pw1 dec_262)).thenDo
    (b_pure (regions := regions) w2 263 _ (by decide) pw2 dec_263)).thenDo
    (b_pure (regions := regions) w3 264 _ (by decide) pw3 dec_264)
  have hw2_5 : w2.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx 0) := by
    have hw1_5 : w1.getReg .x5 = BitVec.ofNat 64 (s_idx * (8 * k)) := by
      rw [gr_mul_eq (by decide), (hstc_keep .x19 (by simp)).trans hs3, (hstc_keep .x23 (by simp)).trans hs7, bv64_mul_nat]
    rw [gr_add_eq (by decide), (gr_mul_ne (by decide)).trans ((hstc_keep .x24 (by simp)).trans hs8), hw1_5, bv64_add_nat]
    unfold bAddr; congr 1
    calc BBase + s_idx * (8 * k) = BBase + 8 * (k * s_idx) := by rw [← Nat.mul_assoc, Nat.mul_comm s_idx 8, Nat.mul_assoc, Nat.mul_comm s_idx k]
      _ = BBase + 8 * (k * s_idx + 0) := by rw [Nat.add_zero]
  have hw4_5 : w4.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx 0) := (gr_addi_ne (by decide)).trans ((gr_sub_ne (by decide)).trans hw2_5)
  have hw4_6 : w4.getReg .x6 = BitVec.ofNat 64 (bAddr k (s_idx - 1) 0) := by
    rw [gr_addi_ne (by decide), gr_sub_eq (by decide), hw2_5, (gr_add_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ((hstc_keep .x23 (by simp)).trans hs7))]
    apply BitVec.eq_of_toNat_eq; simp [bAddr]
    have : k * (s_idx - 1) + k = k * s_idx := by
      rw [show k * (s_idx - 1) + k = k * ((s_idx - 1) + 1) from (Nat.mul_succ k (s_idx - 1)).symm, Nat.sub_add_cancel hs1]
    omega
  have hw4_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → w4.getReg r = s.getReg r := fun r hr => by
    have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h6 : .x6 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h7 : .x7 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (gr_addi_ne h7).trans ((gr_sub_ne h6).trans ((gr_add_ne h5).trans ((gr_mul_ne h5).trans (hstc_keep r hr))))
  have hrc_lt : ∀ a b : Nat, a < k → b < k → k * a + b < k * k := fun a b ha hb => by
    have h1 : k * a + b < k * (a + 1) := by rw [Nat.mul_succ]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k ha)
  have hrc_inj : ∀ a b c d : Nat, a < k → b < k → c < k → d < k → k * a + b = k * c + d → a = c ∧ b = d := fun a b c d ha hb hc hd heq => by
    have hdb : b / k = 0 := Nat.div_eq_of_lt hb
    have hdd : d / k = 0 := Nat.div_eq_of_lt hd
    have hkpos : 0 < k := by omega
    have hdiv := congrArg (· / k) heq
    rw [Nat.mul_add_div hkpos, Nat.mul_add_div hkpos, hdb, hdd, Nat.add_zero, Nat.add_zero] at hdiv
    exact ⟨hdiv, by rw [hdiv] at heq; omega⟩
  -- `swap_loop` (`265..273`)
  have hswloop : ∀ (rem r : Nat) (wst : State),
      k - r = rem → r ≤ k →
      wst.pc = BitVec.ofNat 64 (4096 + 4 * 265) →
      wst.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx r) →
      wst.getReg .x6 = BitVec.ofNat 64 (bAddr k (s_idx - 1) r) →
      wst.getReg .x7 = BitVec.ofNat 64 r →
      wst.getReg .x26 = BitVec.ofNat 64 k →
      (∀ row col : Fin k, (rdW wst (bAddr k row.val col.val)).toInt =
        if col.val < r then B' row col else B row col) →
      (∀ rg : Reg, rg = .x19 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → wst.getReg rg = s.getReg rg) →
      ∃ wst', GuardedRunsLe regions image wst wst' (rem * 9 + 1) (rem * 9 + 1) ∧
        wst'.pc = BitVec.ofNat 64 (4096 + 4 * 274) ∧
        HasB wst' k B' ∧
        (∀ rg : Reg, rg = .x19 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → wst'.getReg rg = s.getReg rg) := by
    intro rem; induction rem with
    | zero =>
      intro r wst hrem hrk wpc w5 w6 w7 w26 wB wreg
      have hr_eq : r = k := by omega
      let wst1 := execInstrBr wst (.BGE .x7 .x26 36)
      have hge : ¬((wst.getReg .x7).toInt < (wst.getReg .x26).toInt) := by
        rw [w7, w26, hr_eq]; simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
      have wp1 : wst1.pc = BitVec.ofNat 64 (4096 + 4 * 274) := by
        dsimp [wst1, execInstrBr]
        rw [ite_eq_left (by simp only [BitVec.slt, decide_eq_false hge, Bool.false_eq_true, not_false_eq_true])]
        dsimp only [MachineState.setPC]
        rw [wpc, show signExtend13 (36#13) = BitVec.ofNat 64 36 by apply BitVec.eq_of_toNat_eq; decide, ← BitVec.ofNat_add]
      exact ⟨wst1, (GuardedRunsLe.of_exact (b_pure (regions := regions) wst 265 _ (by decide) wpc dec_265)).mono
        (by omega) (by simp only [instructionCycles]; omega), wp1,
        fun row col => by rw [rdW_mem_eq mem_bge]; have h := wB row col; rw [hr_eq, if_pos col.isLt] at h; exact h,
        fun rg hrg => gr_bge.trans (wreg rg hrg)⟩
    | succ mr ihr =>
      intro r wst hrem hrk wpc w5 w6 w7 w26 wB wreg
      have hrlt : r < k := by omega
      let z0 := execInstrBr wst (.BGE .x7 .x26 36)
      have hslt : (wst.getReg .x7).slt (wst.getReg .x26) = true := by
        rw [w7, w26]; simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        have hk4 : k ≤ 4 := hk.2; omega
      have pz0 : z0.pc = BitVec.ofNat 64 (4096 + 4 * 266) := by
        dsimp [z0, execInstrBr]; rw [hslt]; exact b_pc_adv wst 265 wpc
      have hs_idx_lt : k * s_idx + r < k * k := hrc_lt s_idx r hsk hrlt
      have hm_idx_lt : k * (s_idx - 1) + r < k * k := hrc_lt (s_idx - 1) r (by omega) hrlt
      obtain ⟨z4, r_mem, pz4, hz4_mem, hz4_reg⟩ :=
        sr_done_swap_mem z0 hs1 hsk hrlt hperm hB_mem hB_mod hs_idx_lt hm_idx_lt pz0 (gr_bge.trans w5) (gr_bge.trans w6)
      let z5 := execInstrBr z4 (.ADDI .x5 .x5 8)
      let z6 := execInstrBr z5 (.ADDI .x6 .x6 8)
      let z7 := execInstrBr z6 (.ADDI .x7 .x7 1)
      let z8 := execInstrBr z7 (.JAL .x0 2097120)
      have pz5 : z5.pc = _ := pc_addi.trans (b_pc_adv z4 270 pz4); have pz6 : z6.pc = _ := pc_addi.trans (b_pc_adv z5 271 pz5); have pz7 : z7.pc = _ := pc_addi.trans (b_pc_adv z6 272 pz6)
      have pz8 : z8.pc = BitVec.ofNat 64 (4096 + 4 * 265) := by
        have hz7pc : z7.pc = BitVec.ofNat 64 (4096 + 4 * 273) := pz7
        rw [pc_jal, hz7pc, show signExtend21 (2097120 : BitVec 21) = BitVec.ofInt 64 (-32) by decide]; decide
      have r_pre := GuardedRunsLe.of_exact (b_pure (regions := regions) wst 265 _ (by decide) wpc dec_265)
      have r_post := GuardedRunsLe.of_exact ((((b_pure (regions := regions) z4 270 _ (by decide) pz4 dec_270).thenDo
        (b_pure (regions := regions) z5 271 _ (by decide) pz5 dec_271)).thenDo
        (b_pure (regions := regions) z6 272 _ (by decide) pz6 dec_272)).thenDo
        (b_pure (regions := regions) z7 273 _ (by decide) pz7 dec_273))
      have r_swi : GuardedRunsLe regions image wst z8 9 9 :=
        ((r_pre.thenDo (GuardedRunsLe.of_exact r_mem)).thenDo r_post).mono le_rfl (by simp only [instructionCycles]; omega)
      have hz8_mem : ∀ a, a < 2 ^ 64 → rdW z8 a =
          if a = bAddr k (s_idx - 1) r then rdW wst (bAddr k s_idx r)
          else if a = bAddr k s_idx r then rdW wst (bAddr k (s_idx - 1) r)
          else rdW wst a := fun a ha => by
        have hm8 : z8.mem = z4.mem := mem_jal.trans (mem_addi.trans (mem_addi.trans mem_addi))
        rw [rdW_mem_eq hm8, hz4_mem a ha, rdW_mem_eq mem_bge, rdW_mem_eq mem_bge, rdW_mem_eq mem_bge]
      have hz4_5 : z4.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx r) := (hz4_reg .x5 (by decide) (by decide)).trans (gr_bge.trans w5)
      have hz5_6 : z5.getReg .x6 = BitVec.ofNat 64 (bAddr k (s_idx - 1) r) := (gr_addi_ne (by decide)).trans ((hz4_reg .x6 (by decide) (by decide)).trans (gr_bge.trans w6))
      have hz6_7 : z6.getReg .x7 = BitVec.ofNat 64 r := (gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((hz4_reg .x7 (by decide) (by decide)).trans (gr_bge.trans w7)))
      have hz8_5 : z8.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx (r + 1)) := by
        rw [gr_jal_ne (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide), gr_addi_eq (by decide), hz4_5,
          show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add_nat]
        unfold bAddr; congr 1
      have hz8_6 : z8.getReg .x6 = BitVec.ofNat 64 (bAddr k (s_idx - 1) (r + 1)) := by
        rw [gr_jal_ne (by decide), gr_addi_ne (by decide), gr_addi_eq (by decide), hz5_6,
          show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add_nat]
        unfold bAddr; congr 1
      have hz8_7 : z8.getReg .x7 = BitVec.ofNat 64 (r + 1) := by
        rw [gr_jal_ne (by decide), gr_addi_eq (by decide), hz6_7, bv64_sext_1_l]
        exact (BitVec.ofNat_add r 1).symm
      have hz8_reg : ∀ rg : Reg, rg = .x19 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → z8.getReg rg = s.getReg rg := fun rg hrg => by
        have h0 : .x0 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h5 : .x5 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h6 : .x6 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h7 : .x7 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h28 : rg ≠ .x28 := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h29 : rg ≠ .x29 := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (gr_jal_ne h0).trans ((gr_addi_ne h7).trans ((gr_addi_ne h6).trans ((gr_addi_ne h5).trans
          ((hz4_reg rg h28 h29).trans (gr_bge.trans (wreg rg hrg))))))
      obtain ⟨wst', r_rest, pwst', hBf, hregf⟩ :=
        ihr (r + 1) z8 (by omega) (by omega) pz8 hz8_5 hz8_6 hz8_7 ((hz8_reg .x26 (by simp)).trans hs10)
          (fun row col => by
            have hk_sq : k * k ≤ 16 := Nat.mul_le_mul hk.2 hk.2
            have hidx_rc : k * row.val + col.val < k * k := hrc_lt row.val col.val row.isLt col.isLt
            rw [hz8_mem (bAddr k row.val col.val) (by unfold bAddr BBase DIMENSION_INPUT_BASE; omega)]
            by_cases h1 : row.val = s_idx - 1 ∧ col.val = r
            · have ha1 : bAddr k row.val col.val = bAddr k (s_idx - 1) r := by rw [h1.1, h1.2]
              rw [ite_eq_left ha1, wB ⟨s_idx, hsk⟩ ⟨r, hrlt⟩, ite_eq_right (lt_irrefl r), ite_eq_left (by omega)]
              have hr1 : row = ⟨s_idx - 1, by omega⟩ := Fin.ext h1.1; have hc1 : col = ⟨r, hrlt⟩ := Fin.ext h1.2
              simp only [hr1, hc1, B', rowSwap, ite_true]
            · have hne1 : bAddr k row.val col.val ≠ bAddr k (s_idx - 1) r := by
                unfold bAddr; intro h
                exact h1 (hrc_inj row.val col.val (s_idx - 1) r row.isLt col.isLt (by omega) hrlt (by omega))
              rw [ite_eq_right hne1]
              by_cases h2 : row.val = s_idx ∧ col.val = r
              · have ha2 : bAddr k row.val col.val = bAddr k s_idx r := by rw [h2.1, h2.2]
                rw [ite_eq_left ha2, wB ⟨s_idx - 1, by omega⟩ ⟨r, hrlt⟩, ite_eq_right (lt_irrefl r), ite_eq_left (by omega)]
                have hr2 : row = ⟨s_idx, hsk⟩ := Fin.ext h2.1; have hc2 : col = ⟨r, hrlt⟩ := Fin.ext h2.2
                simp only [hr2, hc2, B', rowSwap,
                  show (⟨s_idx, hsk⟩ : Fin k) ≠ ⟨s_idx - 1, by omega⟩ by intro e; simp [Fin.ext_iff] at e; omega,
                  ite_false, ite_true]
              · have hne2 : bAddr k row.val col.val ≠ bAddr k s_idx r := by
                  unfold bAddr; intro h
                  exact h2 (hrc_inj row.val col.val s_idx r row.isLt col.isLt hsk hrlt (by omega))
                rw [if_neg hne2, wB row col]
                by_cases hlt : col.val < r
                · simp [hlt, show col.val < r + 1 by omega]
                · by_cases hec : col.val = r
                  · have hnr1 : row ≠ ⟨s_idx - 1, by omega⟩ := fun e => h1 ⟨congrArg Fin.val e, hec⟩
                    have hnr2 : row ≠ ⟨s_idx, hsk⟩ := fun e => h2 ⟨congrArg Fin.val e, hec⟩
                    simp [hlt, show col.val < r + 1 by omega, B', rowSwap, hnr1, hnr2]
                  · simp [hlt, show ¬(col.val < r + 1) by omega])
          hz8_reg
      exact ⟨wst', (r_swi.thenDo r_rest).mono (by omega) (by omega), pwst', hBf, hregf⟩
  obtain ⟨u0, r_swl, pu0, hu0_B, hu0_reg⟩ :=
    hswloop k 0 w4 (by omega) (by omega) pw4 hw4_5 hw4_6
      (by rw [gr_addi_eq (by decide), show w3.getReg .x0 = 0#64 by simp [MachineState.getReg],
        show signExtend12 (0 : BitVec 12) = 0#64 by decide]; decide)
      ((hw4_keep .x26 (by simp)).trans hs10)
      (fun row col => by
        have hm : w4.mem = stc.mem := mem_addi.trans (mem_sub.trans (mem_add.trans mem_mul))
        rw [rdW_mem_eq hm]; simp [hstc_B row col])
      hw4_keep
  obtain ⟨uf, r_fin, puf, huf19, huf_reg, huf_B⟩ :=
    sr_done_swap_fin (p := p) (B := B) (B' := B') s u0 hk hs1 hsk pu0 hs3 hu0_reg hu0_B
  have r_spre_le : GuardedRunsLe regions image stc w4 4 5 :=
    (GuardedRunsLe.of_exact r_spre).mono le_rfl (by simp only [instructionCycles]; omega)
  exact ⟨uf, ((r_spre_le.thenDo r_swl).thenDo r_fin).mono (by omega) (by omega), puf, huf19, huf_reg, huf_B⟩

theorem run_sr_done {regions : MemoryRegions} {p k sb s_idx swaps : Nat} {B0 B : Fin k → Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hs1 : 1 ≤ s_idx) (hsk : s_idx < k) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 165))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 s_idx)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hB : HasB s k B) (hD : HasD s sb k (gramMat B)) (hL : HasLamUpTo s sb s_idx (gramMat B))
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hlat : SameRowLat B0 B) (hdet_eq : (Matrix.of B).det ^ 2 = (Matrix.of B0).det ^ 2)
    (hpot_drop : 4 ^ swaps * lllPot B ≤ 3 ^ swaps * lllPot B0)
    (hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ))
    (hdiag : ∀ i : Fin k, gramMat B i i ≤ 2 ^ 37)
    (hred : ∀ i m : Nat, m < i → i ≤ s_idx → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1))
    (hlov : ∀ u : Nat, 1 ≤ u → u < s_idx →
      3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2)) :
    ∃ (B' : Fin k → Fin k → Int) (s_next swaps_next : Nat) (s' : State),
      GuardedRunsLe regions image s s' 1000 1000 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 31) ∧
      1 ≤ s_next ∧ s_next ≤ k ∧
      swaps ≤ swaps_next ∧ 2 * swaps + s_idx + 1 ≤ 2 * swaps_next + s_next ∧
      (swaps_next = swaps → s_next = s_idx + 1) ∧
      (swaps_next = swaps + 1 → s_next = max 1 (s_idx - 1)) ∧
      s'.getReg .x19 = BitVec.ofNat 64 s_next ∧
      s'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
      s'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      s'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
      s'.getReg .x26 = BitVec.ofNat 64 k ∧
      s'.getReg .x27 = BitVec.ofNat 64 sb ∧
      HasB s' k B' ∧ SameRowLat B0 B' ∧ (Matrix.of B').det ^ 2 = (Matrix.of B0).det ^ 2 ∧
      4 ^ swaps_next * lllPot B' ≤ 3 ^ swaps_next * lllPot B0 ∧
      (∀ l < k, gsNorm (gramMat B') l ≤ (2 ^ 36 : ℚ)) ∧
      (∀ i : Fin k, gramMat B' i i ≤ 2 ^ 37) ∧
      (∀ i m : Nat, m < i → i < s_next → |2 * bLam (gramMat B') i m| ≤ bD (gramMat B') (m + 1)) ∧
      (∀ u : Nat, 1 ≤ u → u < s_next →
        3 * bD (gramMat B') u ^ 2 ≤ 4 * (bD (gramMat B') (u + 1) * bD (gramMat B') (u - 1) + bLam (gramMat B') u (u - 1) ^ 2)) := by
  let G := gramMat B
  have hsbl := hsb.hi; have hsba := hsb.align; have hsbb := hsb.sb_eq
  have hsbl' : sb + 640 < 2 ^ 64 := by unfold SCRATCH_BYTES at hsbl; omega
  have hB_lo : BBase + 8 * (k * k) ≤ sb := by
    have := hsb.lo; unfold outAddr outBase riscvDimensionOutputBase inputBytes at this
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    rw [iw] at this; unfold BBase; omega
  have hB_mem : BBase + 8 * (k * k) ≤ MEMORY_BYTES := by
    have hk_sq : k * k ≤ 16 := Nat.mul_le_mul hk.2 hk.2
    unfold BBase DIMENSION_INPUT_BASE MEMORY_BYTES; omega
  have hB_mod : BBase % 8 = 0 := by unfold BBase DIMENSION_INPUT_BASE; decide
  have hdetB : (Matrix.of B).det ≠ 0 := fun hz => by rw [hz] at hdet_eq; norm_num at hdet_eq; exact hdet0 (sq_eq_zero_iff.mp hdet_eq.symm)
  have hpos : ∀ m ≤ k, 0 < bD G m := fun m hm => bD_pos B hdetB ⟨by omega, hk.2⟩ hm
  have hDbd : ∀ m ≤ k, bD G m ≤ 2 ^ (36 * m) := fun m hm => bD_le_pow G hpos hgs hm
  have hDs : 0 < bD G s_idx ∧ bD G s_idx ≤ 2 ^ 108 := ⟨hpos s_idx (by omega), (hDbd s_idx (by omega)).trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩
  have hprod_d : 0 ≤ bD G (s_idx + 1) * bD G (s_idx - 1) ∧ bD G (s_idx + 1) * bD G (s_idx - 1) ≤ 2 ^ 216 := by
    refine ⟨mul_nonneg (hpos (s_idx + 1) (by omega)).le (hpos (s_idx - 1) (by omega)).le, ?_⟩
    have h1 := hDbd (s_idx + 1) (by omega)
    have h2 := hDbd (s_idx - 1) (by omega)
    calc bD G (s_idx + 1) * bD G (s_idx - 1) ≤ 2 ^ (36 * (s_idx + 1)) * 2 ^ (36 * (s_idx - 1)) :=
          mul_le_mul h1 h2 (hpos (s_idx - 1) (by omega)).le (by positivity)
      _ = 2 ^ (72 * s_idx) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ 216 := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hlam_bd : |bLam G s_idx (s_idx - 1)| ≤ 2 ^ 107 := by
    have hr := hred s_idx (s_idx - 1) (by omega) le_rfl
    rw [show s_idx - 1 + 1 = s_idx by omega] at hr
    change |2 * bLam G s_idx (s_idx - 1)| ≤ bD G s_idx at hr
    have := abs_le.mp hr; rw [abs_le]; omega
  have hlam_sq : 0 ≤ bLam G s_idx (s_idx - 1) ^ 2 ∧ bLam G s_idx (s_idx - 1) ^ 2 ≤ 2 ^ 214 := by
    refine ⟨sq_nonneg _, ?_⟩; have := abs_le.mp hlam_bd; nlinarith
  set lhsVal : Int := 4 * (bD G (s_idx + 1) * bD G (s_idx - 1) + bLam G s_idx (s_idx - 1) ^ 2)
  set rhsVal : Int := 3 * bD G s_idx ^ 2
  have hlhs_bd : 0 ≤ lhsVal ∧ lhsVal < 2 ^ 219 := by omega
  have hrhs_bd : 0 ≤ rhsVal ∧ rhsVal < 2 ^ 218 := by
    refine ⟨by nlinarith, ?_⟩; nlinarith
  obtain ⟨f11, r_lhs, pf11, hf11_lhs, hf11_mem_out, hf11_keep⟩ :=
    sr_done_lhs s hk hs1 hsk hsb hperm hpc hs3 hs7 hs8 hs9 hs10 hs11 hD hL hdetB hgs hred
  have hrf11 : ∀ r : Reg, f11.getReg r = f11.getReg r := fun _ => rfl
  have hf10_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → f11.getReg r = s.getReg r := hf11_keep
  -- 233..248: load D[s], square it, multiply by 3
  let g1 := execInstrBr f11 (.SLLI .x5 .x19 5)
  let g2 := execInstrBr g1 (.ADD .x5 .x27 .x5)
  have pg1 : g1.pc = _ := pc_slli.trans (b_pc_adv f11 233 pf11); have pg2 : g2.pc = _ := pc_add.trans (b_pc_adv g1 234 pg1)
  have hg2_5 : g2.getReg .x5 = BitVec.ofNat 64 (sb + 32 * s_idx) := by
    have hg1_5 : g1.getReg .x5 = BitVec.ofNat 64 (s_idx * 32) := by
      rw [gr_slli_eq (by decide), (hrf11 .x19).trans ((hf10_keep .x19 (by simp)).trans hs3)]
      change BitVec.ofNat 64 s_idx <<< 5 = _; rw [bv64_slli s_idx 5 (by decide)]; rfl
    rw [gr_add_eq (by decide), (gr_slli_ne (by decide)).trans ((hrf11 .x27).trans ((hf10_keep .x27 (by simp)).trans hs11)),
      hg1_5, bv64_add_nat]
    congr 1; omega
  obtain ⟨g3, r_ldDs, pg3, hmg3, hg3_10, hg3_11, hg3_12, hg3_13, hrg3⟩ :=
    run_ld256_a hsb hperm (idx := 235) (rs1 := .x5) (base := 128) (soff := 32 * s_idx)
      (by decide) pg2 hg2_5 (by unfold SCRATCH_BYTES; omega) (by omega) (by decide)
      rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) dec_235 dec_236 dec_237 dec_238
  let g4 := execInstrBr g3 (.ADDI .x14 .x10 0)
  let g5 := execInstrBr g4 (.ADDI .x15 .x11 0)
  let g6 := execInstrBr g5 (.ADDI .x16 .x12 0)
  let g7 := execInstrBr g6 (.ADDI .x17 .x13 0)
  let g8 := execInstrBr g7 (.JAL .x1 1652)
  have pg4 : g4.pc = _ := pc_addi.trans (b_pc_adv g3 239 pg3); have pg5 : g5.pc = _ := pc_addi.trans (b_pc_adv g4 240 pg4); have pg6 : g6.pc = _ := pc_addi.trans (b_pc_adv g5 241 pg5); have pg7 : g7.pc = _ := pc_addi.trans (b_pc_adv g6 242 pg6)
  have pg8 : g8.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
    have hg7pc : g7.pc = BitVec.ofNat 64 (4096 + 4 * 243) := pg7
    rw [pc_jal, hg7pc, show signExtend21 (1652 : BitVec 21) = BitVec.ofNat 64 1652 by decide, ← BitVec.ofNat_add]
  have hrg8 : g8.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 244) := by
    rw [gr_jal_eq (by decide)]; exact b_pc_adv g7 243 pg7
  obtain ⟨g9, r_m4, pg9, hmg9, hg9_u, hrg9⟩ := run_mul256 (regions := regions) g8 pg8
  have pg9' : g9.pc = BitVec.ofNat 64 (4096 + 4 * 244) := by rw [pg9, hrg8]; exact even_pc_mask (by omega) (by omega)
  have hmem_g2 : g2.mem = f11.mem := mem_add.trans mem_slli
  have hg8_a : toI256 (g8.getReg .x10) (g8.getReg .x11) (g8.getReg .x12) (g8.getReg .x13) = bD G s_idx := by
    have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → g8.getReg r = g3.getReg r := fun r hr => by
      have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (gr_jal_ne h1).trans ((gr_addi_ne h17).trans ((gr_addi_ne h16).trans ((gr_addi_ne h15).trans (gr_addi_ne h14))))
    rw [hkeep .x10 (by simp), hkeep .x11 (by simp), hkeep .x12 (by simp), hkeep .x13 (by simp), hg3_10, hg3_11, hg3_12, hg3_13]
    have hread1 := readI256_eq_of_words
      (rdW_mem_eq hmem_g2 (dAddr sb s_idx 0))
      (rdW_mem_eq hmem_g2 (dAddr sb s_idx 0 + 8))
      (rdW_mem_eq hmem_g2 (dAddr sb s_idx 0 + 16))
      (rdW_mem_eq hmem_g2 (dAddr sb s_idx 0 + 24))
    have hread2 := readI256_eq_of_words
      (hf11_mem_out (dAddr sb s_idx 0) (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega)))
      (hf11_mem_out (dAddr sb s_idx 0 + 8) (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega)))
      (hf11_mem_out (dAddr sb s_idx 0 + 16) (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega)))
      (hf11_mem_out (dAddr sb s_idx 0 + 24) (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega)))
    have haddr : sb + 32 * s_idx + 128 = dAddr sb s_idx 0 := by unfold dAddr; omega
    rw [haddr]
    exact hread1.trans (hread2.trans (hD s_idx (by omega)))
  have hg8_b : toI256 (g8.getReg .x14) (g8.getReg .x15) (g8.getReg .x16) (g8.getReg .x17) = bD G s_idx := by
    have hz : signExtend12 (0 : BitVec 12) = 0#64 := by decide
    have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → g8.getReg r = g3.getReg r := fun r hr => by
      have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (gr_jal_ne h1).trans ((gr_addi_ne h17).trans ((gr_addi_ne h16).trans ((gr_addi_ne h15).trans (gr_addi_ne h14))))
    have hv14 : g8.getReg .x14 = g8.getReg .x10 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide))))), hz, BitVec.add_zero, hkeep .x10 (by simp)]
    have hv15 : g8.getReg .x15 = g8.getReg .x11 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide)))), hz, BitVec.add_zero, gr_addi_ne (by decide), hkeep .x11 (by simp)]
    have hv16 : g8.getReg .x16 = g8.getReg .x12 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide))), hz, BitVec.add_zero, gr_addi_ne (by decide), gr_addi_ne (by decide), hkeep .x12 (by simp)]
    have hv17 : g8.getReg .x17 = g8.getReg .x13 := by
      rw [(gr_jal_ne (by decide)).trans (gr_addi_eq (by decide)), hz, BitVec.add_zero, gr_addi_ne (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide), hkeep .x13 (by simp)]
    rw [hv14, hv15, hv16, hv17]; exact hg8_a
  have hg9_sq : toI256 (g9.getReg .x10) (g9.getReg .x11) (g9.getReg .x12) (g9.getReg .x13) = bD G s_idx ^ 2 := by
    have hbd_sq : |bD G s_idx * bD G s_idx| < HALF256 := by
      rw [← sq, abs_of_nonneg (sq_nonneg _)]
      have hsq : bD G s_idx ^ 2 ≤ (2 ^ 108 : Int) ^ 2 := by nlinarith [hDs.1, hDs.2]
      have hcap : (2 ^ 108 : Int) ^ 2 < HALF256 := by unfold HALF256; norm_num
      linarith
    have h := toI256_mul_of_bounds hg9_u (by rw [hg8_a, hg8_b]; exact hbd_sq)
    rw [hg8_a, hg8_b] at h; simpa [sq] using h
  let h1 := execInstrBr g9 (.ADDI .x14 .x0 3)
  let h2 := execInstrBr h1 (.ADDI .x15 .x0 0)
  let h3 := execInstrBr h2 (.ADDI .x16 .x0 0)
  let h4 := execInstrBr h3 (.ADDI .x17 .x0 0)
  let h5 := execInstrBr h4 (.JAL .x1 1632)
  have ph1 : h1.pc = _ := pc_addi.trans (b_pc_adv g9 244 pg9'); have ph2 : h2.pc = _ := pc_addi.trans (b_pc_adv h1 245 ph1); have ph3 : h3.pc = _ := pc_addi.trans (b_pc_adv h2 246 ph2); have ph4 : h4.pc = _ := pc_addi.trans (b_pc_adv h3 247 ph3)
  have ph5 : h5.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
    have hh4pc : h4.pc = BitVec.ofNat 64 (4096 + 4 * 248) := ph4
    rw [pc_jal, hh4pc, show signExtend21 (1632 : BitVec 21) = BitVec.ofNat 64 1632 by decide, ← BitVec.ofNat_add]
  have hrh5 : h5.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 249) := by
    rw [gr_jal_eq (by decide)]; exact b_pc_adv h4 248 ph4
  obtain ⟨h6, r_m5, ph6, hmh6, hh6_u, hrh6⟩ := run_mul256 (regions := regions) h5 ph5
  have ph6' : h6.pc = BitVec.ofNat 64 (4096 + 4 * 249) := by rw [ph6, hrh5]; exact even_pc_mask (by omega) (by omega)
  have hh5_a : toI256 (h5.getReg .x10) (h5.getReg .x11) (h5.getReg .x12) (h5.getReg .x13) = bD G s_idx ^ 2 := by
    rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_ne (by decide))))),
      (gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_ne (by decide))))),
      (gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_ne (by decide))))),
      (gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_ne (by decide)))))]
    exact hg9_sq
  have hh5_b : toI256 (h5.getReg .x14) (h5.getReg .x15) (h5.getReg .x16) (h5.getReg .x17) = 3 := by
    have hz : signExtend12 (0 : BitVec 12) = 0#64 := by decide
    have hv14 : h5.getReg .x14 = 3#64 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide))))),
        show g9.getReg .x0 = 0#64 by simp [MachineState.getReg], show signExtend12 (3 : BitVec 12) = 3#64 by decide]; decide
    have hv15 : h5.getReg .x15 = 0#64 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide)))),
        show h1.getReg .x0 = 0#64 by simp [MachineState.getReg], hz]; decide
    have hv16 : h5.getReg .x16 = 0#64 := by
      rw [(gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_addi_eq (by decide))),
        show h2.getReg .x0 = 0#64 by simp [MachineState.getReg], hz]; decide
    have hv17 : h5.getReg .x17 = 0#64 := by
      rw [(gr_jal_ne (by decide)).trans (gr_addi_eq (by decide)),
        show h3.getReg .x0 = 0#64 by simp [MachineState.getReg], hz]; decide
    rw [hv14, hv15, hv16, hv17]; decide
  have hh6_rhs : toI256 (h6.getReg .x10) (h6.getReg .x11) (h6.getReg .x12) (h6.getReg .x13) = rhsVal := by
    have h := toI256_mul_of_bounds hh6_u (by rw [hh5_a, hh5_b, show bD G s_idx ^ 2 * 3 = rhsVal by ring, abs_of_nonneg hrhs_bd.1]; unfold HALF256; omega)
    rw [hh5_a, hh5_b] at h; simpa [rhsVal, mul_comm] using h
  have hh6_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → h6.getReg r = s.getReg r := fun r hr => by
    have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hrh6 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    exact (gr_jal_ne h1).trans ((gr_addi_ne h17).trans ((gr_addi_ne h16).trans ((gr_addi_ne h15).trans ((gr_addi_ne h14).trans
      ((hrg9 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((gr_jal_ne h1).trans ((gr_addi_ne h17).trans ((gr_addi_ne h16).trans ((gr_addi_ne h15).trans ((gr_addi_ne h14).trans
      ((hrg3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
             (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((gr_add_ne h5).trans ((gr_slli_ne h5).trans ((hrf11 r).trans (hf10_keep r hr)))))))))))))))
  -- 249..252: load LHS into t0..t3 (x5,x6,x7,x28)
  have hh6_27 := (hh6_keep .x27 (by simp)).trans hs11
  let j1 := execInstrBr h6 (.LD .x5 .x27 544)
  let j2 := execInstrBr j1 (.LD .x6 .x27 552)
  let j3 := execInstrBr j2 (.LD .x7 .x27 560)
  let j4 := execInstrBr j3 (.LD .x28 .x27 568)
  have pj1 : j1.pc = _ := pc_ld.trans (b_pc_adv h6 249 ph6'); have pj2 : j2.pc = _ := pc_ld.trans (b_pc_adv j1 250 pj1); have pj3 : j3.pc = _ := pc_ld.trans (b_pc_adv j2 251 pj2); have pj4 : j4.pc = _ := pc_ld.trans (b_pc_adv j3 252 pj3)
  have hj249 : h6.getReg .x27 + signExtend12 544 = BitVec.ofNat 64 (sb + 544) := by
    rw [hh6_27, show (544 : BitVec 12) = BitVec.ofNat 12 544 from rfl, bv64_add_off sb 544 (by omega) (by decide)]
  have hj250 : j1.getReg .x27 + signExtend12 552 = BitVec.ofNat 64 (sb + 552) := by
    rw [(gr_ld_ne (by decide)).trans hh6_27, show (552 : BitVec 12) = BitVec.ofNat 12 552 from rfl, bv64_add_off sb 552 (by omega) (by decide)]
  have hj251 : j2.getReg .x27 + signExtend12 560 = BitVec.ofNat 64 (sb + 560) := by
    rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hh6_27), show (560 : BitVec 12) = BitVec.ofNat 12 560 from rfl, bv64_add_off sb 560 (by omega) (by decide)]
  have hj252 : j3.getReg .x27 + signExtend12 568 = BitVec.ofNat 64 (sb + 568) := by
    rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hh6_27)), show (568 : BitVec 12) = BitVec.ofNat 12 568 from rfl, bv64_add_off sb 568 (by omega) (by decide)]
  have r_ldl := (((GuardedRuns.step_ld (regions := regions) (by decide) ph6' dec_249 hj249 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 544 (by unfold SCRATCH_BYTES; omega) (by decide))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pj1 dec_250 hj250 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 552 (by unfold SCRATCH_BYTES; omega) (by decide)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pj2 dec_251 hj251 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 560 (by unfold SCRATCH_BYTES; omega) (by decide)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pj3 dec_252 hj252 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 568 (by unfold SCRATCH_BYTES; omega) (by decide)))
  have hmem_h6 : h6.mem = f11.mem :=
    hmh6.trans (mem_jal.trans (mem_addi.trans (mem_addi.trans (mem_addi.trans (mem_addi.trans
      (hmg9.trans (mem_jal.trans (mem_addi.trans (mem_addi.trans (mem_addi.trans (mem_addi.trans
      (hmg3.trans hmem_g2))))))))))))
  have hj4_mem : j4.mem = f11.mem := mem_ld.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_h6)))
  have hj4_lhs : toI256 (j4.getReg .x5) (j4.getReg .x6) (j4.getReg .x7) (j4.getReg .x28) = lhsVal := by
    have hv5 : j4.getReg .x5 = rdW f11 (sb + 544) := by
      rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_ld_ne (by decide))),
        b_ld_val h6 .x5 .x27 544 (sb + 544) hj249 (by decide), rdW_mem_eq hmem_h6]
    have hv6 : j4.getReg .x6 = rdW f11 (sb + 552) := by
      rw [(gr_ld_ne (by decide)).trans (gr_ld_ne (by decide)),
        b_ld_val j1 .x6 .x27 552 (sb + 552) hj250 (by decide), rdW_mem_eq (mem_ld.trans hmem_h6)]
    have hv7 : j4.getReg .x7 = rdW f11 (sb + 560) := by
      rw [gr_ld_ne (by decide),
        b_ld_val j2 .x7 .x27 560 (sb + 560) hj251 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans hmem_h6))]
    have hv28 : j4.getReg .x28 = rdW f11 (sb + 568) := by
      rw [b_ld_val j3 .x28 .x27 568 (sb + 568) hj252 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_h6)))]
    rw [hv5, hv6, hv7, hv28]; exact hf11_lhs
  have hj4_rhs : toI256 (j4.getReg .x10) (j4.getReg .x11) (j4.getReg .x12) (j4.getReg .x13) = rhsVal := by
    have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → j4.getReg r = h6.getReg r := fun r hr => by
      have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h6' : .x6 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h7 : .x7 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h28 : .x28 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (gr_ld_ne h28).trans ((gr_ld_ne h7).trans ((gr_ld_ne h6').trans (gr_ld_ne h5)))
    rw [hkeep .x10 (by simp), hkeep .x11 (by simp), hkeep .x12 (by simp), hkeep .x13 (by simp)]; exact hh6_rhs
  have hj4_B : HasB j4 k B := hB.of_eq fun a h1 h2 =>
    (rdW_mem_eq hj4_mem a).trans (hf11_mem_out a (by omega) (Or.inl (by omega)))
  have hj4_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → j4.getReg r = s.getReg r := fun r hr => by
    have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h6' : .x6 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h7 : .x7 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h28 : .x28 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (gr_ld_ne h28).trans ((gr_ld_ne h7).trans ((gr_ld_ne h6').trans ((gr_ld_ne h5).trans (hh6_keep r hr))))
  -- Bundle prefix runs up to `idx = 253`
  have r_pre_cmp : GuardedRunsLe regions image s j4 400 440 := by
    have r5 := (((GuardedRunsLe.of_exact (((b_pure (regions := regions) f11 233 _ (by decide) pf11 dec_233).thenDo
      (b_pure (regions := regions) g1 234 _ (by decide) pg1 dec_234)).thenDo r_ldDs)).thenDo
      (GuardedRunsLe.of_exact (((((b_pure (regions := regions) g3 239 _ (by decide) pg3 dec_239).thenDo
        (b_pure (regions := regions) g4 240 _ (by decide) pg4 dec_240)).thenDo
        (b_pure (regions := regions) g5 241 _ (by decide) pg5 dec_241)).thenDo
        (b_pure (regions := regions) g6 242 _ (by decide) pg6 dec_242)).thenDo
        (b_pure (regions := regions) g7 243 _ (by decide) pg7 dec_243)))).thenDo
      (GuardedRunsLe.of_exact r_m4)).thenDo
      (GuardedRunsLe.of_exact ((((((b_pure (regions := regions) g9 244 _ (by decide) pg9' dec_244).thenDo
        (b_pure (regions := regions) h1 245 _ (by decide) ph1 dec_245)).thenDo
        (b_pure (regions := regions) h2 246 _ (by decide) ph2 dec_246)).thenDo
        (b_pure (regions := regions) h3 247 _ (by decide) ph3 dec_247)).thenDo
        (b_pure (regions := regions) h4 248 _ (by decide) ph4 dec_248)).thenDo r_m5 |>.thenDo r_ldl))
    exact (r_lhs.thenDo r5).mono (by omega) (by simp only [instructionCycles]; omega)
  -- 253..260: exact comparison `lhsVal < rhsVal` -> `261` (`lovasz_swap`) or `279` (`lovasz_ok`)
  have hcmp := sr_done_cmp (regions := regions) j4 lhsVal rhsVal hlhs_bd hrhs_bd pj4 hj4_lhs hj4_rhs
  obtain ⟨stc, r_cmp, hcmem, hcreg, hcase⟩ := hcmp
  have hstc_keep : ∀ r : Reg, r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → stc.getReg r = s.getReg r := fun r hr =>
    (hcreg r).trans (hj4_keep r hr)
  have hstc_B : HasB stc k B := hj4_B.of_eq fun a _ _ => rdW_mem_eq hcmem a
  rcases hcase with ⟨hfail, pstc⟩ | ⟨hok, pstc⟩
  · -- Branch `lovasz_swap` (`261..278`): swap rows `s_idx - 1` and `s_idx`, set `s_next = max 1 (s_idx - 1)`
    let B' := rowSwap B ⟨s_idx - 1, by omega⟩ ⟨s_idx, hsk⟩
    obtain ⟨uf, r_sw, puf, huf19, huf_reg, huf_B⟩ :=
      sr_done_swap s stc hk hs1 hsk hperm hB_mem hB_mod pstc hs3 hs7 hs8 hs10 hstc_keep hstc_B
    obtain ⟨hdet', hpot', hgs', hdiag', hred', hlov'⟩ :=
      sr_done_swap_math hk hs1 hsk hdetB hdet_eq hpot_drop hgs hdiag hred hlov hfail
    have r_all := (r_pre_cmp.thenDo r_cmp).thenDo r_sw
    exact ⟨B', max 1 (s_idx - 1), swaps + 1, uf, r_all.mono (by omega) (by omega), puf,
      by omega, by omega, by omega, by omega, fun h => by omega, fun _ => rfl, huf19,
      (huf_reg .x23 (by simp)).trans hs7, (huf_reg .x24 (by simp)).trans hs8, (huf_reg .x25 (by simp)).trans hs9,
      (huf_reg .x26 (by simp)).trans hs10, (huf_reg .x27 (by simp)).trans hs11,
      huf_B, hlat.trans (sameRowLat_rowSwap B ⟨s_idx - 1, by omega⟩ ⟨s_idx, hsk⟩),
      hdet', hpot', hgs', hdiag', hred', hlov'⟩
  · -- Branch `lovasz_ok` (`279..280`): advance `s_next = s_idx + 1`
    let w1 := execInstrBr stc (.ADDI .x19 .x19 1)
    let w2 := execInstrBr w1 (.JAL .x0 2096156)
    have pw1 : w1.pc = _ := pc_addi.trans (b_pc_adv stc 279 pstc)
    have pw2 : w2.pc = BitVec.ofNat 64 (4096 + 4 * 31) := by
      have hw1pc : w1.pc = BitVec.ofNat 64 (4096 + 4 * 280) := pw1
      rw [pc_jal, hw1pc, show signExtend21 (2096156 : BitVec 21) = BitVec.ofInt 64 (-996) by decide]; decide
    have r_ok : GuardedRunsLe regions image stc w2 2 2 :=
      (GuardedRunsLe.of_exact ((b_pure (regions := regions) stc 279 _ (by decide) pstc dec_279).thenDo
        (b_pure (regions := regions) w1 280 _ (by decide) pw1 dec_280))).mono le_rfl (by simp only [instructionCycles]; omega)
    have hw2_19 : w2.getReg .x19 = BitVec.ofNat 64 (s_idx + 1) := by
      rw [gr_jal_ne (by decide), gr_addi_eq (by decide), (hstc_keep .x19 (by simp)).trans hs3, bv64_sext_1_l]
      exact (BitVec.ofNat_add s_idx 1).symm
    have hw2_keep : ∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → w2.getReg r = s.getReg r := fun r hr => by
      have h0 : .x0 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
      have h19 : .x19 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
      exact (gr_jal_ne h0).trans ((gr_addi_ne h19).trans (hstc_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp)))
    have hlov' : ∀ u : Nat, 1 ≤ u → u < s_idx + 1 →
        3 * bD G u ^ 2 ≤ 4 * (bD G (u + 1) * bD G (u - 1) + bLam G u (u - 1) ^ 2) := fun u hu1 hus => by
      by_cases heq : u = s_idx
      · subst heq; exact hok
      · exact hlov u hu1 (by omega)
    have r_all := (r_pre_cmp.thenDo r_cmp).thenDo r_ok
    exact ⟨B, s_idx + 1, swaps, w2, r_all.mono (by omega) (by omega), pw2,
      by omega, by omega, le_rfl, by omega, fun _ => rfl, fun h => by omega, hw2_19,
      (hw2_keep .x23 (by simp)).trans hs7, (hw2_keep .x24 (by simp)).trans hs8, (hw2_keep .x25 (by simp)).trans hs9,
      (hw2_keep .x26 (by simp)).trans hs10, (hw2_keep .x27 (by simp)).trans hs11,
      hstc_B.of_eq fun a _ _ => rdW_mem_eq (mem_jal.trans mem_addi) a, hlat, hdet_eq, hpot_drop, hgs, hdiag, fun i m hmi hi => hred i m hmi (by omega), hlov'⟩

/- Complete LLL outer loop (`idx = 30..280`, ≤ 881,000,000 steps/cycles):
terminates at `lll_done` (`idx = 281`) with a fully LLL-reduced basis `B` (`δ = 3/4`, `|μ| ≤ 1/2`)
satisfying `SameRowLat B0 B`, `(det B)^2 = (det B0)^2`, `gsNorm ≤ 2^36`, and `G i i ≤ 2^37`. -/

end HermiteSVP.Dim4
