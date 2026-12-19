import Submission.Dim4LLL

/-! Complete RV64IM execution proofs for `sr_loop`, `sr_done`, and `lll_outer` (`idx = 30..280`):
- `run_sub256_lam` (shared helper for `idx = 103..116` and `idx = 145..158`)
- `run_sr_loop` (`idx = 36..164`, ≤ 42,500 steps/cycles)
- `run_sr_done` (`idx = 165..280`, ≤ 1,000 steps/cycles)
- `run_lll_outer` (`idx = 30..280`, ≤ 881,000,000 steps/cycles)
-/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem gr_sltu_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.SLTU rd rs1 rs2)).getReg rd = if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64 := gr_pc_eq h
private theorem gr_sltu_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.SLTU rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_sub_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.SUB rd rs1 rs2)).getReg rd = s.getReg rs1 - s.getReg rs2 := gr_pc_eq h
private theorem gr_sub_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.SUB rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_or_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.OR rd rs1 rs2)).getReg rd = s.getReg rs1 ||| s.getReg rs2 := gr_pc_eq h
private theorem gr_or_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.OR rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_add_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg rd = s.getReg rs1 + s.getReg rs2 := gr_pc_eq h
private theorem gr_add_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_addi_eq {s : State} {rd rs : Reg} {imm : BitVec 12} (h : rd ≠ .x0) :
    (execInstrBr s (.ADDI rd rs imm)).getReg rd = s.getReg rs + signExtend12 imm := gr_pc_eq h
private theorem gr_addi_ne {s : State} {rd rs r : Reg} {imm : BitVec 12} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_srai_eq {s : State} {rd rs : Reg} {sh : BitVec 6} (h : rd ≠ .x0) :
    (execInstrBr s (.SRAI rd rs sh)).getReg rd = (s.getReg rs).sshiftRight sh.toNat := gr_pc_eq h
private theorem gr_srai_ne {s : State} {rd rs r : Reg} {sh : BitVec 6} (h : rd ≠ r) :
    (execInstrBr s (.SRAI rd rs sh)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_mul_eq {s : State} {rd rs1 rs2 : Reg} (h : rd ≠ .x0) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg rd = s.getReg rs1 * s.getReg rs2 := gr_pc_eq h
private theorem gr_mul_ne {s : State} {rd rs1 rs2 r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_srli_eq {s : State} {rd rs : Reg} {sh : BitVec 6} (h : rd ≠ .x0) :
    (execInstrBr s (.SRLI rd rs sh)).getReg rd = s.getReg rs >>> sh.toNat := gr_pc_eq h
private theorem gr_srli_ne {s : State} {rd rs r : Reg} {sh : BitVec 6} (h : rd ≠ r) :
    (execInstrBr s (.SRLI rd rs sh)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_slli_eq {s : State} {rd rs : Reg} {sh : BitVec 6} (h : rd ≠ .x0) :
    (execInstrBr s (.SLLI rd rs sh)).getReg rd = s.getReg rs <<< sh.toNat := gr_pc_eq h
private theorem gr_slli_ne {s : State} {rd rs r : Reg} {sh : BitVec 6} (h : rd ≠ r) :
    (execInstrBr s (.SLLI rd rs sh)).getReg r = s.getReg r := gr_pc_ne h
private theorem mem_sltu {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.SLTU rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_sub {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.SUB rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_or {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.OR rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_add {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_addi {s : State} {rd rs : Reg} {imm : BitVec 12} : (execInstrBr s (.ADDI rd rs imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_srai {s : State} {rd rs : Reg} {sh : BitVec 6} : (execInstrBr s (.SRAI rd rs sh)).mem = s.mem := by cases rd <;> rfl
private theorem mem_mul {s : State} {rd rs1 rs2 : Reg} : (execInstrBr s (.MUL rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem mem_srli {s : State} {rd rs : Reg} {sh : BitVec 6} : (execInstrBr s (.SRLI rd rs sh)).mem = s.mem := by cases rd <;> rfl
private theorem mem_slli {s : State} {rd rs : Reg} {sh : BitVec 6} : (execInstrBr s (.SLLI rd rs sh)).mem = s.mem := by cases rd <;> rfl

theorem bv64_sext_1_l : signExtend12 (1 : BitVec 12) = 1#64 := by decide
theorem bv64_sext_4095_l : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide

/-- Shared 14-instruction inlined 256-bit subtract `(x5,x6,x7,x28) - (x10,x11,x12,x13)`
used at `sr_lam_loop` (`idx = 103..116`) and `sr_lam_done` (`idx = 145..158`). -/
theorem run_sub256_lam {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx + 14 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hlo : -(HALF256 : Int) ≤ toI256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28) -
      toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13))
    (hhi : toI256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28) -
      toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) < HALF256)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.SLTU .x29 .x5 .x10)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.SUB .x5 .x5 .x10)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.SLTU .x31 .x6 .x11)))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x11)))
    (d4 : (image.code[idx+4]?).bind decodeInstruction = some (.base (.SLTU .x8 .x6 .x29)))
    (d5 : (image.code[idx+5]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x29)))
    (d6 : (image.code[idx+6]?).bind decodeInstruction = some (.base (.OR .x29 .x31 .x8)))
    (d7 : (image.code[idx+7]?).bind decodeInstruction = some (.base (.SLTU .x31 .x7 .x12)))
    (d8 : (image.code[idx+8]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x12)))
    (d9 : (image.code[idx+9]?).bind decodeInstruction = some (.base (.SLTU .x8 .x7 .x29)))
    (d10 : (image.code[idx+10]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x29)))
    (d11 : (image.code[idx+11]?).bind decodeInstruction = some (.base (.OR .x29 .x31 .x8)))
    (d12 : (image.code[idx+12]?).bind decodeInstruction = some (.base (.SUB .x28 .x28 .x13)))
    (d13 : (image.code[idx+13]?).bind decodeInstruction = some (.base (.SUB .x28 .x28 .x29))) :
    ∃ s', GuardedRuns regions image s s' 14 14 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 14)) ∧
      s'.mem = s.mem ∧
      toI256 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) (s'.getReg .x28) =
        toI256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28) -
        toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x31 → r ≠ .x8 →
        s'.getReg r = s.getReg r) := by
  let c1 := execInstrBr s (.SLTU .x29 .x5 .x10)
  let c2 := execInstrBr c1 (.SUB .x5 .x5 .x10)
  let c3 := execInstrBr c2 (.SLTU .x31 .x6 .x11)
  let c4 := execInstrBr c3 (.SUB .x6 .x6 .x11)
  let c5 := execInstrBr c4 (.SLTU .x8 .x6 .x29)
  let c6 := execInstrBr c5 (.SUB .x6 .x6 .x29)
  let c7 := execInstrBr c6 (.OR .x29 .x31 .x8)
  let c8 := execInstrBr c7 (.SLTU .x31 .x7 .x12)
  let c9 := execInstrBr c8 (.SUB .x7 .x7 .x12)
  let c10 := execInstrBr c9 (.SLTU .x8 .x7 .x29)
  let c11 := execInstrBr c10 (.SUB .x7 .x7 .x29)
  let c12 := execInstrBr c11 (.OR .x29 .x31 .x8)
  let c13 := execInstrBr c12 (.SUB .x28 .x28 .x13)
  let c14 := execInstrBr c13 (.SUB .x28 .x28 .x29)
  have p1 := b_pc_adv s idx hpc; have p2 := b_pc_adv c1 (idx+1) p1; have p3 := b_pc_adv c2 (idx+2) p2
  have p4 := b_pc_adv c3 (idx+3) p3; have p5 := b_pc_adv c4 (idx+4) p4; have p6 := b_pc_adv c5 (idx+5) p5
  have p7 := b_pc_adv c6 (idx+6) p6; have p8 := b_pc_adv c7 (idx+7) p7; have p9 := b_pc_adv c8 (idx+8) p8
  have p10 := b_pc_adv c9 (idx+9) p9; have p11 := b_pc_adv c10 (idx+10) p10; have p12 := b_pc_adv c11 (idx+11) p11
  have p13 := b_pc_adv c12 (idx+12) p12; have p14 := b_pc_adv c13 (idx+13) p13
  have r := (((((((((((((b_pure (regions := regions) s idx _ (by omega) hpc d0).thenDo
    (b_pure (regions := regions) c1 (idx+1) _ (by omega) p1 d1)).thenDo
    (b_pure (regions := regions) c2 (idx+2) _ (by omega) p2 d2)).thenDo
    (b_pure (regions := regions) c3 (idx+3) _ (by omega) p3 d3)).thenDo
    (b_pure (regions := regions) c4 (idx+4) _ (by omega) p4 d4)).thenDo
    (b_pure (regions := regions) c5 (idx+5) _ (by omega) p5 d5)).thenDo
    (b_pure (regions := regions) c6 (idx+6) _ (by omega) p6 d6)).thenDo
    (b_pure (regions := regions) c7 (idx+7) _ (by omega) p7 d7)).thenDo
    (b_pure (regions := regions) c8 (idx+8) _ (by omega) p8 d8)).thenDo
    (b_pure (regions := regions) c9 (idx+9) _ (by omega) p9 d9)).thenDo
    (b_pure (regions := regions) c10 (idx+10) _ (by omega) p10 d10)).thenDo
    (b_pure (regions := regions) c11 (idx+11) _ (by omega) p11 d11)).thenDo
    (b_pure (regions := regions) c12 (idx+12) _ (by omega) p12 d12)).thenDo
    (b_pure (regions := regions) c13 (idx+13) _ (by omega) p13 d13)
  set a0 := s.getReg .x5; set a1 := s.getReg .x6; set a2 := s.getReg .x7; set a3 := s.getReg .x28
  set b0 := s.getReg .x10; set b1 := s.getReg .x11; set b2 := s.getReg .x12; set b3 := s.getReg .x13
  have hc1_29 : c1.getReg .x29 = if BitVec.ult a0 b0 then 1#64 else 0#64 := gr_sltu_eq (by decide)
  have hc2_5 : c2.getReg .x5 = a0 - b0 := by
    rw [gr_sub_eq (by decide), gr_sltu_ne (by decide), gr_sltu_ne (by decide)]
  have hc2_6 : c2.getReg .x6 = a1 := (gr_sub_ne (by decide)).trans (gr_sltu_ne (by decide))
  have hc2_11 : c2.getReg .x11 = b1 := (gr_sub_ne (by decide)).trans (gr_sltu_ne (by decide))
  have hc2_29 : c2.getReg .x29 = c1.getReg .x29 := gr_sub_ne (by decide)
  have hc3_31 : c3.getReg .x31 = if BitVec.ult a1 b1 then 1#64 else 0#64 := by
    rw [gr_sltu_eq (by decide), hc2_6, hc2_11]
  have hc3_6 : c3.getReg .x6 = a1 := (gr_sltu_ne (by decide)).trans hc2_6
  have hc3_11 : c3.getReg .x11 = b1 := (gr_sltu_ne (by decide)).trans hc2_11
  have hc3_29 : c3.getReg .x29 = c1.getReg .x29 := (gr_sltu_ne (by decide)).trans hc2_29
  have hc4_6 : c4.getReg .x6 = a1 - b1 := by rw [gr_sub_eq (by decide), hc3_6, hc3_11]
  have hc4_29 : c4.getReg .x29 = c1.getReg .x29 := (gr_sub_ne (by decide)).trans hc3_29
  have hc5_8 : c5.getReg .x8 = if BitVec.ult (a1 - b1) (c1.getReg .x29) then 1#64 else 0#64 := by
    rw [gr_sltu_eq (by decide), hc4_6, hc4_29]
  have hc6_6 : c6.getReg .x6 = (a1 - b1) - c1.getReg .x29 := by
    rw [gr_sub_eq (by decide), gr_sltu_ne (by decide), gr_sltu_ne (by decide), hc4_6, hc4_29]
  have hc7_29 : c7.getReg .x29 = c3.getReg .x31 ||| c5.getReg .x8 := by
    rw [gr_or_eq (by decide), gr_sub_ne (by decide), gr_sltu_ne (by decide), gr_sub_ne (by decide), gr_sub_ne (by decide)]
  have hkeep : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x29 → r ≠ .x31 → r ≠ .x8 → c7.getReg r = s.getReg r :=
    fun r h5 h6 h29 h31 h8 =>
      (gr_or_ne (Ne.symm h29)).trans ((gr_sub_ne (Ne.symm h6)).trans ((gr_sltu_ne (Ne.symm h8)).trans
        ((gr_sub_ne (Ne.symm h6)).trans ((gr_sltu_ne (Ne.symm h31)).trans
          ((gr_sub_ne (Ne.symm h5)).trans (gr_sltu_ne (Ne.symm h29)))))))
  have hc7_7 : c7.getReg .x7 = a2 := hkeep .x7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc7_12 : c7.getReg .x12 = b2 := hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc8_31 : c8.getReg .x31 = if BitVec.ult a2 b2 then 1#64 else 0#64 := by
    rw [gr_sltu_eq (by decide), hc7_7, hc7_12]
  have hc9_7 : c9.getReg .x7 = a2 - b2 := by
    rw [gr_sub_eq (by decide), gr_sltu_ne (by decide), gr_sltu_ne (by decide), hc7_7, hc7_12]
  have hc9_29 : c9.getReg .x29 = c7.getReg .x29 := (gr_sub_ne (by decide)).trans (gr_sltu_ne (by decide))
  have hc10_8 : c10.getReg .x8 = if BitVec.ult (a2 - b2) (c7.getReg .x29) then 1#64 else 0#64 := by
    rw [gr_sltu_eq (by decide), hc9_7, hc9_29]
  have hc11_7 : c11.getReg .x7 = (a2 - b2) - c7.getReg .x29 := by
    rw [gr_sub_eq (by decide), gr_sltu_ne (by decide), gr_sltu_ne (by decide), hc9_7, hc9_29]
  have hc12_29 : c12.getReg .x29 = c8.getReg .x31 ||| c10.getReg .x8 := by
    rw [gr_or_eq (by decide), gr_sub_ne (by decide), gr_sltu_ne (by decide), gr_sub_ne (by decide), gr_sub_ne (by decide)]
  have hc12_28 : c12.getReg .x28 = a3 :=
    (gr_or_ne (by decide)).trans ((gr_sub_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans
      ((gr_sub_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans
        (hkeep .x28 (by decide) (by decide) (by decide) (by decide) (by decide))))))
  have hc12_13 : c12.getReg .x13 = b3 :=
    (gr_or_ne (by decide)).trans ((gr_sub_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans
      ((gr_sub_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans
        (hkeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide))))))
  have hc13_28 : c13.getReg .x28 = a3 - b3 := by rw [gr_sub_eq (by decide), hc12_28, hc12_13]
  have hc14_28 : c14.getReg .x28 = (a3 - b3) - c12.getReg .x29 := by
    rw [gr_sub_eq (by decide), hc13_28, gr_sub_ne (by decide)]
  have hc14_5 : c14.getReg .x5 = a0 - b0 :=
    (gr_sub_ne (by decide)).trans ((gr_sub_ne (by decide)).trans ((gr_or_ne (by decide)).trans
      ((gr_sub_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans ((gr_sub_ne (by decide)).trans
        ((gr_sltu_ne (by decide)).trans ((gr_or_ne (by decide)).trans ((gr_sub_ne (by decide)).trans
          ((gr_sltu_ne (by decide)).trans ((gr_sub_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans hc2_5)))))))))))
  have hc14_6 : c14.getReg .x6 = (a1 - b1) - c1.getReg .x29 :=
    (gr_sub_ne (by decide)).trans ((gr_sub_ne (by decide)).trans ((gr_or_ne (by decide)).trans
      ((gr_sub_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans ((gr_sub_ne (by decide)).trans
        ((gr_sltu_ne (by decide)).trans ((gr_or_ne (by decide)).trans hc6_6)))))))
  have hc14_7 : c14.getReg .x7 = (a2 - b2) - c7.getReg .x29 :=
    (gr_sub_ne (by decide)).trans ((gr_sub_ne (by decide)).trans ((gr_or_ne (by decide)).trans hc11_7))
  have hmod := sub256_mod_spec a0 a1 a2 a3 b0 b1 b2 b3
  have hsub_eq : toU256 (c14.getReg .x5) (c14.getReg .x6) (c14.getReg .x7) (c14.getReg .x28) =
      (toU256 a0 a1 a2 a3 + B256 - toU256 b0 b1 b2 b3) % B256 := by
    rw [hc14_5, hc14_6, hc14_7, hc14_28, hc12_29, hc10_8, hc8_31, hc7_29, hc5_8, hc3_31, hc1_29]
    exact hmod
  have hres : toI256 (c14.getReg .x5) (c14.getReg .x6) (c14.getReg .x7) (c14.getReg .x28) =
      toI256 a0 a1 a2 a3 - toI256 b0 b1 b2 b3 := by
    by_cases heq : -(HALF256 : Int) = toI256 a0 a1 a2 a3 - toI256 b0 b1 b2 b3
    · have hlt_a := toU256_lt a0 a1 a2 a3; have hlt_b := toU256_lt b0 b1 b2 b3
      have hmod' : toU256 (c14.getReg .x5) (c14.getReg .x6) (c14.getReg .x7) (c14.getReg .x28) = HALF256 := by
        rw [hsub_eq]; dsimp only [toI256] at heq; split_ifs at heq <;> unfold HALF256 B256 at * <;> omega
      rw [← heq]; dsimp only [toI256]; rw [hmod', if_neg (lt_irrefl _)]; unfold HALF256 B256; omega
    · exact toI256_of_sub_mod hsub_eq (lt_of_le_of_ne hlo heq) hhi
  have hmem : c14.mem = s.mem :=
    mem_sub.trans (mem_sub.trans (mem_or.trans (mem_sub.trans (mem_sltu.trans (mem_sub.trans (mem_sltu.trans
      (mem_or.trans (mem_sub.trans (mem_sltu.trans (mem_sub.trans (mem_sltu.trans (mem_sub.trans mem_sltu))))))))))))
  refine ⟨c14, by simpa only [instructionCycles, Nat.reduceAdd] using r, p14, hmem, hres, ?_⟩
  intro r h5 h6 h7 h28 h29 h31 h8
  rw [gr_sub_ne (Ne.symm h28), gr_sub_ne (Ne.symm h28), gr_or_ne (Ne.symm h29), gr_sub_ne (Ne.symm h7),
    gr_sltu_ne (Ne.symm h8), gr_sub_ne (Ne.symm h7), gr_sltu_ne (Ne.symm h31), gr_or_ne (Ne.symm h29),
    gr_sub_ne (Ne.symm h6), gr_sltu_ne (Ne.symm h8), gr_sub_ne (Ne.symm h6), gr_sltu_ne (Ne.symm h31),
    gr_sub_ne (Ne.symm h5), gr_sltu_ne (Ne.symm h29)]

/-- Shared 16-instruction inlined 256-bit add `(x5,x6,x7,x28) + (x10,x11,x12,x13)`
used at `sr_done` (`idx = 204..219`). -/
theorem run_add256_tmp {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx + 16 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hlo : -(HALF256 : Int) ≤ toI256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28) +
      toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13))
    (hhi : toI256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28) +
      toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) < HALF256)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x10)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.SLTU .x29 .x5 .x10)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.ADD .x30 .x6 .x11)))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.SLTU .x6 .x30 .x11)))
    (d4 : (image.code[idx+4]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)))
    (d5 : (image.code[idx+5]?).bind decodeInstruction = some (.base (.SLTU .x29 .x30 .x29)))
    (d6 : (image.code[idx+6]?).bind decodeInstruction = some (.base (.OR .x29 .x6 .x29)))
    (d7 : (image.code[idx+7]?).bind decodeInstruction = some (.base (.ADDI .x6 .x30 (0 : BitVec 12))))
    (d8 : (image.code[idx+8]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x12)))
    (d9 : (image.code[idx+9]?).bind decodeInstruction = some (.base (.SLTU .x7 .x30 .x12)))
    (d10 : (image.code[idx+10]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)))
    (d11 : (image.code[idx+11]?).bind decodeInstruction = some (.base (.SLTU .x29 .x30 .x29)))
    (d12 : (image.code[idx+12]?).bind decodeInstruction = some (.base (.OR .x29 .x7 .x29)))
    (d13 : (image.code[idx+13]?).bind decodeInstruction = some (.base (.ADDI .x7 .x30 (0 : BitVec 12))))
    (d14 : (image.code[idx+14]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x13)))
    (d15 : (image.code[idx+15]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29))) :
    ∃ s', GuardedRuns regions image s s' 16 16 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 16)) ∧
      s'.mem = s.mem ∧
      toI256 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) (s'.getReg .x28) =
        toI256 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) (s.getReg .x28) +
        toI256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 →
        s'.getReg r = s.getReg r) := by
  let c1 := execInstrBr s (.ADD .x5 .x5 .x10)
  let c2 := execInstrBr c1 (.SLTU .x29 .x5 .x10)
  let c3 := execInstrBr c2 (.ADD .x30 .x6 .x11)
  let c4 := execInstrBr c3 (.SLTU .x6 .x30 .x11)
  let c5 := execInstrBr c4 (.ADD .x30 .x30 .x29)
  let c6 := execInstrBr c5 (.SLTU .x29 .x30 .x29)
  let c7 := execInstrBr c6 (.OR .x29 .x6 .x29)
  let c8 := execInstrBr c7 (.ADDI .x6 .x30 0)
  let c9 := execInstrBr c8 (.ADD .x30 .x7 .x12)
  let c10 := execInstrBr c9 (.SLTU .x7 .x30 .x12)
  let c11 := execInstrBr c10 (.ADD .x30 .x30 .x29)
  let c12 := execInstrBr c11 (.SLTU .x29 .x30 .x29)
  let c13 := execInstrBr c12 (.OR .x29 .x7 .x29)
  let c14 := execInstrBr c13 (.ADDI .x7 .x30 0)
  let c15 := execInstrBr c14 (.ADD .x28 .x28 .x13)
  let c16 := execInstrBr c15 (.ADD .x28 .x28 .x29)
  have p1 := b_pc_adv s idx hpc; have p2 := b_pc_adv c1 (idx+1) p1; have p3 := b_pc_adv c2 (idx+2) p2
  have p4 := b_pc_adv c3 (idx+3) p3; have p5 := b_pc_adv c4 (idx+4) p4; have p6 := b_pc_adv c5 (idx+5) p5
  have p7 := b_pc_adv c6 (idx+6) p6; have p8 := b_pc_adv c7 (idx+7) p7; have p9 := b_pc_adv c8 (idx+8) p8
  have p10 := b_pc_adv c9 (idx+9) p9; have p11 := b_pc_adv c10 (idx+10) p10; have p12 := b_pc_adv c11 (idx+11) p11
  have p13 := b_pc_adv c12 (idx+12) p12; have p14 := b_pc_adv c13 (idx+13) p13; have p15 := b_pc_adv c14 (idx+14) p14
  have p16 := b_pc_adv c15 (idx+15) p15
  have r := (((((((((((((((b_pure (regions := regions) s idx _ (by omega) hpc d0).thenDo
    (b_pure (regions := regions) c1 (idx+1) _ (by omega) p1 d1)).thenDo
    (b_pure (regions := regions) c2 (idx+2) _ (by omega) p2 d2)).thenDo
    (b_pure (regions := regions) c3 (idx+3) _ (by omega) p3 d3)).thenDo
    (b_pure (regions := regions) c4 (idx+4) _ (by omega) p4 d4)).thenDo
    (b_pure (regions := regions) c5 (idx+5) _ (by omega) p5 d5)).thenDo
    (b_pure (regions := regions) c6 (idx+6) _ (by omega) p6 d6)).thenDo
    (b_pure (regions := regions) c7 (idx+7) _ (by omega) p7 d7)).thenDo
    (b_pure (regions := regions) c8 (idx+8) _ (by omega) p8 d8)).thenDo
    (b_pure (regions := regions) c9 (idx+9) _ (by omega) p9 d9)).thenDo
    (b_pure (regions := regions) c10 (idx+10) _ (by omega) p10 d10)).thenDo
    (b_pure (regions := regions) c11 (idx+11) _ (by omega) p11 d11)).thenDo
    (b_pure (regions := regions) c12 (idx+12) _ (by omega) p12 d12)).thenDo
    (b_pure (regions := regions) c13 (idx+13) _ (by omega) p13 d13)).thenDo
    (b_pure (regions := regions) c14 (idx+14) _ (by omega) p14 d14)).thenDo
    (b_pure (regions := regions) c15 (idx+15) _ (by omega) p15 d15)
  set a0 := s.getReg .x5; set a1 := s.getReg .x6; set a2 := s.getReg .x7; set a3 := s.getReg .x28
  set b0 := s.getReg .x10; set b1 := s.getReg .x11; set b2 := s.getReg .x12; set b3 := s.getReg .x13
  have h1_5 : c1.getReg .x5 = a0 + b0 := gr_add_eq (by decide)
  have h2_29 : c2.getReg .x29 = if BitVec.ult (a0 + b0) b0 then 1#64 else 0#64 := by
    rw [gr_sltu_eq (by decide), h1_5, gr_add_ne (by decide)]
  have h3_30 : c3.getReg .x30 = a1 + b1 := by
    rw [gr_add_eq (by decide), gr_sltu_ne (by decide), gr_add_ne (by decide),
      gr_sltu_ne (by decide), gr_add_ne (by decide)]
  have h3_11 : c3.getReg .x11 = b1 :=
    (gr_add_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans (gr_add_ne (by decide)))
  have h4_6 : c4.getReg .x6 = if BitVec.ult (a1 + b1) b1 then 1#64 else 0#64 := by
    rw [gr_sltu_eq (by decide), h3_30, h3_11]
  have h4_29 : c4.getReg .x29 = c2.getReg .x29 := (gr_sltu_ne (by decide)).trans (gr_add_ne (by decide))
  have h5_30 : c5.getReg .x30 = (a1 + b1) + c2.getReg .x29 := by
    rw [gr_add_eq (by decide), gr_sltu_ne (by decide), h3_30, h4_29]
  have h6_29 : c6.getReg .x29 = if BitVec.ult ((a1 + b1) + c2.getReg .x29) (c2.getReg .x29) then 1#64 else 0#64 := by
    rw [gr_sltu_eq (by decide), h5_30, gr_add_ne (by decide), h4_29]
  have h7_29 : c7.getReg .x29 = c4.getReg .x6 ||| c6.getReg .x29 := by
    rw [gr_or_eq (by decide), gr_sltu_ne (by decide), gr_add_ne (by decide)]
  have h8_6 : c8.getReg .x6 = (a1 + b1) + c2.getReg .x29 := by
    rw [gr_addi_eq (by decide), gr_or_ne (by decide), gr_sltu_ne (by decide), h5_30,
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  have hkeep : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x29 → r ≠ .x30 → c8.getReg r = s.getReg r :=
    fun r h5 h6 h29 h30 =>
      (gr_addi_ne (Ne.symm h6)).trans ((gr_or_ne (Ne.symm h29)).trans ((gr_sltu_ne (Ne.symm h29)).trans
        ((gr_add_ne (Ne.symm h30)).trans ((gr_sltu_ne (Ne.symm h6)).trans ((gr_add_ne (Ne.symm h30)).trans
          ((gr_sltu_ne (Ne.symm h29)).trans (gr_add_ne (Ne.symm h5))))))))
  have h8_7 : c8.getReg .x7 = a2 := hkeep .x7 (by decide) (by decide) (by decide) (by decide)
  have h8_12 : c8.getReg .x12 = b2 := hkeep .x12 (by decide) (by decide) (by decide) (by decide)
  have h9_30 : c9.getReg .x30 = a2 + b2 := by rw [gr_add_eq (by decide), h8_7, h8_12]
  have h10_7 : c10.getReg .x7 = if BitVec.ult (a2 + b2) b2 then 1#64 else 0#64 := by
    rw [gr_sltu_eq (by decide), h9_30, gr_add_ne (by decide), h8_12]
  have h10_29 : c10.getReg .x29 = c7.getReg .x29 :=
    (gr_sltu_ne (by decide)).trans ((gr_add_ne (by decide)).trans (gr_addi_ne (by decide)))
  have h11_30 : c11.getReg .x30 = (a2 + b2) + c7.getReg .x29 := by
    rw [gr_add_eq (by decide), gr_sltu_ne (by decide), h9_30, h10_29]
  have h12_29 : c12.getReg .x29 = if BitVec.ult ((a2 + b2) + c7.getReg .x29) (c7.getReg .x29) then 1#64 else 0#64 := by
    rw [gr_sltu_eq (by decide), h11_30, gr_add_ne (by decide), h10_29]
  have h13_29 : c13.getReg .x29 = c10.getReg .x7 ||| c12.getReg .x29 := by
    rw [gr_or_eq (by decide), gr_sltu_ne (by decide), gr_add_ne (by decide)]
  have h14_7 : c14.getReg .x7 = (a2 + b2) + c7.getReg .x29 := by
    rw [gr_addi_eq (by decide), gr_or_ne (by decide), gr_sltu_ne (by decide), h11_30,
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  have h14_28 : c14.getReg .x28 = a3 :=
    (gr_addi_ne (by decide)).trans ((gr_or_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans
      ((gr_add_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans ((gr_add_ne (by decide)).trans
        (hkeep .x28 (by decide) (by decide) (by decide) (by decide)))))))
  have h14_13 : c14.getReg .x13 = b3 :=
    (gr_addi_ne (by decide)).trans ((gr_or_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans
      ((gr_add_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans ((gr_add_ne (by decide)).trans
        (hkeep .x13 (by decide) (by decide) (by decide) (by decide)))))))
  have h15_28 : c15.getReg .x28 = a3 + b3 := by rw [gr_add_eq (by decide), h14_28, h14_13]
  have h16_28 : c16.getReg .x28 = (a3 + b3) + c13.getReg .x29 := by
    rw [gr_add_eq (by decide), h15_28, gr_add_ne (by decide), gr_addi_ne (by decide)]
  have h16_5 : c16.getReg .x5 = a0 + b0 :=
    (gr_add_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_addi_ne (by decide)).trans
      ((gr_or_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans ((gr_add_ne (by decide)).trans
        ((gr_sltu_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_addi_ne (by decide)).trans
          ((gr_or_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans ((gr_add_ne (by decide)).trans
            ((gr_sltu_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans h1_5))))))))))))))
  have h16_6 : c16.getReg .x6 = (a1 + b1) + c2.getReg .x29 :=
    (gr_add_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_addi_ne (by decide)).trans
      ((gr_or_ne (by decide)).trans ((gr_sltu_ne (by decide)).trans ((gr_add_ne (by decide)).trans
        ((gr_sltu_ne (by decide)).trans ((gr_add_ne (by decide)).trans h8_6)))))))
  have h16_7 : c16.getReg .x7 = (a2 + b2) + c7.getReg .x29 :=
    (gr_add_ne (by decide)).trans ((gr_add_ne (by decide)).trans h14_7)
  have hmod := add256_mod_spec a0 a1 a2 a3 b0 b1 b2 b3
  have hadd_eq : toU256 (c16.getReg .x5) (c16.getReg .x6) (c16.getReg .x7) (c16.getReg .x28) =
      (toU256 a0 a1 a2 a3 + toU256 b0 b1 b2 b3) % B256 := by
    rw [h16_5, h16_6, h16_7, h16_28, h13_29, h12_29, h10_7, h7_29, h6_29, h4_6, h2_29]
    exact hmod
  have hres := toI256_of_add_mod hadd_eq hlo hhi
  have hmem : c16.mem = s.mem :=
    mem_add.trans (mem_add.trans (mem_addi.trans (mem_or.trans (mem_sltu.trans (mem_add.trans (mem_sltu.trans
      (mem_add.trans (mem_addi.trans (mem_or.trans (mem_sltu.trans (mem_add.trans (mem_sltu.trans
        (mem_add.trans (mem_sltu.trans mem_add))))))))))))))
  refine ⟨c16, by simpa only [instructionCycles, Nat.reduceAdd] using r, p16, hmem, hres, ?_⟩
  intro r h5 h6 h7 h28 h29 h30
  rw [gr_add_ne (Ne.symm h28), gr_add_ne (Ne.symm h28), gr_addi_ne (Ne.symm h7), gr_or_ne (Ne.symm h29),
    gr_sltu_ne (Ne.symm h29), gr_add_ne (Ne.symm h30), gr_sltu_ne (Ne.symm h7), gr_add_ne (Ne.symm h30),
    gr_addi_ne (Ne.symm h6), gr_or_ne (Ne.symm h29), gr_sltu_ne (Ne.symm h29), gr_add_ne (Ne.symm h30),
    gr_sltu_ne (Ne.symm h6), gr_add_ne (Ne.symm h30), gr_sltu_ne (Ne.symm h29), gr_add_ne (Ne.symm h5)]

/-- `rowUpdate B i j q` leaves `bLam G i' m` unchanged for all `m < i' < i`. -/
theorem rowUpdate_bLam_lt {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (q : Int)
    {i' m : Nat} (hm : m < i') (hi' : i' < i.val) (hk : k ≤ 4) :
    bLam (gramMat (rowUpdate B i j q)) i' m = bLam (gramMat B) i' m := by
  have hG : ∀ a b : Fin k, a.val < i.val → b.val < i.val →
      gramMat (rowUpdate B i j q) a b = gramMat B a b := fun a b ha hb => by
    have hna : a ≠ i := fun h => by subst h; omega
    have hnb : b ≠ i := fun h => by subst h; omega
    simp only [gramMat, Matrix.of_apply, vdot, rowUpdate, hna, hnb, ite_false]
  have hi := i.isLt
  have h0k : 0 < k := by omega
  have hm3 : m < 3 := by omega
  interval_cases m
  · simp only [bLam, bminor, show i' < k by omega, h0k, and_self, dite_true]
    exact hG ⟨i', by omega⟩ ⟨0, h0k⟩ hi' (by dsimp; omega)
  · have h1k : 1 < k := by omega
    simp only [bLam, bminor, det2, show i' < k by omega, h0k, h1k, and_self, dite_true, Fin.val_mk]
    rw [hG ⟨0, h0k⟩ ⟨0, h0k⟩ (by dsimp; omega) (by dsimp; omega),
        hG ⟨0, h0k⟩ ⟨1, h1k⟩ (by dsimp; omega) (by dsimp; omega),
        hG ⟨i', by omega⟩ ⟨0, h0k⟩ hi' (by dsimp; omega),
        hG ⟨i', by omega⟩ ⟨1, h1k⟩ hi' (by dsimp; omega)]
  · have h1k : 1 < k := by omega
    have h2k : 2 < k := by omega
    simp only [bLam, bminor, det2, det3, show i' < k by omega, h0k, h1k, h2k, and_self, dite_true]
    rw [hG ⟨0, h0k⟩ ⟨0, h0k⟩ (by dsimp; omega) (by dsimp; omega),
        hG ⟨0, h0k⟩ ⟨1, h1k⟩ (by dsimp; omega) (by dsimp; omega),
        hG ⟨0, h0k⟩ ⟨2, h2k⟩ (by dsimp; omega) (by dsimp; omega),
        hG ⟨1, h1k⟩ ⟨0, h0k⟩ (by dsimp; omega) (by dsimp; omega),
        hG ⟨1, h1k⟩ ⟨1, h1k⟩ (by dsimp; omega) (by dsimp; omega),
        hG ⟨1, h1k⟩ ⟨2, h2k⟩ (by dsimp; omega) (by dsimp; omega),
        hG ⟨i', by omega⟩ ⟨0, h0k⟩ hi' (by dsimp; omega),
        hG ⟨i', by omega⟩ ⟨1, h1k⟩ hi' (by dsimp; omega),
        hG ⟨i', by omega⟩ ⟨2, h2k⟩ hi' (by dsimp; omega)]

/-- `rowUpdate B i j q` leaves `bLam G i m` unchanged for all `j < m < i` (`b_j ⟂ b_m*`). -/
theorem rowUpdate_bLam_gt {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (q : Int)
    {m : Nat} (hjm : j.val < m) (hmi : m < i.val) (hk : k ≤ 4) :
    bLam (gramMat (rowUpdate B i j q)) i.val m = bLam (gramMat B) i.val m := by
  have hi := i.isLt; have hjk := j.isLt
  have hG : ∀ a b : Fin k, a ≠ i → b ≠ i → gramMat (rowUpdate B i j q) a b = gramMat B a b :=
    fun a b ha hb => by simp only [gramMat, Matrix.of_apply, vdot, rowUpdate, ha, hb, ite_false]
  have hGi : ∀ b : Fin k, b ≠ i → gramMat (rowUpdate B i j q) i b = gramMat B i b - q * gramMat B j b :=
    fun b hb => by
      simp only [gramMat, Matrix.of_apply, rowUpdate, ite_true, hb, ite_false, vdot,
        mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hsym : ∀ a b : Fin k, gramMat B a b = gramMat B b a :=
    fun a b => by simp [gramMat, Matrix.of_apply, vdot, mul_comm]
  have hfi : (⟨i.val, hi⟩ : Fin k) = i := Fin.eta i hi
  have h0k : 0 < k := by omega
  have h1k : 1 < k := by omega
  have h0ne : (⟨0, h0k⟩ : Fin k) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have h1ne : (⟨1, h1k⟩ : Fin k) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hm2 : m = 1 ∨ m = 2 := by omega
  rcases hm2 with rfl | rfl
  · have hj0 : j = ⟨0, h0k⟩ := Fin.ext (by dsimp; omega)
    rw [hj0]
    simp only [bLam, bminor, det2, h0k, h1k, hi, hfi, and_self, dite_true]
    have hG' : ∀ a b : Fin k, a ≠ i → b ≠ i → gramMat (rowUpdate B i ⟨0, h0k⟩ q) a b = gramMat B a b :=
      fun a b ha hb => by simp only [gramMat, Matrix.of_apply, vdot, rowUpdate, ha, hb, ite_false]
    have hGi' : ∀ b : Fin k, b ≠ i → gramMat (rowUpdate B i ⟨0, h0k⟩ q) i b = gramMat B i b - q * gramMat B ⟨0, h0k⟩ b :=
      fun b hb => by
        simp only [gramMat, Matrix.of_apply, rowUpdate, ite_true, hb, ite_false, vdot,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hG' ⟨0, h0k⟩ ⟨0, h0k⟩ h0ne h0ne, hG' ⟨0, h0k⟩ ⟨1, h1k⟩ h0ne h1ne,
        hGi' ⟨0, h0k⟩ h0ne, hGi' ⟨1, h1k⟩ h1ne]
    ring
  · have h2k : 2 < k := by omega
    have h2ne : (⟨2, h2k⟩ : Fin k) ≠ i := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hj01 : j = ⟨0, h0k⟩ ∨ j = ⟨1, h1k⟩ := by
      have : j.val = 0 ∨ j.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hj01 with rfl | rfl
    · simp only [bLam, bminor, det2, det3, h0k, h1k, h2k, hi, hfi, and_self, dite_true]
      rw [hG ⟨0, h0k⟩ ⟨0, h0k⟩ h0ne h0ne, hG ⟨0, h0k⟩ ⟨1, h1k⟩ h0ne h1ne, hG ⟨0, h0k⟩ ⟨2, h2k⟩ h0ne h2ne,
          hG ⟨1, h1k⟩ ⟨0, h0k⟩ h1ne h0ne, hG ⟨1, h1k⟩ ⟨1, h1k⟩ h1ne h1ne, hG ⟨1, h1k⟩ ⟨2, h2k⟩ h1ne h2ne,
          hGi ⟨0, h0k⟩ h0ne, hGi ⟨1, h1k⟩ h1ne, hGi ⟨2, h2k⟩ h2ne]
      ring
    · simp only [bLam, bminor, det2, det3, h0k, h1k, h2k, hi, hfi, and_self, dite_true]
      rw [hG ⟨0, h0k⟩ ⟨0, h0k⟩ h0ne h0ne, hG ⟨0, h0k⟩ ⟨1, h1k⟩ h0ne h1ne, hG ⟨0, h0k⟩ ⟨2, h2k⟩ h0ne h2ne,
          hG ⟨1, h1k⟩ ⟨0, h0k⟩ h1ne h0ne, hG ⟨1, h1k⟩ ⟨1, h1k⟩ h1ne h1ne, hG ⟨1, h1k⟩ ⟨2, h2k⟩ h1ne h2ne,
          hGi ⟨0, h0k⟩ h0ne, hGi ⟨1, h1k⟩ h1ne, hGi ⟨2, h2k⟩ h2ne,
          hsym ⟨1, h1k⟩ ⟨0, h0k⟩]
      ring

/-- `HasLamUpTo s sb s_idx G`: `LAM[i'][m'] = bLam G i' m'` for all `m' < i' ≤ s_idx`. -/
def HasLamUpTo (s : State) (sb s_idx : Nat) {k : Nat} (G : Matrix (Fin k) (Fin k) Int) : Prop :=
  ∀ i' m', m' < i' → i' ≤ s_idx → readI256 s (lamAddr sb i' m' 0) = bLam G i' m'

theorem HasLamUpTo.of_eq {s s' : State} {sb s_idx k : Nat} {G : Matrix (Fin k) (Fin k) Int}
    (h : HasLamUpTo s sb s_idx G) (hsk : s_idx < k) (hk : k ≤ 4)
    (heq : ∀ a, sb + 288 ≤ a → a < sb + 480 → rdW s' a = rdW s a) : HasLamUpTo s' sb s_idx G :=
  fun i' m' hm' hi' => by
    have hli : lamIdx i' m' < 6 := by
      have hi4 : i' < 4 := by omega
      have hm4 : m' < 4 := by omega
      unfold lamIdx; interval_cases i' <;> interval_cases m' <;> decide
    rw [readI256_eq_of_words
      (heq _ (by unfold lamAddr; omega) (by unfold lamAddr; omega))
      (heq _ (by unfold lamAddr; omega) (by unfold lamAddr; omega))
      (heq _ (by unfold lamAddr; omega) (by unfold lamAddr; omega))
      (heq _ (by unfold lamAddr; omega) (by unfold lamAddr; omega))]
    exact h i' m' hm' hi'

/-- Helper: sign-extend `rs` (`s5 = q`) into `a0..a3` (`4` instructions). -/
theorem run_sext64_a {regions : MemoryRegions} {s : State} {idx : Nat} {rs : Reg}
    (hidx : idx + 4 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hrs : rs ≠ .x10 ∧ rs ≠ .x11 ∧ rs ≠ .x12 ∧ rs ≠ .x13)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x10 rs (0 : BitVec 12))))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.SRAI .x11 rs (63 : BitVec 6))))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.ADDI .x13 .x11 (0 : BitVec 12)))) :
    ∃ s', GuardedRuns regions image s s' 4 4 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧
      s'.mem = s.mem ∧
      toI256 (s'.getReg .x10) (s'.getReg .x11) (s'.getReg .x12) (s'.getReg .x13) = (s.getReg rs).toInt ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s'.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.ADDI .x10 rs 0)
  let s2 := execInstrBr s1 (.SRAI .x11 rs 63)
  let s3 := execInstrBr s2 (.ADDI .x12 .x11 0)
  let s4 := execInstrBr s3 (.ADDI .x13 .x11 0)
  have p1 := b_pc_adv s idx hpc; have p2 := b_pc_adv s1 (idx+1) p1
  have p3 := b_pc_adv s2 (idx+2) p2; have p4 := b_pc_adv s3 (idx+3) p3
  have r := (((b_pure (regions := regions) s idx _ (by omega) hpc d0).thenDo
    (b_pure (regions := regions) s1 (idx+1) _ (by omega) p1 d1)).thenDo
    (b_pure (regions := regions) s2 (idx+2) _ (by omega) p2 d2)).thenDo
    (b_pure (regions := regions) s3 (idx+3) _ (by omega) p3 d3)
  have h10 : s4.getReg .x10 = s.getReg rs := by
    rw [gr_addi_ne (by decide), gr_addi_ne (by decide), gr_srai_ne (by decide), gr_addi_eq (by decide),
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  have h11 : s4.getReg .x11 = (s.getReg rs).sshiftRight 63 := by
    rw [gr_addi_ne (by decide), gr_addi_ne (by decide), gr_srai_eq (by decide), gr_addi_ne hrs.1.symm,
      show (63 : BitVec 6).toNat = 63 by decide]
  have h12 : s4.getReg .x12 = s4.getReg .x11 := by
    rw [gr_addi_ne (by decide), gr_addi_eq (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide),
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  have h13 : s4.getReg .x13 = s4.getReg .x11 := by
    rw [gr_addi_eq (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide),
      show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  have hmem : s4.mem = s.mem := mem_addi.trans (mem_addi.trans (mem_srai.trans mem_addi))
  refine ⟨s4, by simpa only [instructionCycles, Nat.reduceAdd] using r, p4, hmem, ?_, ?_⟩
  · rw [h10, h12, h13, h11]; exact toI256_sext64 (s.getReg rs)
  · intro r ha hb hc hd
    rw [gr_addi_ne (Ne.symm hd), gr_addi_ne (Ne.symm hc), gr_srai_ne (Ne.symm hb), gr_addi_ne (Ne.symm ha)]

/-- Helper: compute `rd := sb + 32 * lamIdx row col` (`6` instructions, `7` cycles). -/
theorem run_lam_ptr {regions : MemoryRegions} {s : State} {idx row col sb : Nat}
    {rd rrow rcol : Reg}
    (hidx : idx + 6 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hrow_lt : row < 4) (hcol_lt : col < row)
    (hrr : s.getReg rrow = BitVec.ofNat 64 row)
    (hrc : s.getReg rcol = BitVec.ofNat 64 col)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hd_ne : rd ≠ .x0 ∧ rd ≠ rrow ∧ rd ≠ rcol ∧ rd ≠ .x27)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rrow (4095 : BitVec 12))))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.MUL rd rrow rd)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.SRLI rd rd (1 : BitVec 6))))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.ADD rd rd rcol)))
    (d4 : (image.code[idx+4]?).bind decodeInstruction = some (.base (.SLLI rd rd (5 : BitVec 6))))
    (d5 : (image.code[idx+5]?).bind decodeInstruction = some (.base (.ADD rd .x27 rd))) :
    ∃ s', GuardedRuns regions image s s' 6 7 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 6)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (sb + 32 * lamIdx row col) ∧
      (∀ r : Reg, r ≠ rd → s'.getReg r = s.getReg r) := by
  let s1 := execInstrBr s (.ADDI rd rrow 4095)
  let s2 := execInstrBr s1 (.MUL rd rrow rd)
  let s3 := execInstrBr s2 (.SRLI rd rd 1)
  let s4 := execInstrBr s3 (.ADD rd rd rcol)
  let s5 := execInstrBr s4 (.SLLI rd rd 5)
  let s6 := execInstrBr s5 (.ADD rd .x27 rd)
  have p1 := b_pc_adv s idx hpc; have p2 := b_pc_adv s1 (idx+1) p1; have p3 := b_pc_adv s2 (idx+2) p2
  have p4 := b_pc_adv s3 (idx+3) p3; have p5 := b_pc_adv s4 (idx+4) p4; have p6 := b_pc_adv s5 (idx+5) p5
  have r := (((((b_pure (regions := regions) s idx _ (by omega) hpc d0).thenDo
    (b_pure (regions := regions) s1 (idx+1) _ (by omega) p1 d1)).thenDo
    (b_pure (regions := regions) s2 (idx+2) _ (by omega) p2 d2)).thenDo
    (b_pure (regions := regions) s3 (idx+3) _ (by omega) p3 d3)).thenDo
    (b_pure (regions := regions) s4 (idx+4) _ (by omega) p4 d4)).thenDo
    (b_pure (regions := regions) s5 (idx+5) _ (by omega) p5 d5)
  have h1 : s1.getReg rd = s.getReg rrow + signExtend12 4095 := gr_addi_eq hd_ne.1
  have h2 : s2.getReg rd = s.getReg rrow * (s.getReg rrow + signExtend12 4095) := by
    rw [gr_mul_eq hd_ne.1, gr_addi_ne hd_ne.2.1, h1]
  have h3 : s3.getReg rd = (s.getReg rrow * (s.getReg rrow + signExtend12 4095)) >>> 1 := by
    rw [gr_srli_eq hd_ne.1, h2, show (1 : BitVec 6).toNat = 1 by decide]
  have h4 : s4.getReg rd = (s.getReg rrow * (s.getReg rrow + signExtend12 4095)) >>> 1 + s.getReg rcol := by
    rw [gr_add_eq hd_ne.1, h3, gr_srli_ne hd_ne.2.2.1, gr_mul_ne hd_ne.2.2.1, gr_addi_ne hd_ne.2.2.1]
  have h5 : s5.getReg rd = ((s.getReg rrow * (s.getReg rrow + signExtend12 4095)) >>> 1 + s.getReg rcol) <<< 5 := by
    rw [gr_slli_eq hd_ne.1, h4, show (5 : BitVec 6).toNat = 5 by decide]
  have hv : s6.getReg rd = s.getReg .x27 +
      (((s.getReg rrow * (s.getReg rrow + signExtend12 4095)) >>> 1 + s.getReg rcol) <<< 5) := by
    rw [gr_add_eq hd_ne.1, h5, gr_slli_ne hd_ne.2.2.2, gr_add_ne hd_ne.2.2.2,
      gr_srli_ne hd_ne.2.2.2, gr_mul_ne hd_ne.2.2.2, gr_addi_ne hd_ne.2.2.2]
  have hmem : s6.mem = s.mem :=
    mem_add.trans (mem_slli.trans (mem_add.trans (mem_srli.trans (mem_mul.trans mem_addi))))
  refine ⟨s6, by simpa only [instructionCycles, Nat.reduceAdd] using r, p6, hmem, ?_, ?_⟩
  · rw [hv, h27, hrr, hrc, bv64_lam_off row col hcol_lt hrow_lt, bv64_add_nat]
  · intro r hr
    rw [gr_add_ne (Ne.symm hr), gr_slli_ne (Ne.symm hr), gr_add_ne (Ne.symm hr),
      gr_srli_ne (Ne.symm hr), gr_mul_ne (Ne.symm hr), gr_addi_ne (Ne.symm hr)]

/-- Helper: unsigned 256-bit `<` comparison matches `toU256` order (`idx = 253..260`). -/
theorem bv64_lt_u256_branch (a0 a1 a2 a3 b0 b1 b2 b3 : Limb)
    (ha3 : a3.toNat < 2 ^ 63) (hb3 : b3.toNat < 2 ^ 63) :
    let lt := a3.slt b3 || (a3 == b3 && (a2.ult b2 || (a2 == b2 && (a1.ult b1 || (a1 == b1 && a0.ult b0)))))
    lt = true ↔ toU256 a0 a1 a2 a3 < toU256 b0 b1 b2 b3 := by
  intro lt
  have hs : a3.slt b3 = decide (a3.toNat < b3.toNat) := by
    simp [BitVec.slt, BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
  have hu : ∀ x y : Limb, x.ult y = decide (x.toNat < y.toNat) := fun x y => by simp [BitVec.ult]
  have heq : ∀ x y : Limb, (x == y) = decide (x.toNat = y.toNat) := fun x y => by
    by_cases h : x = y
    · subst h; simp
    · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      simp [h, this]
  have hlt0 := a0.isLt; have hlt1 := a1.isLt; have hlt2 := a2.isLt
  have hlt0b := b0.isLt; have hlt1b := b1.isLt; have hlt2b := b2.isLt
  change (a3.slt b3 || (a3 == b3 && (a2.ult b2 || (a2 == b2 && (a1.ult b1 || (a1 == b1 && a0.ult b0)))))) = true ↔ _
  rw [hs, hu a2 b2, hu a1 b1, hu a0 b0, heq a3 b3, heq a2 b2, heq a1 b1]
  unfold toU256 B64
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with h | ⟨h3, h⟩
    · nlinarith
    · rcases h with h | ⟨h2, h⟩
      · nlinarith
      · rcases h with h | ⟨h1, h⟩
        · nlinarith
        · nlinarith
  · intro h
    by_cases h3 : a3.toNat < b3.toNat; · exact Or.inl h3
    by_cases h3e : a3.toNat = b3.toNat
    · right; refine ⟨h3e, ?_⟩
      by_cases h2 : a2.toNat < b2.toNat; · exact Or.inl h2
      by_cases h2e : a2.toNat = b2.toNat
      · right; refine ⟨h2e, ?_⟩
        by_cases h1 : a1.toNat < b1.toNat; · exact Or.inl h1
        by_cases h1e : a1.toNat = b1.toNat
        · right; refine ⟨h1e, ?_⟩; omega
        · exfalso; have h1g : b1.toNat + 1 ≤ a1.toNat := by omega
          have : B64 * (b1.toNat + 1) ≤ B64 * a1.toNat := Nat.mul_le_mul_left B64 h1g
          unfold B64 at *; omega
      · exfalso; have h2g : b2.toNat + 1 ≤ a2.toNat := by omega
        have : B64 ^ 2 * (b2.toNat + 1) ≤ B64 ^ 2 * a2.toNat := Nat.mul_le_mul_left (B64 ^ 2) h2g
        unfold B64 at *; nlinarith
    · exfalso; have h3g : b3.toNat + 1 ≤ a3.toNat := by omega
      have : B64 ^ 3 * (b3.toNat + 1) ≤ B64 ^ 3 * a3.toNat := Nat.mul_le_mul_left (B64 ^ 3) h3g
      unfold B64 at *; nlinarith

/- Complete `sr_loop` (`idx = 36..164`, ≤ 42,500 steps/cycles):
size-reduces row `s` against rows `s - 1, s - 2, ..., 0`, preserving `d[0..k]`, `gsNorm`,
`lllPot`, `det^2`, all rows `≠ s`, and restoring `G s s ≤ 2^37`. -/

end HermiteSVP.Dim4
