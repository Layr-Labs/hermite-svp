import Submission.Dim4EnumCenter

/-! `bv64_mul_toInt_exact`, `bv64_add_toInt_exact`, and `run_try_x` (`idx = 456..499`). -/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

theorem bv64_add_toInt_exact {a b : Limb} (hlo : -2 ^ 63 ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, Int.bmod]; omega

private theorem mem_exec_sd' (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).mem = (s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).mem := rfl
private theorem getReg_exec_sd' (s : State) (rs1 rs2 : Reg) (off : BitVec 12) (r : Reg) :
    (execInstrBr s (.SD rs1 rs2 off)).getReg r = s.getReg r := rfl
private theorem pc_exec_sd' (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).pc = s.pc + 4 := rfl
private theorem mem_exec_ld' (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_ld' (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_addi' (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_addi' (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_add' (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_add' (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_mul' (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.MUL rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_mul' (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.MUL rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_slli' (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SLLI rd rs1 sh)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_slli' (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SLLI rd rs1 sh)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_or' (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.OR rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_or' (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.OR rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_jal' (s : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr s (.JAL rd imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_exec_jalr' (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.JALR rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_exec_bge' (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BGE rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_bge' (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BGE rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem mem_exec_beq' (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_beq' (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_ld_ne (s : State) (rd rs1 : Reg) (off : BitVec 12) (r : Reg) (h : rd ≠ r) :
    (execInstrBr s (.LD rd rs1 off)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_addi_ne' (s : State) (rd rs1 : Reg) (imm : BitVec 12) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_add_ne' (s : State) (rd rs1 rs2 : Reg) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_mul_ne' (s : State) (rd rs1 rs2 : Reg) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_slli_ne' (s : State) (rd rs1 : Reg) (sh : BitVec 6) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.SLLI rd rs1 sh)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_or_ne' (s : State) (rd rs1 rs2 : Reg) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.OR rd rs1 rs2)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_jal_x0' (s : State) (imm : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := rfl
private theorem getReg_exec_jalr_x0' (s : State) (rs1 : Reg) (imm : BitVec 12) (r : Reg) :
    (execInstrBr s (.JALR .x0 rs1 imm)).getReg r = s.getReg r := rfl
private theorem getReg_x0' (s : State) : s.getReg .x0 = 0#64 := rfl
private theorem bv64_toInt_ofNat_lt' (n : Nat) (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
private theorem bv64_toInt_ofInt_in (z : Int) (hlo : -2 ^ 63 ≤ z) (hhi : z < 2 ^ 63) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]; omega
private theorem bv64_slli_lt' (t n : Nat) (_hn : n < 64) (ht : t * 2 ^ n < 2 ^ 64) :
    BitVec.ofNat 64 t <<< n = BitVec.ofNat 64 (t * 2 ^ n) := by
  have ht' : t < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right t (Nat.two_pow_pos n)) ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht', Nat.shiftLeft_eq, Nat.mod_eq_of_lt ht]
private theorem rdW_of_mem_eq' {s s' : State} (h : s'.mem = s.mem) (a : Nat) :
    rdW s' a = rdW s a := by simp only [rdW, MachineState.getMem, h]
private theorem pc_bge_458_465 :
    BitVec.ofNat 64 (4096 + 4 * 458) + signExtend13 (28 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 465) := rfl
private theorem pc_bge_468_489 :
    BitVec.ofNat 64 (4096 + 4 * 468) + signExtend13 (84 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 489) := rfl
private theorem pc_bge_473_487 :
    BitVec.ofNat 64 (4096 + 4 * 473) + signExtend13 (56 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 487) := rfl
private theorem pc_bge_489_499 :
    BitVec.ofNat 64 (4096 + 4 * 489) + signExtend13 (40 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 499) := rfl
private theorem pc_beq_465_499 :
    BitVec.ofNat 64 (4096 + 4 * 465) + signExtend13 (136 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 499) := rfl
private theorem pc_jal_464_458 :
    BitVec.ofNat 64 (4096 + 4 * 464) + signExtend21 (2097128 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 458) := by decide
private theorem pc_jal_486_473 :
    BitVec.ofNat 64 (4096 + 4 * 486) + signExtend21 (2097100 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 473) := by decide
private theorem pc_jal_488_468 :
    BitVec.ofNat 64 (4096 + 4 * 488) + signExtend21 (2097072 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 468) := by decide

private theorem tx_copy_best {regions : MemoryRegions} {p k sb : Nat}
    {G : Matrix (Fin k) (Fin k) Int} {x : Fin k → Int}
    (s u1 : State) (hk : 2 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (pu1 : u1.pc = BitVec.ofNat 64 (4096 + 4 * 491))
    (hu1_27 : u1.getReg .x27 = BitVec.ofNat 64 sb)
    (hu1_18 : u1.getReg .x18 = BitVec.ofInt 64 (qform G x))
    (hu1_mem : u1.mem = s.mem)
    (hX : HasX s sb k x)
    (hu1_r : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 →
      r ≠ .x28 → r ≠ .x31 → r ≠ .x18 → u1.getReg r = s.getReg r) :
    ∃ u10, GuardedRuns regions image u1 u10 9 9 ∧
      u10.pc = (s.getReg .x1) &&& ~~~(1#64) ∧
      HasBestX u10 sb k x ∧
      u10.getReg .x18 = BitVec.ofInt 64 (qform G x) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 →
        r ≠ .x28 → r ≠ .x31 → r ≠ .x18 → u10.getReg r = s.getReg r) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 512 ∨ sb + 544 ≤ a) → rdW u10 a = rdW s a) := by
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align; have hsbb := hsb.sb_eq
  let u2 := execInstrBr u1 (.LD .x5 .x27 480)
  let u3 := execInstrBr u2 (.SD .x27 .x5 512)
  let u4 := execInstrBr u3 (.LD .x5 .x27 488)
  let u5 := execInstrBr u4 (.SD .x27 .x5 520)
  let u6 := execInstrBr u5 (.LD .x5 .x27 496)
  let u7 := execInstrBr u6 (.SD .x27 .x5 528)
  let u8 := execInstrBr u7 (.LD .x5 .x27 504)
  let u9 := execInstrBr u8 (.SD .x27 .x5 536)
  let u10 := execInstrBr u9 (.JALR .x0 .x1 0)
  have pu2 : u2.pc = BitVec.ofNat 64 (4096 + 4 * 492) := (pc_exec_ld' ..).trans (b_pc_adv u1 491 pu1)
  have pu3 : u3.pc = BitVec.ofNat 64 (4096 + 4 * 493) := (pc_exec_sd' ..).trans (b_pc_adv u2 492 pu2)
  have pu4 : u4.pc = BitVec.ofNat 64 (4096 + 4 * 494) := (pc_exec_ld' ..).trans (b_pc_adv u3 493 pu3)
  have pu5 : u5.pc = BitVec.ofNat 64 (4096 + 4 * 495) := (pc_exec_sd' ..).trans (b_pc_adv u4 494 pu4)
  have pu6 : u6.pc = BitVec.ofNat 64 (4096 + 4 * 496) := (pc_exec_ld' ..).trans (b_pc_adv u5 495 pu5)
  have pu7 : u7.pc = BitVec.ofNat 64 (4096 + 4 * 497) := (pc_exec_sd' ..).trans (b_pc_adv u6 496 pu6)
  have pu8 : u8.pc = BitVec.ofNat 64 (4096 + 4 * 498) := (pc_exec_ld' ..).trans (b_pc_adv u7 497 pu7)
  have pu9 : u9.pc = BitVec.ofNat 64 (4096 + 4 * 499) := (pc_exec_sd' ..).trans (b_pc_adv u8 498 pu8)
  have hcp_step : ∀ (st : State) (i o1 o2 : Nat)
      (ho1' : o1 + 8 ≤ SCRATCH_BYTES ∧ o1 % 8 = 0 ∧ o1 < 2048)
      (ho2' : o2 + 8 ≤ SCRATCH_BYTES ∧ o2 % 8 = 0 ∧ o2 < 2048)
      (hi : i + 2 < 2 ^ 40) (hp : st.pc = BitVec.ofNat 64 (4096 + 4 * i))
      (h27 : st.getReg .x27 = BitVec.ofNat 64 sb)
      (dl : (image.code[i]?).bind decodeInstruction = some (.base (.LD .x5 .x27 (BitVec.ofNat 12 o1))))
      (ds : (image.code[i+1]?).bind decodeInstruction = some (.base (.SD .x27 .x5 (BitVec.ofNat 12 o2)))),
      GuardedRuns regions image st (execInstrBr (execInstrBr st (.LD .x5 .x27 (BitVec.ofNat 12 o1))) (.SD .x27 .x5 (BitVec.ofNat 12 o2))) 2 2 := by
    intro st i o1 o2 ho1' ho2' hi hp h27 dl ds
    have rl := GuardedRuns.step_ld (regions := regions) (by omega) hp dl
      (by rw [h27]; exact bv64_add_off sb o1 (by unfold SCRATCH_BYTES at ho1'; omega) ho1'.2.2)
      (by unfold MEMORY_BYTES; unfold SCRATCH_BYTES at ho1'; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r o1 ho1'.1 ho1'.2.1)
    have rs := GuardedRuns.step_sd (regions := regions) (by omega) ((pc_exec_ld' ..).trans (b_pc_adv st i hp)) ds
      (by rw [getReg_exec_ld_ne st .x5 .x27 (BitVec.ofNat 12 o1) .x27 (by decide), h27]; exact bv64_add_off sb o2 (by unfold SCRATCH_BYTES at ho2'; omega) ho2'.2.2)
      (by unfold MEMORY_BYTES; unfold SCRATCH_BYTES at ho2'; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_w o2 ho2'.1 ho2'.2.1)
    exact rl.thenDo rs
  have r_cp : GuardedRuns regions image u1 u10 9 9 := by
    have h1 := hcp_step u1 491 480 512 (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega) (by decide) pu1 hu1_27 dec_491 dec_492
    have h2 := hcp_step u3 493 488 520 (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega) (by decide) pu3 hu1_27 dec_493 dec_494
    have h3 := hcp_step u5 495 496 528 (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega) (by decide) pu5 hu1_27 dec_495 dec_496
    have h4 := hcp_step u7 497 504 536 (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega) (by decide) pu7 hu1_27 dec_497 dec_498
    have h5 := b_pure (regions := regions) u9 499 _ (by decide) pu9 dec_499
    simpa only [instructionCycles, Nat.reduceAdd] using ((((h1.thenDo h2).thenDo h3).thenDo h4).thenDo h5)
  have hu10_mem : ∀ a, a < 2 ^ 64 →
      rdW u10 a =
        if a = sb + 536 then rdW s (sb + 504)
        else if a = sb + 528 then rdW s (sb + 496)
        else if a = sb + 520 then rdW s (sb + 488)
        else if a = sb + 512 then rdW s (sb + 480)
        else rdW s a := by
    intro a ha
    have hsd' : ∀ (st : State) (o1 o2 : Nat) (b : Nat),
        b < 2 ^ 64 → st.getReg .x27 = BitVec.ofNat 64 sb →
        o1 < 2048 → o2 < 2048 → o1 + 8 ≤ SCRATCH_BYTES → o2 + 8 ≤ SCRATCH_BYTES →
        rdW (execInstrBr (execInstrBr st (.LD .x5 .x27 (BitVec.ofNat 12 o1))) (.SD .x27 .x5 (BitVec.ofNat 12 o2))) b =
          if b = sb + o2 then rdW st (sb + o1) else rdW st b := by
      intro st o1 o2 b hb h27 ho1' ho2' ho1b ho2b
      have ha1 : st.getReg .x27 + signExtend12 (BitVec.ofNat 12 o1) = BitVec.ofNat 64 (sb + o1) := by
        rw [h27]; exact bv64_add_off sb o1 (by unfold SCRATCH_BYTES at ho1b; omega) ho1'
      have ha2 : (execInstrBr st (.LD .x5 .x27 (BitVec.ofNat 12 o1))).getReg .x27 + signExtend12 (BitVec.ofNat 12 o2) = BitVec.ofNat 64 (sb + o2) := by
        rw [getReg_exec_ld_ne st .x5 .x27 (BitVec.ofNat 12 o1) .x27 (by decide), h27]; exact bv64_add_off sb o2 (by unfold SCRATCH_BYTES at ho2b; omega) ho2'
      rw [rdW_exec_sd _ .x27 .x5 (BitVec.ofNat 12 o2) (sb + o2) b ha2 (by unfold SCRATCH_BYTES at ho2b; omega) hb,
        b_ld_val st .x5 .x27 (BitVec.ofNat 12 o1) (sb + o1) ha1 (by decide), rdW_of_mem_eq' (mem_exec_ld' ..)]
    have hm1 := rdW_of_mem_eq' hu1_mem
    have h3m : ∀ b, b < 2 ^ 64 → rdW u3 b = if b = sb + 512 then rdW s (sb + 480) else rdW s b := fun b hb => by
      have h := hsd' u1 480 512 b hb hu1_27 (by decide) (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)
      change rdW u3 b = _ at h; rwa [hm1, hm1] at h
    have h5m : ∀ b, b < 2 ^ 64 → rdW u5 b = if b = sb + 520 then rdW s (sb + 488) else if b = sb + 512 then rdW s (sb + 480) else rdW s b := fun b hb => by
      have h := hsd' u3 488 520 b hb ((getReg_exec_sd' ..).trans ((getReg_exec_ld_ne u1 .x5 .x27 480 .x27 (by decide)).trans hu1_27))
        (by decide) (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)
      change rdW u5 b = _ at h
      have h488 : rdW u3 (sb + 488) = rdW s (sb + 488) := by rw [h3m _ (by omega), ite_eq_right (by omega)]
      rw [h, h488, h3m b hb]
    have h7m : ∀ b, b < 2 ^ 64 → rdW u7 b = if b = sb + 528 then rdW s (sb + 496) else if b = sb + 520 then rdW s (sb + 488) else if b = sb + 512 then rdW s (sb + 480) else rdW s b := fun b hb => by
      have h := hsd' u5 496 528 b hb ((getReg_exec_sd' ..).trans ((getReg_exec_ld_ne u3 .x5 .x27 488 .x27 (by decide)).trans ((getReg_exec_sd' ..).trans ((getReg_exec_ld_ne u1 .x5 .x27 480 .x27 (by decide)).trans hu1_27))))
        (by decide) (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)
      change rdW u7 b = _ at h
      have h496 : rdW u5 (sb + 496) = rdW s (sb + 496) := by rw [h5m _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h, h496, h5m b hb]
    have h9m : rdW u9 a = if a = sb + 536 then rdW s (sb + 504) else if a = sb + 528 then rdW s (sb + 496) else if a = sb + 520 then rdW s (sb + 488) else if a = sb + 512 then rdW s (sb + 480) else rdW s a := by
      have h := hsd' u7 504 536 a ha ((getReg_exec_sd' ..).trans ((getReg_exec_ld_ne u5 .x5 .x27 496 .x27 (by decide)).trans ((getReg_exec_sd' ..).trans ((getReg_exec_ld_ne u3 .x5 .x27 488 .x27 (by decide)).trans ((getReg_exec_sd' ..).trans ((getReg_exec_ld_ne u1 .x5 .x27 480 .x27 (by decide)).trans hu1_27))))))
        (by decide) (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)
      change rdW u9 a = _ at h
      have h504 : rdW u7 (sb + 504) = rdW s (sb + 504) := by rw [h7m _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h, h504, h7m a ha]
    exact (rdW_of_mem_eq' (mem_exec_jalr' ..) a).trans h9m
  have hu10_bx : HasBestX u10 sb k x := by
    constructor
    · intro j
      have hj := j.isLt
      rw [hu10_mem (bestxAddr sb j.val) (by unfold bestxAddr; omega)]
      have : (if bestxAddr sb j.val = sb + 536 then rdW s (sb + 504)
        else if bestxAddr sb j.val = sb + 528 then rdW s (sb + 496)
        else if bestxAddr sb j.val = sb + 520 then rdW s (sb + 488)
        else if bestxAddr sb j.val = sb + 512 then rdW s (sb + 480)
        else rdW s (bestxAddr sb j.val)) = rdW s (xAddr sb j.val) := by
        have hj4 : j.val < 4 := by omega
        unfold bestxAddr xAddr
        interval_cases j.val
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_left (by omega)]
      rw [this]; exact hX.1 j
    · intro j hj h4
      rw [hu10_mem (bestxAddr sb j) (by unfold bestxAddr; omega)]
      have : (if bestxAddr sb j = sb + 536 then rdW s (sb + 504)
        else if bestxAddr sb j = sb + 528 then rdW s (sb + 496)
        else if bestxAddr sb j = sb + 520 then rdW s (sb + 488)
        else if bestxAddr sb j = sb + 512 then rdW s (sb + 480)
        else rdW s (bestxAddr sb j)) = rdW s (xAddr sb j) := by
        unfold bestxAddr xAddr
        interval_cases j
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_left (by omega)]
      rw [this]; exact hX.2 j hj h4
  have hu10_18 : u10.getReg .x18 = BitVec.ofInt 64 (qform G x) := by
    rw [getReg_exec_jalr_x0', getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ (by decide),
      getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ (by decide),
      getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ (by decide),
      getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ (by decide), hu1_18]
  have hu10_r : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 →
      r ≠ .x28 → r ≠ .x31 → r ≠ .x18 → u10.getReg r = s.getReg r := by
    intro r h5 h6 h7 h10 h14 h15 h28 h31 h18
    rw [getReg_exec_jalr_x0', getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ h5.symm,
      getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ h5.symm,
      getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ h5.symm,
      getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ h5.symm]
    exact hu1_r r h5 h6 h7 h10 h14 h15 h28 h31 h18
  have hu10_pc : u10.pc = (s.getReg .x1) &&& ~~~(1#64) := by
    dsimp only [u10, execInstrBr, MachineState.setPC]
    have h1 : u9.getReg .x1 = s.getReg .x1 := by
      rw [getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ (by decide),
        getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ (by decide),
        getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ (by decide),
        getReg_exec_sd', getReg_exec_ld_ne _ _ _ _ _ (by decide)]
      exact hu1_r .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [h1]; simp [signExtend12]
  exact ⟨u10, r_cp, hu10_pc, hu10_bx, hu10_18, hu10_r,
    fun a ha ho => by rw [hu10_mem a ha]; repeat rw [ite_eq_right (by omega)]⟩

/-- `try_x` (`idx = 456..499`): if `x ≠ 0` and `qform G x < s2`, sets `s2 := qform G x` and `BESTX := X`. -/
theorem run_try_x {regions : MemoryRegions} {p k sb : Nat}
    {G : Matrix (Fin k) (Fin k) Int} {x bestx : Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 456))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hG : HasG s sb k G) (hX : HasX s sb k x) (hBX : HasBestX s sb k bestx)
    (hGbd : ∀ i j : Fin k, |G i j| ≤ 2 ^ 37)
    (hxbd : ∀ j : Fin k, |x j| ≤ 5)
    (hs2 : s.getReg .x18 = BitVec.ofInt 64 (qform G bestx))
    (hbx_bd : |qform G bestx| < 2 ^ 63) :
    ∃ (bestx' : Fin k → Int) (s' : State),
      GuardedRunsLe regions image s s' 350 350 ∧
      s'.pc = (s.getReg .x1) &&& ~~~(1#64) ∧
      HasBestX s' sb k bestx' ∧
      s'.getReg .x18 = BitVec.ofInt 64 (qform G bestx') ∧
      (bestx' = bestx ∨ (x ≠ 0 ∧ qform G x < qform G bestx ∧ bestx' = x)) ∧
      (x ≠ 0 → qform G bestx' ≤ qform G x) ∧
      qform G bestx' ≤ qform G bestx ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 →
        r ≠ .x28 → r ≠ .x31 → r ≠ .x18 → s'.getReg r = s.getReg r) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 512 ∨ sb + 544 ≤ a) → rdW s' a = rdW s a) := by
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align; have hsbb := hsb.sb_eq
  -- 456..457: t0 := 0, t1 := 0
  let s1 := execInstrBr s (.ADDI .x5 .x0 0)
  let s2 := execInstrBr s1 (.ADDI .x6 .x0 0)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 457) := (pc_exec_addi' ..).trans (b_pc_adv s 456 hpc)
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 458) := (pc_exec_addi' ..).trans (b_pc_adv s1 457 p1)
  have r_pre : GuardedRuns regions image s s2 2 2 :=
    (b_pure (regions := regions) s 456 _ (by decide) hpc dec_456).thenDo
      (b_pure (regions := regions) s1 457 _ (by decide) p1 dec_457)
  -- `tx_nz` loop (`458..464`): computes `t1 = OR_{j < k} X[j]`
  have hnz_loop : ∀ (rem j : Nat) (st : State),
      k - j = rem → j ≤ k →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 458) →
      st.getReg .x5 = BitVec.ofNat 64 j →
      st.getReg .x26 = BitVec.ofNat 64 k →
      st.getReg .x27 = BitVec.ofNat 64 sb →
      (st.getReg .x6 = 0#64 ↔ ∀ u : Fin k, u.val < j → x u = 0) →
      st.mem = s.mem →
      (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → st.getReg r = s.getReg r) →
      ∃ st', GuardedRunsLe regions image st st' (rem * 7 + 1) (rem * 7 + 1) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 465) ∧
        (st'.getReg .x6 = 0#64 ↔ x = 0) ∧
        st'.mem = s.mem ∧
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → st'.getReg r = s.getReg r) := by
    intro rem
    induction rem with
    | zero =>
      intro j st hrem hjk hpc' h5 h26 h27 hiff hm' hr'
      have hj_eq : j = k := by omega
      subst j
      let st1 := execInstrBr st (.BGE .x5 .x26 28)
      have hge : ¬(st.getReg .x5).slt (st.getReg .x26) := by
        rw [h5, h26, BitVec.slt, bv64_toInt_ofNat_lt' k (by omega)]; simp only [decide_eq_true_eq]; omega
      have hp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 465) := by
        dsimp only [st1, execInstrBr]; rw [ite_eq_left hge]; simp only [MachineState.setPC, hpc']; exact pc_bge_458_465
      have hst1_r : ∀ r, st1.getReg r = st.getReg r := fun r => getReg_exec_bge' st .x5 .x26 28 r
      have hiff' : st1.getReg .x6 = 0#64 ↔ x = 0 := by
        rw [hst1_r .x6, hiff]
        exact ⟨fun h => funext fun u => h u u.isLt, fun h u _ => congrFun h u⟩
      exact ⟨st1, (GuardedRunsLe.of_exact (b_pure (regions := regions) st 458 _ (by decide) hpc' dec_458)).mono
        (by omega) (by simp [instructionCycles]), hp1, hiff', (mem_exec_bge' ..).trans hm',
        fun r h5' h6' h7' h28' => (hst1_r r).trans (hr' r h5' h6' h7' h28')⟩
    | succ m ih =>
      intro j st hrem hjk hpc' h5 h26 h27 hiff hm' hr'
      have hj_lt : j < k := by omega
      let a1 := execInstrBr st (.BGE .x5 .x26 28)
      have hslt : (st.getReg .x5).slt (st.getReg .x26) = true := by
        rw [h5, h26]; simp only [BitVec.slt, decide_eq_true_eq]
        rw [bv64_toInt_ofNat_lt' j (by omega), bv64_toInt_ofNat_lt' k (by omega)]; omega
      have pa1 : a1.pc = BitVec.ofNat 64 (4096 + 4 * 459) := by
        dsimp only [a1, execInstrBr]; rw [ite_eq_right (not_not.mpr hslt)]; exact b_pc_adv st 458 hpc'
      let a2 := execInstrBr a1 (.SLLI .x7 .x5 3)
      let a3 := execInstrBr a2 (.ADD .x7 .x27 .x7)
      let a4 := execInstrBr a3 (.LD .x28 .x7 480)
      let a5 := execInstrBr a4 (.OR .x6 .x6 .x28)
      let a6 := execInstrBr a5 (.ADDI .x5 .x5 1)
      let a7 := execInstrBr a6 (.JAL .x0 2097128)
      have pa2 : a2.pc = BitVec.ofNat 64 (4096 + 4 * 460) := (pc_exec_slli' ..).trans (b_pc_adv a1 459 pa1)
      have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * 461) := (pc_exec_add' ..).trans (b_pc_adv a2 460 pa2)
      have pa4 : a4.pc = BitVec.ofNat 64 (4096 + 4 * 462) := (pc_exec_ld' ..).trans (b_pc_adv a3 461 pa3)
      have pa5 : a5.pc = BitVec.ofNat 64 (4096 + 4 * 463) := (pc_exec_or' ..).trans (b_pc_adv a4 462 pa4)
      have pa6 : a6.pc = BitVec.ofNat 64 (4096 + 4 * 464) := (pc_exec_addi' ..).trans (b_pc_adv a5 463 pa5)
      have ha3_7 : a3.getReg .x7 + signExtend12 480 = BitVec.ofNat 64 (xAddr sb j) := by
        have h1_5 : a1.getReg .x5 = BitVec.ofNat 64 j := (getReg_exec_bge' ..).trans h5
        have h1_27 : a1.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_bge' ..).trans h27
        have h2_27 : a2.getReg .x27 = BitVec.ofNat 64 sb := (gr_pc_ne (by decide)).trans h1_27
        have hv2 : a2.getReg .x7 = a1.getReg .x5 <<< (3#6).toNat := gr_pc_eq (by decide)
        have hv3 : a3.getReg .x7 = a2.getReg .x27 + a2.getReg .x7 := gr_pc_eq (by decide)
        have h7 : a3.getReg .x7 = BitVec.ofNat 64 (sb + 8 * j) := by
          rw [hv3, hv2, h2_27, h1_5, show (3#6).toNat = 3 by decide, bv64_slli_lt' j 3 (by decide) (by omega), bv64_add_nat]
          congr 1; omega
        rw [h7]; exact (bv64_add_off (sb + 8 * j) 480 (by omega) (by decide)).trans (congrArg (BitVec.ofNat 64) (by unfold xAddr; omega))
      have r_it := ((((((b_pure (regions := regions) st 458 _ (by decide) hpc' dec_458).thenDo
        (b_pure (regions := regions) a1 459 _ (by decide) pa1 dec_459)).thenDo
        (b_pure (regions := regions) a2 460 _ (by decide) pa2 dec_460)).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pa3 dec_461 ha3_7
          (by unfold MEMORY_BYTES; unfold xAddr; omega) (by unfold xAddr; omega)
          (by rw [hsbb, show xAddr (scratchBase p k) j = scratchBase p k + (480 + 8 * j) by unfold xAddr; omega]
              exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
        (b_pure (regions := regions) a4 462 _ (by decide) pa4 dec_462)).thenDo
        (b_pure (regions := regions) a5 463 _ (by decide) pa5 dec_463)).thenDo
        (b_pure (regions := regions) a6 464 _ (by decide) pa6 dec_464)
      have pa7 : a7.pc = BitVec.ofNat 64 (4096 + 4 * 458) := by
        dsimp only [a7, execInstrBr, MachineState.setPC]; rw [pa6]; exact pc_jal_464_458
      have ha3_mem : a3.mem = s.mem := by
        rw [mem_exec_add', mem_exec_slli', mem_exec_bge', hm']
      have h28_eq : a4.getReg .x28 = rdW s (xAddr sb j) := by
        rw [b_ld_val a3 .x28 .x7 480 (xAddr sb j) ha3_7 (by decide), rdW_of_mem_eq' ha3_mem]
      have hiff_next : a7.getReg .x6 = 0#64 ↔ ∀ u : Fin k, u.val < j + 1 → x u = 0 := by
        have h6 : a7.getReg .x6 = st.getReg .x6 ||| rdW s (xAddr sb j) := by
          rw [getReg_exec_jal_x0', getReg_exec_addi_ne' _ _ _ _ (by decide),
            show a5.getReg .x6 = a4.getReg .x6 ||| a4.getReg .x28 from gr_pc_eq (by decide),
            h28_eq, getReg_exec_ld_ne _ _ _ _ _ (by decide),
            getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide), getReg_exec_bge']
        rw [h6]
        have hor0 : st.getReg .x6 ||| rdW s (xAddr sb j) = 0#64 ↔
            st.getReg .x6 = 0#64 ∧ rdW s (xAddr sb j) = 0#64 := by
          constructor
          · intro h
            have ht := congrArg BitVec.toNat h
            rw [BitVec.toNat_or, BitVec.toNat_zero, Nat.or_eq_zero_iff] at ht
            exact ⟨BitVec.eq_of_toNat_eq ht.1, BitVec.eq_of_toNat_eq ht.2⟩
          · rintro ⟨ha, hb⟩; simp [ha, hb]
        have hxj0 : rdW s (xAddr sb j) = 0#64 ↔ x ⟨j, hj_lt⟩ = 0 := by
          constructor
          · intro h; rw [← hX.1 ⟨j, hj_lt⟩, h]; simp
          · intro h; exact rdW_eq_of_toInt_zero (by rw [hX.1 ⟨j, hj_lt⟩, h])
        rw [hor0, hiff, hxj0]
        constructor
        · rintro ⟨hprev, hj0⟩ u hu
          by_cases hlt : u.val < j
          · exact hprev u hlt
          · have : u = ⟨j, hj_lt⟩ := Fin.ext (by dsimp only; omega); subst this; exact hj0
        · intro hall
          exact ⟨fun u hu => hall u (by omega), hall ⟨j, hj_lt⟩ (by dsimp only; omega)⟩
      have ha7_5 : a7.getReg .x5 = BitVec.ofNat 64 (j + 1) := by
        rw [getReg_exec_jal_x0',
          show a6.getReg .x5 = a5.getReg .x5 + signExtend12 1 from gr_pc_eq (by decide),
          getReg_exec_or_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
          getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide), getReg_exec_bge',
          h5, bv64_sext_1]
        exact (BitVec.ofNat_add j 1).symm
      have ha7_r : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → a7.getReg r = s.getReg r := by
        intro r h5' h6' h7' h28'
        rw [getReg_exec_jal_x0', getReg_exec_addi_ne' _ _ _ _ h5'.symm, getReg_exec_or_ne' _ _ _ _ h6'.symm,
          getReg_exec_ld_ne _ _ _ _ _ h28'.symm,
          getReg_exec_add_ne' _ _ _ _ h7'.symm, getReg_exec_slli_ne' _ _ _ _ h7'.symm, getReg_exec_bge']
        exact hr' r h5' h6' h7' h28'
      have ha7_mem : a7.mem = s.mem := by
        rw [mem_exec_jal', mem_exec_addi', mem_exec_or', mem_exec_ld', ha3_mem]
      obtain ⟨st', r_rest, pst', hiff', hm_f, hr_f⟩ :=
        ih (j + 1) a7 (by omega) (by omega) pa7 ha7_5
          (ha7_r .x26 (by decide) (by decide) (by decide) (by decide) |>.trans hs10)
          (ha7_r .x27 (by decide) (by decide) (by decide) (by decide) |>.trans hs11)
          hiff_next ha7_mem ha7_r
      exact ⟨st', ((GuardedRunsLe.of_exact r_it).thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
        pst', hiff', hm_f, hr_f⟩
  obtain ⟨s3, r_nz, p3, hs3_iff, hm3, hr3⟩ :=
    hnz_loop k 0 s2 (by omega) (by omega) p2
      (by rw [getReg_exec_addi_ne' _ _ _ _ (by decide), show s1.getReg .x5 = s.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0']; decide)
      (by rw [getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_addi_ne' _ _ _ _ (by decide), hs10])
      (by rw [getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_addi_ne' _ _ _ _ (by decide), hs11])
      (by rw [show s2.getReg .x6 = s1.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0']
          constructor
          · intro _ u hu; omega
          · intro _; decide)
      ((mem_exec_addi' ..).trans (mem_exec_addi' ..))
      (fun r h5 h6 _ _ => by rw [getReg_exec_addi_ne' _ _ _ _ h6.symm, getReg_exec_addi_ne' _ _ _ _ h5.symm])
  -- Branch at 465: `BEQ x6 x0 136`
  by_cases hxz : x = 0
  · let s4 := execInstrBr s3 (.BEQ .x6 .x0 136)
    have hbeq : (s3.getReg .x6 == s3.getReg .x0) = true := beq_iff_eq.mpr ((hs3_iff.mpr hxz).trans (getReg_x0' s3).symm)
    have r465 := b_pure (regions := regions) s3 465 _ (by decide) p3 dec_465
    let s5 := execInstrBr s4 (.JALR .x0 .x1 0)
    have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 499) := by
      dsimp only [s4, execInstrBr]; rw [ite_eq_left hbeq]; simp only [MachineState.setPC, p3]; exact pc_beq_465_499
    have r499 := b_pure (regions := regions) s4 499 _ (by decide) p4 dec_499
    have hs4_r : ∀ r, s4.getReg r = s3.getReg r := fun r => getReg_exec_beq' s3 .x6 .x0 136 r
    have hs4_mem : s4.mem = s.mem := (mem_exec_beq' ..).trans hm3
    have hs5_mem : s5.mem = s.mem := (mem_exec_jalr' ..).trans hs4_mem
    have p5 : s5.pc = (s.getReg .x1) &&& ~~~(1#64) := by
      dsimp only [s5, execInstrBr, MachineState.setPC]
      rw [hs4_r .x1, hr3 .x1 (by decide) (by decide) (by decide) (by decide)]
      simp [signExtend12]
    have hm5 : ∀ a, a < 2 ^ 64 → (a < sb + 512 ∨ sb + 544 ≤ a) → rdW s5 a = rdW s a :=
      fun a _ _ => rdW_of_mem_eq' hs5_mem a
    have htot := (((GuardedRunsLe.of_exact r_pre).thenDo r_nz).thenDo (GuardedRunsLe.of_exact r465)).thenDo (GuardedRunsLe.of_exact r499)
    refine ⟨bestx, s5, htot.mono (by omega) (by simp only [instructionCycles]; omega), p5,
      hBX.of_eq hk.2 (fun a _ _ => rdW_of_mem_eq' hs5_mem a),
      by rw [getReg_exec_jalr_x0', hs4_r .x18, hr3 .x18 (by decide) (by decide) (by decide) (by decide), hs2],
      Or.inl rfl, fun h => (h hxz).elim, le_rfl,
      fun r h5 h6 h7 _ _ _ h28 _ _ => by rw [getReg_exec_jalr_x0', hs4_r r]; exact hr3 r h5 h6 h7 h28, hm5⟩
  · -- `x ≠ 0`: fall through 465 to 466..488
    let s4 := execInstrBr s3 (.BEQ .x6 .x0 136)
    have hne : (s3.getReg .x6 == s3.getReg .x0) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hxz (hs3_iff.mp (h.trans (getReg_x0' s3))))
    have p4' : s4.pc = BitVec.ofNat 64 (4096 + 4 * 466) := by
      dsimp only [s4, execInstrBr]; rw [ite_eq_right (by simp [hne])]; exact b_pc_adv s3 465 p3
    let s5 := execInstrBr s4 (.ADDI .x31 .x0 0)
    let s6 := execInstrBr s5 (.ADDI .x5 .x0 0)
    have p5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 467) := (pc_exec_addi' ..).trans (b_pc_adv s4 466 p4')
    have p6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 468) := (pc_exec_addi' ..).trans (b_pc_adv s5 467 p5)
    have r_fall := ((b_pure (regions := regions) s3 465 _ (by decide) p3 dec_465).thenDo
      (b_pure (regions := regions) s4 466 _ (by decide) p4' dec_466)).thenDo
      (b_pure (regions := regions) s5 467 _ (by decide) p5 dec_467)
    -- Double loop `tx_a` (`468..488`) computing `t6 = ∑_{a<k} ∑_{b<k} x a * x b * G a b`
    let qPart : Nat → Int := fun a =>
      ∑ u ∈ Finset.univ.filter (fun u : Fin k => u.val < a), ∑ v : Fin k, x u * x v * G u v
    have hterm_q : ∀ (u v : Fin k), |x u * x v * G u v| ≤ 25 * 2 ^ 37 := by
      intro u v
      have h1 : |x u * x v| ≤ 25 := by
        rw [abs_mul]; nlinarith [hxbd u, hxbd v, abs_nonneg (x u), abs_nonneg (x v)]
      rw [abs_mul]
      exact mul_le_mul h1 (hGbd u v) (abs_nonneg _) (by positivity)
    have hinner : ∀ (rem b a : Nat) (st : State) (acc : Int) (hak : a < k),
        k - b = rem → b ≤ k →
        st.pc = BitVec.ofNat 64 (4096 + 4 * 473) →
        st.getReg .x5 = BitVec.ofNat 64 a →
        st.getReg .x6 = BitVec.ofNat 64 b →
        st.getReg .x10 = BitVec.ofInt 64 (x ⟨a, hak⟩) →
        st.getReg .x26 = BitVec.ofNat 64 k →
        st.getReg .x27 = BitVec.ofNat 64 sb →
        st.getReg .x31 = BitVec.ofInt 64 acc →
        |acc| ≤ (a * k + b : Nat) * (25 * 2 ^ 37) →
        st.mem = s.mem →
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x31 →
          st.getReg r = s.getReg r) →
        let acc' := acc + ∑ v ∈ Finset.univ.filter (fun v : Fin k => b ≤ v.val), x ⟨a, hak⟩ * x v * G ⟨a, hak⟩ v
        ∃ st', GuardedRunsLe regions image st st' (rem * 14 + 1) (rem * 16 + 1) ∧
          st'.pc = BitVec.ofNat 64 (4096 + 4 * 487) ∧
          st'.getReg .x5 = BitVec.ofNat 64 a ∧
          st'.getReg .x31 = BitVec.ofInt 64 acc' ∧
          st'.mem = s.mem ∧
          (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x31 →
            st'.getReg r = s.getReg r) := by
      intro rem
      induction rem with
      | zero =>
        intro b a st acc hak hrem hbk hpc' h5 h6 h10 h26 h27 h31 hacc hm' hr'
        have hb_eq : b = k := by omega
        subst b
        let st1 := execInstrBr st (.BGE .x6 .x26 56)
        have hge : ¬(st.getReg .x6).slt (st.getReg .x26) := by
          rw [h6, h26, BitVec.slt, bv64_toInt_ofNat_lt' k (by omega)]; simp only [decide_eq_true_eq, lt_self_iff_false, not_false_eq_true]
        have hp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 487) := by
          dsimp only [st1, execInstrBr]; rw [ite_eq_left hge]; simp only [MachineState.setPC, hpc']; exact pc_bge_473_487
        have hst1_r : ∀ r, st1.getReg r = st.getReg r := fun r => getReg_exec_bge' st .x6 .x26 56 r
        have hsum0 : (∑ v ∈ Finset.univ.filter (fun v : Fin k => k ≤ v.val), x ⟨a, hak⟩ * x v * G ⟨a, hak⟩ v) = 0 := by
          have : Finset.univ.filter (fun v : Fin k => k ≤ v.val) = ∅ := by ext v; simp
          simp [this]
        exact ⟨st1, (GuardedRunsLe.of_exact (b_pure (regions := regions) st 473 _ (by decide) hpc' dec_473)).mono
          (by omega) (by simp [instructionCycles]), hp1, (hst1_r .x5).trans h5,
          by rw [hst1_r .x31]; simpa [hsum0] using h31, (mem_exec_bge' ..).trans hm',
          fun r h5' h6' h7' h10' h14' h15' h28' h31' => (hst1_r r).trans (hr' r h5' h6' h7' h10' h14' h15' h28' h31')⟩
      | succ m ih =>
        intro b a st acc hak hrem hbk hpc' h5 h6 h10 h26 h27 h31 hacc hm' hr'
        have hblt : b < k := by omega
        let t1 := execInstrBr st (.BGE .x6 .x26 56)
        have hslt : (st.getReg .x6).slt (st.getReg .x26) = true := by
          rw [h6, h26]; simp only [BitVec.slt, decide_eq_true_eq]
          rw [bv64_toInt_ofNat_lt' b (by omega), bv64_toInt_ofNat_lt' k (by omega)]; omega
        have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 474) := by
          dsimp only [t1, execInstrBr]; rw [ite_eq_right (not_not.mpr hslt)]; exact b_pc_adv st 473 hpc'
        let t2 := execInstrBr t1 (.SLLI .x7 .x6 3)
        let t3 := execInstrBr t2 (.ADD .x7 .x27 .x7)
        let t4 := execInstrBr t3 (.LD .x14 .x7 480)
        let t5 := execInstrBr t4 (.MUL .x14 .x10 .x14)
        let t6 := execInstrBr t5 (.SLLI .x7 .x5 2)
        let t7 := execInstrBr t6 (.ADD .x7 .x7 .x6)
        let t8 := execInstrBr t7 (.SLLI .x7 .x7 3)
        let t9 := execInstrBr t8 (.ADD .x7 .x27 .x7)
        let t10 := execInstrBr t9 (.LD .x15 .x7 0)
        let t11 := execInstrBr t10 (.MUL .x14 .x14 .x15)
        let t12 := execInstrBr t11 (.ADD .x31 .x31 .x14)
        let t13 := execInstrBr t12 (.ADDI .x6 .x6 1)
        let t14 := execInstrBr t13 (.JAL .x0 2097100)
        have pt2 : t2.pc = BitVec.ofNat 64 (4096 + 4 * 475) := (pc_exec_slli' ..).trans (b_pc_adv t1 474 pt1)
        have pt3 : t3.pc = BitVec.ofNat 64 (4096 + 4 * 476) := (pc_exec_add' ..).trans (b_pc_adv t2 475 pt2)
        have pt4 : t4.pc = BitVec.ofNat 64 (4096 + 4 * 477) := (pc_exec_ld' ..).trans (b_pc_adv t3 476 pt3)
        have pt5 : t5.pc = BitVec.ofNat 64 (4096 + 4 * 478) := (pc_exec_mul' ..).trans (b_pc_adv t4 477 pt4)
        have pt6 : t6.pc = BitVec.ofNat 64 (4096 + 4 * 479) := (pc_exec_slli' ..).trans (b_pc_adv t5 478 pt5)
        have pt7 : t7.pc = BitVec.ofNat 64 (4096 + 4 * 480) := (pc_exec_add' ..).trans (b_pc_adv t6 479 pt6)
        have pt8 : t8.pc = BitVec.ofNat 64 (4096 + 4 * 481) := (pc_exec_slli' ..).trans (b_pc_adv t7 480 pt7)
        have pt9 : t9.pc = BitVec.ofNat 64 (4096 + 4 * 482) := (pc_exec_add' ..).trans (b_pc_adv t8 481 pt8)
        have pt10 : t10.pc = BitVec.ofNat 64 (4096 + 4 * 483) := (pc_exec_ld' ..).trans (b_pc_adv t9 482 pt9)
        have pt11 : t11.pc = BitVec.ofNat 64 (4096 + 4 * 484) := (pc_exec_mul' ..).trans (b_pc_adv t10 483 pt10)
        have pt12 : t12.pc = BitVec.ofNat 64 (4096 + 4 * 485) := (pc_exec_add' ..).trans (b_pc_adv t11 484 pt11)
        have pt13 : t13.pc = BitVec.ofNat 64 (4096 + 4 * 486) := (pc_exec_addi' ..).trans (b_pc_adv t12 485 pt12)
        have ht1_r : ∀ r, t1.getReg r = st.getReg r := fun r => getReg_exec_bge' st .x6 .x26 56 r
        have ha476 : t3.getReg .x7 + signExtend12 480 = BitVec.ofNat 64 (xAddr sb b) := by
          have hv2 : t2.getReg .x7 = t1.getReg .x6 <<< (3#6).toNat := gr_pc_eq (by decide)
          have hv3 : t3.getReg .x7 = t2.getReg .x27 + t2.getReg .x7 := gr_pc_eq (by decide)
          have h2_27 : t2.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_slli_ne' _ _ _ _ (by decide)).trans ((ht1_r .x27).trans h27)
          have h1_6 : t1.getReg .x6 = BitVec.ofNat 64 b := (ht1_r .x6).trans h6
          have h7 : t3.getReg .x7 = BitVec.ofNat 64 (sb + 8 * b) := by
            rw [hv3, hv2, h2_27, h1_6, show (3#6).toNat = 3 by decide, bv64_slli_lt' b 3 (by decide) (by omega), bv64_add_nat]
            congr 1; omega
          rw [h7]; exact (bv64_add_off (sb + 8 * b) 480 (by omega) (by decide)).trans (congrArg (BitVec.ofNat 64) (by unfold xAddr; omega))
        have ha482 : t9.getReg .x7 + signExtend12 0 = BitVec.ofNat 64 (gAddr sb a b) := by
          have h5_5 : t5.getReg .x5 = BitVec.ofNat 64 a := by
            rw [getReg_exec_mul_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
              getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide), ht1_r .x5, h5]
          have h6_6 : t6.getReg .x6 = BitVec.ofNat 64 b := by
            rw [getReg_exec_slli_ne' _ _ _ _ (by decide), getReg_exec_mul_ne' _ _ _ _ (by decide),
              getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
              getReg_exec_slli_ne' _ _ _ _ (by decide), ht1_r .x6, h6]
          have h8_27 : t8.getReg .x27 = BitVec.ofNat 64 sb := by
            rw [getReg_exec_slli_ne' _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
              getReg_exec_slli_ne' _ _ _ _ (by decide), getReg_exec_mul_ne' _ _ _ _ (by decide),
              getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
              getReg_exec_slli_ne' _ _ _ _ (by decide), ht1_r .x27, h27]
          have hv6 : t6.getReg .x7 = t5.getReg .x5 <<< (2#6).toNat := gr_pc_eq (by decide)
          have hv7 : t7.getReg .x7 = t6.getReg .x7 + t6.getReg .x6 := gr_pc_eq (by decide)
          have hv8 : t8.getReg .x7 = t7.getReg .x7 <<< (3#6).toNat := gr_pc_eq (by decide)
          have hv9 : t9.getReg .x7 = t8.getReg .x27 + t8.getReg .x7 := gr_pc_eq (by decide)
          have h7 : t9.getReg .x7 = BitVec.ofNat 64 (sb + 8 * (4 * a + b)) := by
            rw [hv9, hv8, hv7, hv6, h8_27, h5_5, h6_6,
              show (2#6).toNat = 2 by decide, show (3#6).toNat = 3 by decide,
              bv64_slli_lt' a 2 (by decide) (by omega), bv64_add_nat,
              bv64_slli_lt' (a * 2 ^ 2 + b) 3 (by decide) (by omega), bv64_add_nat]
            congr 1; omega
          rw [h7, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp [gAddr]
        have r_it := (((((((((((((b_pure (regions := regions) st 473 _ (by decide) hpc' dec_473).thenDo
          (b_pure (regions := regions) t1 474 _ (by decide) pt1 dec_474)).thenDo
          (b_pure (regions := regions) t2 475 _ (by decide) pt2 dec_475)).thenDo
          (GuardedRuns.step_ld (regions := regions) (by decide) pt3 dec_476 ha476
            (by unfold MEMORY_BYTES; unfold xAddr; omega) (by unfold xAddr; omega)
            (by rw [hsbb, show xAddr (scratchBase p k) b = scratchBase p k + (480 + 8 * b) by unfold xAddr; omega]
                exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
          (b_pure (regions := regions) t4 477 _ (by decide) pt4 dec_477)).thenDo
          (b_pure (regions := regions) t5 478 _ (by decide) pt5 dec_478)).thenDo
          (b_pure (regions := regions) t6 479 _ (by decide) pt6 dec_479)).thenDo
          (b_pure (regions := regions) t7 480 _ (by decide) pt7 dec_480)).thenDo
          (b_pure (regions := regions) t8 481 _ (by decide) pt8 dec_481)).thenDo
          (GuardedRuns.step_ld (regions := regions) (by decide) pt9 dec_482 ha482
            (by unfold MEMORY_BYTES; unfold gAddr; omega) (by unfold gAddr; omega)
            (by rw [hsbb, show gAddr (scratchBase p k) a b = scratchBase p k + 8 * (4 * a + b) by unfold gAddr; omega]
                exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
          (b_pure (regions := regions) t10 483 _ (by decide) pt10 dec_483)).thenDo
          (b_pure (regions := regions) t11 484 _ (by decide) pt11 dec_484)).thenDo
          (b_pure (regions := regions) t12 485 _ (by decide) pt12 dec_485)).thenDo
          (b_pure (regions := regions) t13 486 _ (by decide) pt13 dec_486)
        have pt14 : t14.pc = BitVec.ofNat 64 (4096 + 4 * 473) := by
          dsimp only [t14, execInstrBr, MachineState.setPC]; rw [pt13]; exact pc_jal_486_473
        have ht3_mem : t3.mem = s.mem := by rw [mem_exec_add', mem_exec_slli', mem_exec_bge', hm']
        have ht9_mem : t9.mem = s.mem := by
          rw [mem_exec_add', mem_exec_slli', mem_exec_add', mem_exec_slli', mem_exec_mul', mem_exec_ld', ht3_mem]
        have ht14_mem : t14.mem = s.mem := by
          rw [mem_exec_jal', mem_exec_addi', mem_exec_add', mem_exec_mul', mem_exec_ld', ht9_mem]
        have ht14_31 : t14.getReg .x31 = BitVec.ofInt 64 (acc + x ⟨a, hak⟩ * x ⟨b, hblt⟩ * G ⟨a, hak⟩ ⟨b, hblt⟩) := by
          have hxb : (t4.getReg .x14).toInt = x ⟨b, hblt⟩ := by
            rw [b_ld_val t3 .x14 .x7 480 (xAddr sb b) ha476 (by decide), rdW_of_mem_eq' ht3_mem]
            exact hX.1 ⟨b, hblt⟩
          have hxa : (t4.getReg .x10).toInt = x ⟨a, hak⟩ := by
            have : t4.getReg .x10 = BitVec.ofInt 64 (x ⟨a, hak⟩) := by
              rw [getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
                getReg_exec_slli_ne' _ _ _ _ (by decide), ht1_r .x10, h10]
            rw [this, bv64_toInt_ofInt_in _ (by have := abs_le.mp (hxbd ⟨a, hak⟩); omega) (by have := abs_le.mp (hxbd ⟨a, hak⟩); omega)]
          have hgab : (t10.getReg .x15).toInt = G ⟨a, hak⟩ ⟨b, hblt⟩ := by
            rw [b_ld_val t9 .x15 .x7 0 (gAddr sb a b) ha482 (by decide), rdW_of_mem_eq' ht9_mem]
            exact hG ⟨a, hak⟩ ⟨b, hblt⟩
          have hm1 : (t5.getReg .x14).toInt = x ⟨a, hak⟩ * x ⟨b, hblt⟩ := by
            change (t4.getReg .x10 * t4.getReg .x14).toInt = _
            have h1 := abs_le.mp (hxbd ⟨a, hak⟩); have h2 := abs_le.mp (hxbd ⟨b, hblt⟩)
            rw [bv64_mul_toInt_exact (by rw [hxa, hxb]; nlinarith) (by rw [hxa, hxb]; nlinarith), hxa, hxb]
          have hm2 : (t11.getReg .x14).toInt = x ⟨a, hak⟩ * x ⟨b, hblt⟩ * G ⟨a, hak⟩ ⟨b, hblt⟩ := by
            have h14' : (t10.getReg .x14).toInt = x ⟨a, hak⟩ * x ⟨b, hblt⟩ := by
              rw [getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
                getReg_exec_slli_ne' _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
                getReg_exec_slli_ne' _ _ _ _ (by decide), hm1]
            change (t10.getReg .x14 * t10.getReg .x15).toInt = _
            have htq := abs_le.mp (hterm_q ⟨a, hak⟩ ⟨b, hblt⟩)
            rw [bv64_mul_toInt_exact (by rw [h14', hgab]; omega) (by rw [h14', hgab]; omega), h14', hgab]
          have hmul : a * k + b ≤ 15 := by
            have h1 : a ≤ 3 := by omega
            have h2 : k ≤ 4 := hk.2
            have h3 : b ≤ 3 := by omega
            nlinarith
          have hmulI : ((a * k + b : Nat) : Int) ≤ 15 := by exact_mod_cast hmul
          have hacc_abs : |acc| ≤ 15 * (25 * 2 ^ 37) :=
            hacc.trans (mul_le_mul_of_nonneg_right hmulI (by positivity))
          have ha' := abs_le.mp hacc_abs
          have ha31' : (t11.getReg .x31).toInt = acc := by
            have : t11.getReg .x31 = BitVec.ofInt 64 acc := by
              rw [getReg_exec_mul_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
                getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide),
                getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide),
                getReg_exec_mul_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
                getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide), ht1_r .x31, h31]
            rw [this, bv64_toInt_ofInt_in _ (by omega) (by omega)]
          have hadd' : (t12.getReg .x31).toInt = acc + x ⟨a, hak⟩ * x ⟨b, hblt⟩ * G ⟨a, hak⟩ ⟨b, hblt⟩ := by
            change (t11.getReg .x31 + t11.getReg .x14).toInt = _
            have htq := abs_le.mp (hterm_q ⟨a, hak⟩ ⟨b, hblt⟩)
            rw [bv64_add_toInt_exact (by rw [ha31', hm2]; omega) (by rw [ha31', hm2]; omega), ha31', hm2]
          have heq14 : t14.getReg .x31 = t12.getReg .x31 := by
            rw [getReg_exec_jal_x0', getReg_exec_addi_ne' _ _ _ _ (by decide)]
          rw [heq14]; apply BitVec.eq_of_toInt_eq
          have htq := abs_le.mp (hterm_q ⟨a, hak⟩ ⟨b, hblt⟩)
          rw [hadd', bv64_toInt_ofInt_in _ (by omega) (by omega)]
        have ht14_r : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x31 →
            t14.getReg r = s.getReg r := by
          intro r h5' h6' h7' h10' h14' h15' h28' h31'
          rw [getReg_exec_jal_x0', getReg_exec_addi_ne' _ _ _ _ h6'.symm, getReg_exec_add_ne' _ _ _ _ h31'.symm,
            getReg_exec_mul_ne' _ _ _ _ h14'.symm, getReg_exec_ld_ne _ _ _ _ _ h15'.symm,
            getReg_exec_add_ne' _ _ _ _ h7'.symm, getReg_exec_slli_ne' _ _ _ _ h7'.symm,
            getReg_exec_add_ne' _ _ _ _ h7'.symm, getReg_exec_slli_ne' _ _ _ _ h7'.symm,
            getReg_exec_mul_ne' _ _ _ _ h14'.symm, getReg_exec_ld_ne _ _ _ _ _ h14'.symm,
            getReg_exec_add_ne' _ _ _ _ h7'.symm, getReg_exec_slli_ne' _ _ _ _ h7'.symm, ht1_r r]
          exact hr' r h5' h6' h7' h10' h14' h15' h28' h31'
        have ht14_5 : t14.getReg .x5 = BitVec.ofNat 64 a := by
          rw [getReg_exec_jal_x0', getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
            getReg_exec_mul_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
            getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide),
            getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide),
            getReg_exec_mul_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
            getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide), ht1_r .x5, h5]
        have ht14_10 : t14.getReg .x10 = BitVec.ofInt 64 (x ⟨a, hak⟩) := by
          rw [getReg_exec_jal_x0', getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
            getReg_exec_mul_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
            getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide),
            getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide),
            getReg_exec_mul_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
            getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide), ht1_r .x10, h10]
        have ht14_6 : t14.getReg .x6 = BitVec.ofNat 64 (b + 1) := by
          rw [getReg_exec_jal_x0',
            show t13.getReg .x6 = t12.getReg .x6 + signExtend12 1 from gr_pc_eq (by decide),
            getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_mul_ne' _ _ _ _ (by decide),
            getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
            getReg_exec_slli_ne' _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
            getReg_exec_slli_ne' _ _ _ _ (by decide), getReg_exec_mul_ne' _ _ _ _ (by decide),
            getReg_exec_ld_ne _ _ _ _ _ (by decide), getReg_exec_add_ne' _ _ _ _ (by decide),
            getReg_exec_slli_ne' _ _ _ _ (by decide), ht1_r .x6,
            h6, bv64_sext_1]
          exact (BitVec.ofNat_add b 1).symm
        have hacc_n : |acc + x ⟨a, hak⟩ * x ⟨b, hblt⟩ * G ⟨a, hak⟩ ⟨b, hblt⟩| ≤ (a * k + (b + 1) : Nat) * (25 * 2 ^ 37) := by
          have h1 := abs_add_le acc (x ⟨a, hak⟩ * x ⟨b, hblt⟩ * G ⟨a, hak⟩ ⟨b, hblt⟩)
          have h2 := hterm_q ⟨a, hak⟩ ⟨b, hblt⟩
          have hcast : ((a * k + (b + 1) : Nat) : Int) = ((a * k + b : Nat) : Int) + 1 := by push_cast; ring
          rw [hcast]; linarith
        obtain ⟨st', r_rest, pst', h5', h31', hm_f, hr_f⟩ :=
          ih (b + 1) a t14 (acc + x ⟨a, hak⟩ * x ⟨b, hblt⟩ * G ⟨a, hak⟩ ⟨b, hblt⟩) hak (by omega) (by omega) pt14
            ht14_5 ht14_6 ht14_10
            (ht14_r .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans hs10)
            (ht14_r .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans hs11)
            ht14_31 hacc_n ht14_mem ht14_r
        have hfil : Finset.univ.filter (fun v : Fin k => b ≤ v.val) =
            insert (⟨b, hblt⟩ : Fin k) (Finset.univ.filter (fun v : Fin k => b + 1 ≤ v.val)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnotmem : (⟨b, hblt⟩ : Fin k) ∉ Finset.univ.filter (fun v : Fin k => b + 1 ≤ v.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfil, Finset.sum_insert hnotmem] at *
        refine ⟨st', ((GuardedRunsLe.of_exact r_it).thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
          pst', h5', by simpa [add_assoc] using h31', hm_f, hr_f⟩
    have houter : ∀ (rem a : Nat) (st : State),
        k - a = rem → a ≤ k →
        st.pc = BitVec.ofNat 64 (4096 + 4 * 468) →
        st.getReg .x5 = BitVec.ofNat 64 a →
        st.getReg .x26 = BitVec.ofNat 64 k →
        st.getReg .x27 = BitVec.ofNat 64 sb →
        st.getReg .x31 = BitVec.ofInt 64 (qPart a) →
        st.mem = s.mem →
        (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x31 →
          st.getReg r = s.getReg r) →
        ∃ st', GuardedRunsLe regions image st st' (rem * 64 + 1) (rem * 72 + 1) ∧
          st'.pc = BitVec.ofNat 64 (4096 + 4 * 489) ∧
          st'.getReg .x31 = BitVec.ofInt 64 (qform G x) ∧
          st'.mem = s.mem ∧
          (∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x31 →
            st'.getReg r = s.getReg r) := by
      intro rem
      induction rem with
      | zero =>
        intro a st hrem hak hpc' h5 h26 h27 h31 hm' hr'
        have ha_eq : a = k := by omega
        subst a
        let st1 := execInstrBr st (.BGE .x5 .x26 84)
        have hge : ¬(st.getReg .x5).slt (st.getReg .x26) := by
          rw [h5, h26, BitVec.slt, bv64_toInt_ofNat_lt' k (by omega)]; simp only [decide_eq_true_eq, lt_self_iff_false, not_false_eq_true]
        have hp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 489) := by
          dsimp only [st1, execInstrBr]; rw [ite_eq_left hge]; simp only [MachineState.setPC, hpc']; exact pc_bge_468_489
        have hst1_r : ∀ r, st1.getReg r = st.getReg r := fun r => getReg_exec_bge' st .x5 .x26 84 r
        have hqf : qPart k = qform G x := by
          dsimp only [qPart, qform]
          rw [show Finset.univ.filter (fun u : Fin k => u.val < k) = Finset.univ by ext u; simp [u.isLt]]
          congr 1; ext u; congr 1; ext v; ring
        exact ⟨st1, (GuardedRunsLe.of_exact (b_pure (regions := regions) st 468 _ (by decide) hpc' dec_468)).mono
          (by omega) (by simp [instructionCycles]), hp1, by rw [hst1_r .x31]; simpa [hqf] using h31,
          (mem_exec_bge' ..).trans hm',
          fun r h5' h6' h7' h10' h14' h15' h28' h31' => (hst1_r r).trans (hr' r h5' h6' h7' h10' h14' h15' h28' h31')⟩
      | succ m ih =>
        intro a st hrem hak hpc' h5 h26 h27 h31 hm' hr'
        have halt : a < k := by omega
        let a1 := execInstrBr st (.BGE .x5 .x26 84)
        have hslt : (st.getReg .x5).slt (st.getReg .x26) = true := by
          rw [h5, h26]; simp only [BitVec.slt, decide_eq_true_eq]
          rw [bv64_toInt_ofNat_lt' a (by omega), bv64_toInt_ofNat_lt' k (by omega)]; omega
        have pa1 : a1.pc = BitVec.ofNat 64 (4096 + 4 * 469) := by
          dsimp only [a1, execInstrBr]; rw [ite_eq_right (not_not.mpr hslt)]; exact b_pc_adv st 468 hpc'
        let a2 := execInstrBr a1 (.SLLI .x7 .x5 3)
        let a3 := execInstrBr a2 (.ADD .x7 .x27 .x7)
        let a4 := execInstrBr a3 (.LD .x10 .x7 480)
        let a5 := execInstrBr a4 (.ADDI .x6 .x0 0)
        have pa2 : a2.pc = BitVec.ofNat 64 (4096 + 4 * 470) := (pc_exec_slli' ..).trans (b_pc_adv a1 469 pa1)
        have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * 471) := (pc_exec_add' ..).trans (b_pc_adv a2 470 pa2)
        have pa4 : a4.pc = BitVec.ofNat 64 (4096 + 4 * 472) := (pc_exec_ld' ..).trans (b_pc_adv a3 471 pa3)
        have pa5 : a5.pc = BitVec.ofNat 64 (4096 + 4 * 473) := (pc_exec_addi' ..).trans (b_pc_adv a4 472 pa4)
        have ha1_r : ∀ r, a1.getReg r = st.getReg r := fun r => getReg_exec_bge' st .x5 .x26 84 r
        have ha471 : a3.getReg .x7 + signExtend12 480 = BitVec.ofNat 64 (xAddr sb a) := by
          have hv2 : a2.getReg .x7 = a1.getReg .x5 <<< (3#6).toNat := gr_pc_eq (by decide)
          have hv3 : a3.getReg .x7 = a2.getReg .x27 + a2.getReg .x7 := gr_pc_eq (by decide)
          have h2_27 : a2.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_slli_ne' _ _ _ _ (by decide)).trans ((ha1_r .x27).trans h27)
          have h1_5 : a1.getReg .x5 = BitVec.ofNat 64 a := (ha1_r .x5).trans h5
          have h7 : a3.getReg .x7 = BitVec.ofNat 64 (sb + 8 * a) := by
            rw [hv3, hv2, h2_27, h1_5, show (3#6).toNat = 3 by decide, bv64_slli_lt' a 3 (by decide) (by omega), bv64_add_nat]
            congr 1; omega
          rw [h7]; exact (bv64_add_off (sb + 8 * a) 480 (by omega) (by decide)).trans (congrArg (BitVec.ofNat 64) (by unfold xAddr; omega))
        have r_hd := ((((b_pure (regions := regions) st 468 _ (by decide) hpc' dec_468).thenDo
          (b_pure (regions := regions) a1 469 _ (by decide) pa1 dec_469)).thenDo
          (b_pure (regions := regions) a2 470 _ (by decide) pa2 dec_470)).thenDo
          (GuardedRuns.step_ld (regions := regions) (by decide) pa3 dec_471 ha471
            (by unfold MEMORY_BYTES; unfold xAddr; omega) (by unfold xAddr; omega)
            (by rw [hsbb, show xAddr (scratchBase p k) a = scratchBase p k + (480 + 8 * a) by unfold xAddr; omega]
                exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
          (b_pure (regions := regions) a4 472 _ (by decide) pa4 dec_472)
        have ha3_mem : a3.mem = s.mem := by rw [mem_exec_add', mem_exec_slli', mem_exec_bge', hm']
        have ha5_mem : a5.mem = s.mem := by rw [mem_exec_addi', mem_exec_ld', ha3_mem]
        have ha5_10 : a5.getReg .x10 = BitVec.ofInt 64 (x ⟨a, halt⟩) := by
          have : a4.getReg .x10 = rdW s (xAddr sb a) := by
            rw [b_ld_val a3 .x10 .x7 480 (xAddr sb a) ha471 (by decide), rdW_of_mem_eq' ha3_mem]
          have h10' : a5.getReg .x10 = rdW s (xAddr sb a) := (getReg_exec_addi_ne' _ _ _ _ (by decide)).trans this
          rw [h10']; apply BitVec.eq_of_toInt_eq
          rw [hX.1 ⟨a, halt⟩, bv64_toInt_ofInt_in _ (by have := abs_le.mp (hxbd ⟨a, halt⟩); omega) (by have := abs_le.mp (hxbd ⟨a, halt⟩); omega)]
        have hqpart_bd : |qPart a| ≤ (a * k : Nat) * (25 * 2 ^ 37) := by
          calc |qPart a| ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin k => u.val < a),
                  |∑ v : Fin k, x u * x v * G u v| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin k => u.val < a), (k : Int) * (25 * 2 ^ 37) :=
                Finset.sum_le_sum (fun u _ => by
                  calc |∑ v : Fin k, x u * x v * G u v| ≤ ∑ v : Fin k, |x u * x v * G u v| := Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _v : Fin k, (25 * 2 ^ 37 : Int) := Finset.sum_le_sum (fun v _ => hterm_q u v)
                    _ = (k : Int) * (25 * 2 ^ 37) := by simp)
            _ ≤ (a : Int) * ((k : Int) * (25 * 2 ^ 37)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have hcard : (Finset.univ.filter (fun u : Fin k => u.val < a)).card ≤ a := by
                  calc _ ≤ (Finset.range a).card := Finset.card_le_card_of_injOn Fin.val
                        (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2) (fun _ _ _ _ h => Fin.ext h)
                    _ = a := Finset.card_range a
                exact_mod_cast hcard
            _ = (a * k : Nat) * (25 * 2 ^ 37) := by push_cast; ring
        have ha5_r : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x31 →
            a5.getReg r = s.getReg r := by
          intro r h5' h6' h7' h10' h14' h15' h28' h31'
          rw [getReg_exec_addi_ne' _ _ _ _ h6'.symm, getReg_exec_ld_ne _ _ _ _ _ h10'.symm,
            getReg_exec_add_ne' _ _ _ _ h7'.symm, getReg_exec_slli_ne' _ _ _ _ h7'.symm, ha1_r r]
          exact hr' r h5' h6' h7' h10' h14' h15' h28' h31'
        obtain ⟨b0, r_in, pb0, hb0_5, hb0_31, hm_b0, hb0_r⟩ :=
          hinner k 0 a a5 (qPart a) halt (by omega) (by omega) pa5
            (by rw [getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
                  getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide), ha1_r .x5, h5])
            (by rw [show a5.getReg .x6 = a4.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0']; decide)
            ha5_10
            (ha5_r .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans hs10)
            (ha5_r .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans hs11)
            (by rw [getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_ld_ne _ _ _ _ _ (by decide),
                  getReg_exec_add_ne' _ _ _ _ (by decide), getReg_exec_slli_ne' _ _ _ _ (by decide), ha1_r .x31, h31])
            (by simpa using hqpart_bd) ha5_mem ha5_r
        let b1 := execInstrBr b0 (.ADDI .x5 .x5 1)
        let b2 := execInstrBr b1 (.JAL .x0 2097072)
        have pb1 : b1.pc = BitVec.ofNat 64 (4096 + 4 * 488) := (pc_exec_addi' ..).trans (b_pc_adv b0 487 pb0)
        have hb2_mem : b2.mem = s.mem := by rw [mem_exec_jal', mem_exec_addi', hm_b0]
        have r_tl := (b_pure (regions := regions) b0 487 _ (by decide) pb0 dec_487).thenDo
          (b_pure (regions := regions) b1 488 _ (by decide) pb1 dec_488)
        have pb2 : b2.pc = BitVec.ofNat 64 (4096 + 4 * 468) := by
          dsimp only [b2, execInstrBr, MachineState.setPC]; rw [pb1]; exact pc_jal_488_468
        have hb2_5 : b2.getReg .x5 = BitVec.ofNat 64 (a + 1) := by
          rw [getReg_exec_jal_x0', show b1.getReg .x5 = b0.getReg .x5 + signExtend12 1 from gr_pc_eq (by decide),
            hb0_5, bv64_sext_1]
          exact (BitVec.ofNat_add a 1).symm
        have hb2_31 : b2.getReg .x31 = BitVec.ofInt 64 (qPart (a + 1)) := by
          have hfil : Finset.univ.filter (fun u : Fin k => u.val < a + 1) =
              insert (⟨a, halt⟩ : Fin k) (Finset.univ.filter (fun u : Fin k => u.val < a)) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have heq : qPart a + ∑ v ∈ Finset.univ.filter (fun v : Fin k => 0 ≤ v.val), x ⟨a, halt⟩ * x v * G ⟨a, halt⟩ v =
              qPart (a + 1) := by
            dsimp only [qPart]
            rw [hfil, Finset.sum_insert (by simp), add_comm]
            congr 1; simp
          rw [getReg_exec_jal_x0', getReg_exec_addi_ne' _ _ _ _ (by decide), hb0_31, heq]
        have hb2_r : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x31 →
            b2.getReg r = s.getReg r := by
          intro r h5' h6' h7' h10' h14' h15' h28' h31'
          rw [getReg_exec_jal_x0', getReg_exec_addi_ne' _ _ _ _ h5'.symm]
          exact hb0_r r h5' h6' h7' h10' h14' h15' h28' h31'
        obtain ⟨st', r_rest, pst', h31', hm_f, hr_f⟩ :=
          ih (a + 1) b2 (by omega) (by omega) pb2 hb2_5
            (hb2_r .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans hs10)
            (hb2_r .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) |>.trans hs11)
            hb2_31 hb2_mem hb2_r
        have r_step := ((GuardedRunsLe.of_exact r_hd).thenDo r_in).thenDo (GuardedRunsLe.of_exact r_tl)
        exact ⟨st', (r_step.thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
          pst', h31', hm_f, hr_f⟩
    obtain ⟨s7, r_out, p7, hs7_31, hm7, hr7⟩ :=
      houter k 0 s6 (by omega) (by omega) p6
        (by rw [show s6.getReg .x5 = s5.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0']; decide)
        (by rw [getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_beq', hr3 .x26 (by decide) (by decide) (by decide) (by decide), hs10])
        (by rw [getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_beq', hr3 .x27 (by decide) (by decide) (by decide) (by decide), hs11])
        (by rw [getReg_exec_addi_ne' _ _ _ _ (by decide), show s5.getReg .x31 = s4.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0', show qPart 0 = 0 by simp [qPart]]; decide)
        (by rw [mem_exec_addi', mem_exec_addi', mem_exec_beq', hm3])
        (fun r h5 h6 h7 h10 h14 h15 h28 h31 => by
          rw [getReg_exec_addi_ne' _ _ _ _ h5.symm, getReg_exec_addi_ne' _ _ _ _ h31.symm, getReg_exec_beq']
          exact hr3 r h5 h6 h7 h28)
    -- `489`: `BGE x31 x18 40`
    have hq_bd : |qform G x| < 2 ^ 63 := by
      have hrew : qform G x = ∑ u : Fin k, ∑ v : Fin k, x u * x v * G u v := by
        dsimp only [qform]; congr 1; ext u; congr 1; ext v; ring
      have : |qform G x| ≤ 16 * (25 * 2 ^ 37) := by
        rw [hrew]
        calc |∑ u : Fin k, ∑ v : Fin k, x u * x v * G u v| ≤ ∑ u : Fin k, |∑ v : Fin k, x u * x v * G u v| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u : Fin k, (k : Int) * (25 * 2 ^ 37) :=
              Finset.sum_le_sum fun u _ => by
                calc |∑ v : Fin k, x u * x v * G u v| ≤ ∑ v : Fin k, |x u * x v * G u v| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _v : Fin k, (25 * 2 ^ 37 : Int) := Finset.sum_le_sum fun v _ => hterm_q u v
                  _ = (k : Int) * (25 * 2 ^ 37) := by simp
          _ = (k : Int) * ((k : Int) * (25 * 2 ^ 37)) := by simp
          _ ≤ 16 * (25 * 2 ^ 37) := by nlinarith [show (k : Int) ≤ 4 by exact_mod_cast hk.2]
      omega
    have h31_i : (s7.getReg .x31).toInt = qform G x := by
      have hb := abs_lt.mp hq_bd
      rw [hs7_31, bv64_toInt_ofInt_in _ (by omega) (by omega)]
    have h18_i : (s7.getReg .x18).toInt = qform G bestx := by
      have hb := abs_lt.mp hbx_bd
      rw [hr7 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2,
        bv64_toInt_ofInt_in _ (by omega) (by omega)]
    by_cases hlt : qform G x < qform G bestx
    · -- Update `s2 := t6` and copy `X[0..3] -> BESTX[0..3]` (`490..499`)
      let u0 := execInstrBr s7 (.BGE .x31 .x18 40)
      have hslt_u : (s7.getReg .x31).slt (s7.getReg .x18) = true := by
        simp only [BitVec.slt, h31_i, h18_i, decide_eq_true_eq]; exact hlt
      have pu0 : u0.pc = BitVec.ofNat 64 (4096 + 4 * 490) := by
        dsimp only [u0, execInstrBr]; rw [ite_eq_right (not_not.mpr hslt_u)]; exact b_pc_adv s7 489 p7
      let u1 := execInstrBr u0 (.ADDI .x18 .x31 0)
      have pu1 : u1.pc = BitVec.ofNat 64 (4096 + 4 * 491) := (pc_exec_addi' ..).trans (b_pc_adv u0 490 pu0)
      have r_489_490 := (b_pure (regions := regions) s7 489 _ (by decide) p7 dec_489).thenDo
        (b_pure (regions := regions) u0 490 _ (by decide) pu0 dec_490)
      have hu1_27 : u1.getReg .x27 = BitVec.ofNat 64 sb := by
        rw [getReg_exec_addi_ne' _ _ _ _ (by decide), getReg_exec_bge',
          hr7 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs11]
      have hu1_18 : u1.getReg .x18 = BitVec.ofInt 64 (qform G x) := by
        rw [show u1.getReg .x18 = u0.getReg .x31 + signExtend12 0 from gr_pc_eq (by decide), getReg_exec_bge', hs7_31]
        simp [signExtend12]
      have hu1_mem : u1.mem = s.mem := by rw [mem_exec_addi', mem_exec_bge', hm7]
      have hu1_r : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 →
          r ≠ .x28 → r ≠ .x31 → r ≠ .x18 → u1.getReg r = s.getReg r := fun r h5 h6 h7 h10 h14 h15 h28 h31 h18 => by
        rw [getReg_exec_addi_ne' _ _ _ _ h18.symm, getReg_exec_bge']
        exact hr7 r h5 h6 h7 h10 h14 h15 h28 h31
      obtain ⟨u10, r_cp, hu10_pc, hu10_bx, hu10_18, hu10_r, hu10_mem⟩ :=
        tx_copy_best (regions := regions) s u1 hk hsb hperm pu1 hu1_27 hu1_18 hu1_mem hX hu1_r
      have htot := (((((GuardedRunsLe.of_exact r_pre).thenDo r_nz).thenDo (GuardedRunsLe.of_exact r_fall)).thenDo
        r_out).thenDo (GuardedRunsLe.of_exact r_489_490)).thenDo (GuardedRunsLe.of_exact r_cp)
      exact ⟨x, u10, htot.mono (by omega) (by simp only [instructionCycles]; omega), hu10_pc,
        hu10_bx, hu10_18, Or.inr ⟨hxz, hlt, rfl⟩, fun _ => le_rfl, hlt.le, hu10_r, hu10_mem⟩
    · -- Skip update: `489` jumps to `499`
      let u0 := execInstrBr s7 (.BGE .x31 .x18 40)
      have hge_u : ¬(s7.getReg .x31).slt (s7.getReg .x18) := by
        simp only [BitVec.slt, h31_i, h18_i, decide_eq_true_eq]; exact hlt
      have pu0 : u0.pc = BitVec.ofNat 64 (4096 + 4 * 499) := by
        dsimp only [u0, execInstrBr]; rw [ite_eq_left hge_u]; simp only [MachineState.setPC, p7]; exact pc_bge_489_499
      let u1 := execInstrBr u0 (.JALR .x0 .x1 0)
      have hu1_mem : u1.mem = s.mem := by rw [mem_exec_jalr', mem_exec_bge', hm7]
      have hu0_r : ∀ r, u0.getReg r = s7.getReg r := fun r => getReg_exec_bge' s7 .x31 .x18 40 r
      have r_end := (b_pure (regions := regions) s7 489 _ (by decide) p7 dec_489).thenDo
        (b_pure (regions := regions) u0 499 _ (by decide) pu0 dec_499)
      have hu1_pc : u1.pc = (s.getReg .x1) &&& ~~~(1#64) := by
        dsimp only [u1, execInstrBr, MachineState.setPC]
        rw [hu0_r .x1, hr7 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [signExtend12]
      have htot := ((((GuardedRunsLe.of_exact r_pre).thenDo r_nz).thenDo (GuardedRunsLe.of_exact r_fall)).thenDo
        r_out).thenDo (GuardedRunsLe.of_exact r_end)
      exact ⟨bestx, u1, htot.mono (by omega) (by simp only [instructionCycles]; omega), hu1_pc,
        hBX.of_eq hk.2 (fun a _ _ => rdW_of_mem_eq' hu1_mem a),
        by rw [getReg_exec_jalr_x0', hu0_r .x18,
            hr7 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2],
        Or.inl rfl, fun _ => by omega, le_rfl,
        fun r h5 h6 h7 h10 h14 h15 h28 h31 _ => by rw [getReg_exec_jalr_x0', hu0_r r]; exact hr7 r h5 h6 h7 h10 h14 h15 h28 h31,
        fun a _ _ => rdW_of_mem_eq' hu1_mem a⟩

end HermiteSVP.Dim4
