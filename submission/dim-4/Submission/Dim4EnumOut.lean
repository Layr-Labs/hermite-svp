import Submission.Dim4EnumTry

/-! `run_write_output_and_halt` (`idx = 348..372`). -/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem mem_exec_sd_o (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).mem = (s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).mem := rfl
private theorem pc_exec_sd_o (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).pc = s.pc + 4 := rfl
private theorem mem_exec_ld_o (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_ld_o (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_addi_o (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_addi_o (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_add_o (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_add_o (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.ADD rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_mul_o (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.MUL rd rs1 rs2)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_mul_o (s : State) (rd rs1 rs2 : Reg) :
    (execInstrBr s (.MUL rd rs1 rs2)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_slli_o (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SLLI rd rs1 sh)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_slli_o (s : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr s (.SLLI rd rs1 sh)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_jal_o (s : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr s (.JAL rd imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_exec_bge_o (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BGE rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_bge_o (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BGE rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem bv64_toInt_ofNat_o (n : Nat) (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
private theorem bv64_toInt_ofInt_o (z : Int) (hlo : -2 ^ 63 ≤ z) (hhi : z < 2 ^ 63) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]; omega
private theorem getReg_exec_ld_ne_o (s : State) (rd rs1 : Reg) (off : BitVec 12) (r : Reg) (h : rd ≠ r) :
    (execInstrBr s (.LD rd rs1 off)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_addi_ne_o (s : State) (rd rs1 : Reg) (imm : BitVec 12) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_add_ne_o (s : State) (rd rs1 rs2 : Reg) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADD rd rs1 rs2)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_mul_ne_o (s : State) (rd rs1 rs2 : Reg) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.MUL rd rs1 rs2)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_slli_ne_o (s : State) (rd rs1 : Reg) (sh : BitVec 6) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.SLLI rd rs1 sh)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_sd_o (s : State) (rs1 rs2 : Reg) (off : BitVec 12) (r : Reg) :
    (execInstrBr s (.SD rs1 rs2 off)).getReg r = s.getReg r := rfl
private theorem getReg_exec_jal_x0_o (s : State) (imm : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := rfl
private theorem getReg_x0_o (s : State) : s.getReg .x0 = 0#64 := rfl
private theorem bv64_slli_o (t n : Nat) (_hn : n < 64) (ht : t * 2 ^ n < 2 ^ 64) :
    BitVec.ofNat 64 t <<< n = BitVec.ofNat 64 (t * 2 ^ n) := by
  have ht' : t < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right t (Nat.two_pow_pos n)) ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht', Nat.shiftLeft_eq, Nat.mod_eq_of_lt ht]
private theorem rdW_of_mem_eq_o {s s' : State} (h : s'.mem = s.mem) (a : Nat) :
    rdW s' a = rdW s a := by simp only [rdW, MachineState.getMem, h]
private theorem pc_bge_352_365 :
    BitVec.ofNat 64 (4096 + 4 * 352) + signExtend13 (52 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 365) := rfl
private theorem pc_bge_349_370 :
    BitVec.ofNat 64 (4096 + 4 * 349) + signExtend13 (84 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 370) := rfl
private theorem pc_jal_364_352 :
    BitVec.ofNat 64 (4096 + 4 * 364) + signExtend21 (2097104 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 352) := by decide
private theorem pc_jal_369_349 :
    BitVec.ofNat 64 (4096 + 4 * 369) + signExtend21 (2097072 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 349) := by decide

theorem run_write_output_and_halt {regions : MemoryRegions} {p k sb : Nat}
    {B : Fin k → Fin k → Int} {bx : Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 348))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hB : HasB s k B) (hBX : HasBestX s sb k bx)
    (hBbd : ∀ i j : Fin k, |B i j| < 2 ^ 19)
    (hbxbd : ∀ j : Fin k, |bx j| ≤ 5) :
    ∃ s', GuardedRunsLe regions image s s' 300 320 ∧
      fetch image s' = some (.base .ECALL) ∧
      s'.getReg .x5 = 1#64 ∧
      s'.getReg .x10 = 0#64 ∧
      (∀ r : Fin k, (rdW s' (outAddr p k r.val)).toInt = ∑ j : Fin k, bx j * B j r) := by
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align; have hsbb := hsb.sb_eq
  have hout_hi : outBase p k + 8 * k ≤ sb := by
    have := hsb.lo; unfold outAddr at this; exact this
  have hB_hi : BBase + 8 * (k * k) ≤ outBase p k := by
    unfold BBase outBase riscvDimensionOutputBase inputBytes
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    rw [iw]; omega
  let s1 := execInstrBr s (.ADDI .x5 .x0 0)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 349) := (pc_exec_addi_o ..).trans (b_pc_adv s 348 hpc)
  have r348 := b_pure (regions := regions) s 348 _ (by decide) hpc dec_348
  have hinner : ∀ (rem j r : Nat) (st : State) (acc : Int) (hrk : r < k),
      k - j = rem → j ≤ k →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 352) →
      st.getReg .x5 = BitVec.ofNat 64 r →
      st.getReg .x6 = BitVec.ofInt 64 acc →
      st.getReg .x7 = BitVec.ofNat 64 j →
      st.getReg .x23 = BitVec.ofNat 64 (8 * k) →
      st.getReg .x24 = BitVec.ofNat 64 BBase →
      st.getReg .x25 = BitVec.ofNat 64 (outBase p k) →
      st.getReg .x26 = BitVec.ofNat 64 k →
      st.getReg .x27 = BitVec.ofNat 64 sb →
      |acc| ≤ (j : Int) * (5 * 2 ^ 19) →
      HasB st k B → HasBestX st sb k bx →
      (∀ c : Fin k, c.val < r → (rdW st (outAddr p k c.val)).toInt = ∑ u : Fin k, bx u * B u c) →
      let acc' := acc + ∑ u ∈ Finset.univ.filter (fun u : Fin k => j ≤ u.val), bx u * B u ⟨r, hrk⟩
      ∃ st', GuardedRunsLe regions image st st' (rem * 13 + 1) (rem * 15 + 1) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 365) ∧
        st'.getReg .x5 = BitVec.ofNat 64 r ∧
        st'.getReg .x6 = BitVec.ofInt 64 acc' ∧
        st'.mem = st.mem ∧
        (∀ r' : Reg, r' ≠ .x6 → r' ≠ .x7 → r' ≠ .x28 → r' ≠ .x29 → r' ≠ .x30 → st'.getReg r' = st.getReg r') := by
    intro rem
    induction rem with
    | zero =>
      intro j r st acc hrk hrem hjk hpc' h5 h6 h7 h23 h24 h25 h26 h27 hacc _ _ _
      have hj_eq : j = k := by omega
      subst j
      let st1 := execInstrBr st (.BGE .x7 .x26 52)
      have hge : ¬(st.getReg .x7).slt (st.getReg .x26) := by
        rw [h7, h26, BitVec.slt, bv64_toInt_ofNat_o k (by omega)]; simp only [decide_eq_true_eq, lt_self_iff_false, not_false_eq_true]
      have hp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 365) := by
        dsimp only [st1, execInstrBr]; rw [ite_eq_left hge]; simp only [MachineState.setPC, hpc']; exact pc_bge_352_365
      have hst1_r : ∀ q, st1.getReg q = st.getReg q := fun q => getReg_exec_bge_o st .x7 .x26 52 q
      have hs0 : (∑ u ∈ Finset.univ.filter (fun u : Fin k => k ≤ u.val), bx u * B u ⟨r, hrk⟩) = 0 := by
        have : Finset.univ.filter (fun u : Fin k => k ≤ u.val) = ∅ := by ext u; simp
        simp [this]
      exact ⟨st1, (GuardedRunsLe.of_exact (b_pure (regions := regions) st 352 _ (by decide) hpc' dec_352)).mono
        (by omega) (by simp [instructionCycles]), hp1, (hst1_r .x5).trans h5,
        by rw [hst1_r .x6]; simpa [hs0] using h6, mem_exec_bge_o .., fun q _ _ _ _ _ => hst1_r q⟩
    | succ m ih =>
      intro j r st acc hrk hrem hjk hpc' h5 h6 h7 h23 h24 h25 h26 h27 hacc hB' hBX' hout'
      have hjlt : j < k := by omega
      let a1 := execInstrBr st (.BGE .x7 .x26 52)
      have hslt : (st.getReg .x7).slt (st.getReg .x26) = true := by
        rw [h7, h26, BitVec.slt, decide_eq_true_eq, bv64_toInt_ofNat_o j (by omega), bv64_toInt_ofNat_o k (by omega)]; omega
      have pa1 : a1.pc = BitVec.ofNat 64 (4096 + 4 * 353) := by
        dsimp only [a1, execInstrBr]; rw [ite_eq_right (not_not.mpr hslt)]; exact b_pc_adv st 352 hpc'
      let a2 := execInstrBr a1 (.SLLI .x28 .x7 3)
      let a3 := execInstrBr a2 (.ADD .x28 .x27 .x28)
      let a4 := execInstrBr a3 (.LD .x29 .x28 512)
      let a5 := execInstrBr a4 (.MUL .x28 .x7 .x23)
      let a6 := execInstrBr a5 (.ADD .x28 .x24 .x28)
      let a7 := execInstrBr a6 (.SLLI .x30 .x5 3)
      let a8 := execInstrBr a7 (.ADD .x28 .x28 .x30)
      let a9 := execInstrBr a8 (.LD .x30 .x28 0)
      let a10 := execInstrBr a9 (.MUL .x29 .x29 .x30)
      let a11 := execInstrBr a10 (.ADD .x6 .x6 .x29)
      let a12 := execInstrBr a11 (.ADDI .x7 .x7 1)
      let a13 := execInstrBr a12 (.JAL .x0 2097104)
      have pa2 : a2.pc = BitVec.ofNat 64 (4096 + 4 * 354) := (pc_exec_slli_o ..).trans (b_pc_adv a1 353 pa1)
      have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * 355) := (pc_exec_add_o ..).trans (b_pc_adv a2 354 pa2)
      have pa4 : a4.pc = BitVec.ofNat 64 (4096 + 4 * 356) := (pc_exec_ld_o ..).trans (b_pc_adv a3 355 pa3)
      have pa5 : a5.pc = BitVec.ofNat 64 (4096 + 4 * 357) := (pc_exec_mul_o ..).trans (b_pc_adv a4 356 pa4)
      have pa6 : a6.pc = BitVec.ofNat 64 (4096 + 4 * 358) := (pc_exec_add_o ..).trans (b_pc_adv a5 357 pa5)
      have pa7 : a7.pc = BitVec.ofNat 64 (4096 + 4 * 359) := (pc_exec_slli_o ..).trans (b_pc_adv a6 358 pa6)
      have pa8 : a8.pc = BitVec.ofNat 64 (4096 + 4 * 360) := (pc_exec_add_o ..).trans (b_pc_adv a7 359 pa7)
      have pa9 : a9.pc = BitVec.ofNat 64 (4096 + 4 * 361) := (pc_exec_ld_o ..).trans (b_pc_adv a8 360 pa8)
      have pa10 : a10.pc = BitVec.ofNat 64 (4096 + 4 * 362) := (pc_exec_mul_o ..).trans (b_pc_adv a9 361 pa9)
      have pa11 : a11.pc = BitVec.ofNat 64 (4096 + 4 * 363) := (pc_exec_add_o ..).trans (b_pc_adv a10 362 pa10)
      have pa12 : a12.pc = BitVec.ofNat 64 (4096 + 4 * 364) := (pc_exec_addi_o ..).trans (b_pc_adv a11 363 pa11)
      have ha1_r : ∀ q, a1.getReg q = st.getReg q := fun q => getReg_exec_bge_o st .x7 .x26 52 q
      have ha355 : a3.getReg .x28 + signExtend12 512 = BitVec.ofNat 64 (bestxAddr sb j) := by
        have hv2 : a2.getReg .x28 = a1.getReg .x7 <<< (3#6).toNat := gr_pc_eq (by decide)
        have hv3 : a3.getReg .x28 = a2.getReg .x27 + a2.getReg .x28 := gr_pc_eq (by decide)
        have h2_27 : a2.getReg .x27 = BitVec.ofNat 64 sb := (getReg_exec_slli_ne_o _ _ _ _ (by decide)).trans ((ha1_r .x27).trans h27)
        have h1_7 : a1.getReg .x7 = BitVec.ofNat 64 j := (ha1_r .x7).trans h7
        have h28 : a3.getReg .x28 = BitVec.ofNat 64 (sb + 8 * j) := by
          rw [hv3, hv2, h2_27, h1_7, show (3#6).toNat = 3 by decide, bv64_slli_o j 3 (by decide) (by omega), bv64_add_nat]
          congr 1; omega
        rw [h28]; exact (bv64_add_off (sb + 8 * j) 512 (by omega) (by decide)).trans (congrArg (BitVec.ofNat 64) (by unfold bestxAddr; omega))
      have ha360 : a8.getReg .x28 + signExtend12 0 = BitVec.ofNat 64 (bAddr k j r) := by
        have h4_7 : a4.getReg .x7 = BitVec.ofNat 64 j := by
          rw [getReg_exec_ld_ne_o _ _ _ _ _ (by decide), getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_slli_ne_o _ _ _ _ (by decide), ha1_r .x7, h7]
        have h4_23 : a4.getReg .x23 = BitVec.ofNat 64 (8 * k) := by
          rw [getReg_exec_ld_ne_o _ _ _ _ _ (by decide), getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_slli_ne_o _ _ _ _ (by decide), ha1_r .x23, h23]
        have h5_24 : a5.getReg .x24 = BitVec.ofNat 64 BBase := by
          rw [getReg_exec_mul_ne_o _ _ _ _ (by decide), getReg_exec_ld_ne_o _ _ _ _ _ (by decide), getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_slli_ne_o _ _ _ _ (by decide), ha1_r .x24, h24]
        have h6_5 : a6.getReg .x5 = BitVec.ofNat 64 r := by
          rw [getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_mul_ne_o _ _ _ _ (by decide), getReg_exec_ld_ne_o _ _ _ _ _ (by decide), getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_slli_ne_o _ _ _ _ (by decide), ha1_r .x5, h5]
        have hv5 : a5.getReg .x28 = a4.getReg .x7 * a4.getReg .x23 := gr_pc_eq (by decide)
        have hv6 : a6.getReg .x28 = a5.getReg .x24 + a5.getReg .x28 := gr_pc_eq (by decide)
        have hv7 : a7.getReg .x30 = a6.getReg .x5 <<< (3#6).toNat := gr_pc_eq (by decide)
        have h7_28 : a7.getReg .x28 = a6.getReg .x28 := getReg_exec_slli_ne_o _ _ _ _ (by decide)
        have hv8 : a8.getReg .x28 = a7.getReg .x28 + a7.getReg .x30 := gr_pc_eq (by decide)
        have h28 : a8.getReg .x28 = BitVec.ofNat 64 (BBase + 8 * (k * j + r)) := by
          rw [hv8, h7_28, hv7, hv6, hv5, h5_24, h4_7, h4_23, h6_5,
            bv64_mul_nat, bv64_add_nat, show (3#6).toNat = 3 by decide, bv64_slli_o r 3 (by decide) (by omega), bv64_add_nat]
          congr 1; ring
        rw [h28, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp [bAddr]
      have hidx_b : k * j + r < k * k := by nlinarith
      have r_it := ((((((((((((b_pure (regions := regions) st 352 _ (by decide) hpc' dec_352).thenDo
        (b_pure (regions := regions) a1 353 _ (by decide) pa1 dec_353)).thenDo
        (b_pure (regions := regions) a2 354 _ (by decide) pa2 dec_354)).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pa3 dec_355 ha355
          (by unfold MEMORY_BYTES; unfold bestxAddr; omega) (by unfold bestxAddr; omega)
          (by rw [hsbb, show bestxAddr (scratchBase p k) j = scratchBase p k + (512 + 8 * j) by unfold bestxAddr; omega]
              exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
        (b_pure (regions := regions) a4 356 _ (by decide) pa4 dec_356)).thenDo
        (b_pure (regions := regions) a5 357 _ (by decide) pa5 dec_357)).thenDo
        (b_pure (regions := regions) a6 358 _ (by decide) pa6 dec_358)).thenDo
        (b_pure (regions := regions) a7 359 _ (by decide) pa7 dec_359)).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pa8 dec_360 ha360
          (by unfold MEMORY_BYTES; unfold bAddr; omega) (by unfold bAddr BBase DIMENSION_INPUT_BASE; omega)
          (hperm.b_r j hjlt r hrk))).thenDo
        (b_pure (regions := regions) a9 361 _ (by decide) pa9 dec_361)).thenDo
        (b_pure (regions := regions) a10 362 _ (by decide) pa10 dec_362)).thenDo
        (b_pure (regions := regions) a11 363 _ (by decide) pa11 dec_363)).thenDo
        (b_pure (regions := regions) a12 364 _ (by decide) pa12 dec_364)
      have pa13 : a13.pc = BitVec.ofNat 64 (4096 + 4 * 352) := by
        dsimp only [a13, execInstrBr, MachineState.setPC]; rw [pa12]; exact pc_jal_364_352
      have ha3_mem : a3.mem = st.mem := by rw [mem_exec_add_o, mem_exec_slli_o, mem_exec_bge_o]
      have ha8_mem : a8.mem = st.mem := by
        rw [mem_exec_add_o, mem_exec_slli_o, mem_exec_add_o, mem_exec_mul_o, mem_exec_ld_o, ha3_mem]
      have hmem13 : a13.mem = st.mem := by
        rw [mem_exec_jal_o, mem_exec_addi_o, mem_exec_add_o, mem_exec_mul_o, mem_exec_ld_o, ha8_mem]
      have ha13_6 : a13.getReg .x6 = BitVec.ofInt 64 (acc + bx ⟨j, hjlt⟩ * B ⟨j, hjlt⟩ ⟨r, hrk⟩) := by
        have hbxj : (a4.getReg .x29).toInt = bx ⟨j, hjlt⟩ := by
          rw [b_ld_val a3 .x29 .x28 512 (bestxAddr sb j) ha355 (by decide), rdW_of_mem_eq_o ha3_mem]
          exact hBX'.1 ⟨j, hjlt⟩
        have hbjr : (a9.getReg .x30).toInt = B ⟨j, hjlt⟩ ⟨r, hrk⟩ := by
          rw [b_ld_val a8 .x30 .x28 0 (bAddr k j r) ha360 (by decide), rdW_of_mem_eq_o ha8_mem]
          exact hB' ⟨j, hjlt⟩ ⟨r, hrk⟩
        have hterm_bd : |bx ⟨j, hjlt⟩ * B ⟨j, hjlt⟩ ⟨r, hrk⟩| ≤ 5 * 2 ^ 19 := by
          rw [abs_mul]; exact mul_le_mul (hbxbd ⟨j, hjlt⟩) (hBbd ⟨j, hjlt⟩ ⟨r, hrk⟩).le (abs_nonneg _) (by decide)
        have h29' : (a9.getReg .x29).toInt = bx ⟨j, hjlt⟩ := by
          rw [getReg_exec_ld_ne_o _ _ _ _ _ (by decide), getReg_exec_add_ne_o _ _ _ _ (by decide),
            getReg_exec_slli_ne_o _ _ _ _ (by decide), getReg_exec_add_ne_o _ _ _ _ (by decide),
            getReg_exec_mul_ne_o _ _ _ _ (by decide), hbxj]
        have hm1 : (a10.getReg .x29).toInt = bx ⟨j, hjlt⟩ * B ⟨j, hjlt⟩ ⟨r, hrk⟩ := by
          change (a9.getReg .x29 * a9.getReg .x30).toInt = _
          have ht := abs_le.mp hterm_bd
          rw [bv64_mul_toInt_exact (by rw [h29', hbjr]; omega) (by rw [h29', hbjr]; omega), h29', hbjr]
        have h6' : (a10.getReg .x6).toInt = acc := by
          have h10_6 : a10.getReg .x6 = BitVec.ofInt 64 acc := by
            rw [getReg_exec_mul_ne_o _ _ _ _ (by decide), getReg_exec_ld_ne_o _ _ _ _ _ (by decide),
              getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_slli_ne_o _ _ _ _ (by decide),
              getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_mul_ne_o _ _ _ _ (by decide),
              getReg_exec_ld_ne_o _ _ _ _ _ (by decide), getReg_exec_add_ne_o _ _ _ _ (by decide),
              getReg_exec_slli_ne_o _ _ _ _ (by decide), ha1_r .x6, h6]
          have ha' := abs_le.mp hacc; have : (j : Int) ≤ 4 := by exact_mod_cast (show j ≤ 4 by omega)
          rw [h10_6, bv64_toInt_ofInt_o _ (by omega) (by omega)]
        have hadd1 : (a11.getReg .x6).toInt = acc + bx ⟨j, hjlt⟩ * B ⟨j, hjlt⟩ ⟨r, hrk⟩ := by
          change (a10.getReg .x6 + a10.getReg .x29).toInt = _
          have ht := abs_le.mp hterm_bd; have ha' := abs_le.mp hacc
          have : (j : Int) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
          rw [bv64_add_toInt_exact (by rw [h6', hm1]; omega) (by rw [h6', hm1]; omega), h6', hm1]
        have h13_11 : a13.getReg .x6 = a11.getReg .x6 := by
          rw [getReg_exec_jal_x0_o, getReg_exec_addi_ne_o _ _ _ _ (by decide)]
        rw [h13_11]; apply BitVec.eq_of_toInt_eq
        have ht := abs_le.mp hterm_bd; have ha' := abs_le.mp hacc
        have : (j : Int) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
        rw [hadd1, bv64_toInt_ofInt_o _ (by omega) (by omega)]
      have ha13_r : ∀ r' : Reg, r' ≠ .x6 → r' ≠ .x7 → r' ≠ .x28 → r' ≠ .x29 → r' ≠ .x30 → a13.getReg r' = st.getReg r' := by
        intro r' h6' h7' h28' h29' h30'
        rw [getReg_exec_jal_x0_o, getReg_exec_addi_ne_o _ _ _ _ h7'.symm, getReg_exec_add_ne_o _ _ _ _ h6'.symm,
          getReg_exec_mul_ne_o _ _ _ _ h29'.symm, getReg_exec_ld_ne_o _ _ _ _ _ h30'.symm,
          getReg_exec_add_ne_o _ _ _ _ h28'.symm, getReg_exec_slli_ne_o _ _ _ _ h30'.symm,
          getReg_exec_add_ne_o _ _ _ _ h28'.symm, getReg_exec_mul_ne_o _ _ _ _ h28'.symm,
          getReg_exec_ld_ne_o _ _ _ _ _ h29'.symm, getReg_exec_add_ne_o _ _ _ _ h28'.symm,
          getReg_exec_slli_ne_o _ _ _ _ h28'.symm, ha1_r r']
      have ha13_7 : a13.getReg .x7 = BitVec.ofNat 64 (j + 1) := by
        rw [getReg_exec_jal_x0_o,
          show a12.getReg .x7 = a11.getReg .x7 + signExtend12 1 from gr_pc_eq (by decide),
          getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_mul_ne_o _ _ _ _ (by decide),
          getReg_exec_ld_ne_o _ _ _ _ _ (by decide), getReg_exec_add_ne_o _ _ _ _ (by decide),
          getReg_exec_slli_ne_o _ _ _ _ (by decide), getReg_exec_add_ne_o _ _ _ _ (by decide),
          getReg_exec_mul_ne_o _ _ _ _ (by decide), getReg_exec_ld_ne_o _ _ _ _ _ (by decide),
          getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_slli_ne_o _ _ _ _ (by decide),
          ha1_r .x7, h7, bv64_sext_1]
        exact (BitVec.ofNat_add j 1).symm
      have hterm_bd : |bx ⟨j, hjlt⟩ * B ⟨j, hjlt⟩ ⟨r, hrk⟩| ≤ 5 * 2 ^ 19 := by
        rw [abs_mul]; exact mul_le_mul (hbxbd ⟨j, hjlt⟩) (hBbd ⟨j, hjlt⟩ ⟨r, hrk⟩).le (abs_nonneg _) (by decide)
      obtain ⟨st', r_rest, pst', h5', h6', hm_f, hr_f⟩ :=
        ih (j + 1) r a13 (acc + bx ⟨j, hjlt⟩ * B ⟨j, hjlt⟩ ⟨r, hrk⟩) hrk (by omega) (by omega) pa13
          ((ha13_r .x5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5) ha13_6 ha13_7
          ((ha13_r .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23)
          ((ha13_r .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24)
          ((ha13_r .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25)
          ((ha13_r .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26)
          ((ha13_r .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
          (by have := abs_add_le acc (bx ⟨j, hjlt⟩ * B ⟨j, hjlt⟩ ⟨r, hrk⟩); push_cast; linarith)
          (by simpa [HasB, rdW, MachineState.getMem, hmem13] using hB')
          (by simpa [HasBestX, rdW, MachineState.getMem, hmem13] using hBX')
          (by simpa [rdW, MachineState.getMem, hmem13] using hout')
      have hfil : Finset.univ.filter (fun u : Fin k => j ≤ u.val) =
          insert (⟨j, hjlt⟩ : Fin k) (Finset.univ.filter (fun u : Fin k => j + 1 ≤ u.val)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hfil, Finset.sum_insert (by simp)]
      exact ⟨st', ((GuardedRunsLe.of_exact r_it).thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
        pst', h5', by simpa [add_assoc] using h6', hm_f.trans hmem13,
        fun r' h6' h7' h28' h29' h30' => (hr_f r' h6' h7' h28' h29' h30').trans (ha13_r r' h6' h7' h28' h29' h30')⟩
  have houter : ∀ (rem r : Nat) (st : State),
      k - r = rem → r ≤ k →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 349) →
      st.getReg .x5 = BitVec.ofNat 64 r →
      st.getReg .x23 = BitVec.ofNat 64 (8 * k) →
      st.getReg .x24 = BitVec.ofNat 64 BBase →
      st.getReg .x25 = BitVec.ofNat 64 (outBase p k) →
      st.getReg .x26 = BitVec.ofNat 64 k →
      st.getReg .x27 = BitVec.ofNat 64 sb →
      HasB st k B → HasBestX st sb k bx →
      (∀ c : Fin k, c.val < r → (rdW st (outAddr p k c.val)).toInt = ∑ u : Fin k, bx u * B u c) →
      ∃ st', GuardedRunsLe regions image st st' (rem * 61 + 1) (rem * 69 + 1) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 370) ∧
        (∀ c : Fin k, (rdW st' (outAddr p k c.val)).toInt = ∑ u : Fin k, bx u * B u c) := by
    intro rem
    induction rem with
    | zero =>
      intro r st hrem hrk hpc' h5 _ _ _ _ _ _ _ hout'
      have hr_eq : r = k := by omega
      subst r
      let st1 := execInstrBr st (.BGE .x5 .x26 84)
      have hge : ¬(st.getReg .x5).slt (st.getReg .x26) := by
        rw [h5, ‹st.getReg .x26 = BitVec.ofNat 64 k›, BitVec.slt, bv64_toInt_ofNat_o k (by omega)]
        simp only [decide_eq_true_eq]; omega
      have hp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 370) := by
        dsimp only [st1, execInstrBr]; rw [ite_eq_left hge]; simp only [MachineState.setPC, hpc']; exact pc_bge_349_370
      exact ⟨st1, (GuardedRunsLe.of_exact (b_pure (regions := regions) st 349 _ (by decide) hpc' dec_349)).mono
        (by omega) (by simp [instructionCycles]), hp1, fun c => by rw [rdW_of_mem_eq_o (mem_exec_bge_o ..)]; exact hout' c c.isLt⟩
    | succ m ih =>
      intro r st hrem hrk hpc' h5 h23 h24 h25 h26 h27 hB' hBX' hout'
      have hrlt : r < k := by omega
      let a1 := execInstrBr st (.BGE .x5 .x26 84)
      have hslt : (st.getReg .x5).slt (st.getReg .x26) = true := by
        rw [h5, h26, BitVec.slt, decide_eq_true_eq, bv64_toInt_ofNat_o r (by omega), bv64_toInt_ofNat_o k (by omega)]; omega
      have pa1 : a1.pc = BitVec.ofNat 64 (4096 + 4 * 350) := by
        dsimp only [a1, execInstrBr]; rw [ite_eq_right (not_not.mpr hslt)]; exact b_pc_adv st 349 hpc'
      let a2 := execInstrBr a1 (.ADDI .x6 .x0 0)
      let a3 := execInstrBr a2 (.ADDI .x7 .x0 0)
      have pa2 : a2.pc = BitVec.ofNat 64 (4096 + 4 * 351) := (pc_exec_addi_o ..).trans (b_pc_adv a1 350 pa1)
      have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * 352) := (pc_exec_addi_o ..).trans (b_pc_adv a2 351 pa2)
      have ha3_mem : a3.mem = st.mem := by rw [mem_exec_addi_o, mem_exec_addi_o, mem_exec_bge_o]
      have r_hd := ((b_pure (regions := regions) st 349 _ (by decide) hpc' dec_349).thenDo
        (b_pure (regions := regions) a1 350 _ (by decide) pa1 dec_350)).thenDo
        (b_pure (regions := regions) a2 351 _ (by decide) pa2 dec_351)
      obtain ⟨b0, r_in, pb0, hb0_5, hb0_6, hm_b0, hb0_r⟩ :=
        hinner k 0 r a3 0 hrlt (by omega) (by omega) pa3
          (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_bge_o, h5])
          (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), show a2.getReg .x6 = a1.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0_o]; decide)
          (by rw [show a3.getReg .x7 = a2.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0_o]; decide)
          (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_bge_o, h23])
          (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_bge_o, h24])
          (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_bge_o, h25])
          (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_bge_o, h26])
          (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_bge_o, h27])
          (by simp) (hB'.of_eq fun _ _ _ => rdW_of_mem_eq_o ha3_mem _)
          (hBX'.of_eq hk.2 fun _ _ _ => rdW_of_mem_eq_o ha3_mem _)
          (fun c hc => by rw [rdW_of_mem_eq_o ha3_mem]; exact hout' c hc)
      let b1 := execInstrBr b0 (.SLLI .x28 .x5 3)
      let b2 := execInstrBr b1 (.ADD .x28 .x25 .x28)
      let b3 := execInstrBr b2 (.SD .x28 .x6 0)
      let b4 := execInstrBr b3 (.ADDI .x5 .x5 1)
      let b5 := execInstrBr b4 (.JAL .x0 2097072)
      have pb1 : b1.pc = BitVec.ofNat 64 (4096 + 4 * 366) := (pc_exec_slli_o ..).trans (b_pc_adv b0 365 pb0)
      have pb2 : b2.pc = BitVec.ofNat 64 (4096 + 4 * 367) := (pc_exec_add_o ..).trans (b_pc_adv b1 366 pb1)
      have pb3 : b3.pc = BitVec.ofNat 64 (4096 + 4 * 368) := (pc_exec_sd_o ..).trans (b_pc_adv b2 367 pb2)
      have pb4 : b4.pc = BitVec.ofNat 64 (4096 + 4 * 369) := (pc_exec_addi_o ..).trans (b_pc_adv b3 368 pb3)
      have ha367 : b2.getReg .x28 + signExtend12 0 = BitVec.ofNat 64 (outAddr p k r) := by
        have hb0_25 : b0.getReg .x25 = BitVec.ofNat 64 (outBase p k) := by
          rw [hb0_r .x25 (by decide) (by decide) (by decide) (by decide) (by decide),
            getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_addi_ne_o _ _ _ _ (by decide), getReg_exec_bge_o, h25]
        have hb1_25 : b1.getReg .x25 = BitVec.ofNat 64 (outBase p k) := (getReg_exec_slli_ne_o _ _ _ _ (by decide)).trans hb0_25
        have hv1 : b1.getReg .x28 = b0.getReg .x5 <<< (3#6).toNat := gr_pc_eq (by decide)
        have hv2 : b2.getReg .x28 = b1.getReg .x25 + b1.getReg .x28 := gr_pc_eq (by decide)
        have h28 : b2.getReg .x28 = BitVec.ofNat 64 (outBase p k + 8 * r) := by
          rw [hv2, hv1, hb1_25, hb0_5, show (3#6).toNat = 3 by decide, bv64_slli_o r 3 (by decide) (by omega), bv64_add_nat]
          congr 1; omega
        rw [h28, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp [outAddr]
      have r_tl := ((((b_pure (regions := regions) b0 365 _ (by decide) pb0 dec_365).thenDo
        (b_pure (regions := regions) b1 366 _ (by decide) pb1 dec_366)).thenDo
        (GuardedRuns.step_sd (regions := regions) (by decide) pb2 dec_367 ha367
          (by unfold MEMORY_BYTES; unfold outAddr; omega)
          (by unfold outAddr outBase riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
              have iw : inputLimbs p = 1 := by interval_cases p <;> decide
              rw [iw]; omega)
          (hperm.out_w r hrlt))).thenDo
        (b_pure (regions := regions) b3 368 _ (by decide) pb3 dec_368)).thenDo
        (b_pure (regions := regions) b4 369 _ (by decide) pb4 dec_369)
      have pb5 : b5.pc = BitVec.ofNat 64 (4096 + 4 * 349) := by
        dsimp only [b5, execInstrBr, MachineState.setPC]; rw [pb4]; exact pc_jal_369_349
      have hb2_mem : b2.mem = st.mem := by rw [mem_exec_add_o, mem_exec_slli_o, hm_b0, ha3_mem]
      have hb5_mem : ∀ a, a < 2 ^ 64 → rdW b5 a = if a = outAddr p k r then b0.getReg .x6 else rdW st a := by
        intro a ha
        rw [rdW_of_mem_eq_o ((mem_exec_jal_o ..).trans (mem_exec_addi_o ..)) a,
          rdW_exec_sd b2 .x28 .x6 0 (outAddr p k r) a ha367 (by unfold outAddr; omega) ha,
          rdW_of_mem_eq_o hb2_mem a, getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_slli_ne_o _ _ _ _ (by decide)]
      have hsum_bd : |∑ u : Fin k, bx u * B u ⟨r, hrlt⟩| ≤ 4 * (5 * 2 ^ 19) := by
        calc _ ≤ ∑ u : Fin k, |bx u * B u ⟨r, hrlt⟩| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u : Fin k, (5 * 2 ^ 19 : Int) := Finset.sum_le_sum fun u _ => by
              rw [abs_mul]; exact mul_le_mul (hbxbd u) (hBbd u ⟨r, hrlt⟩).le (abs_nonneg _) (by decide)
          _ = (k : Int) * (5 * 2 ^ 19) := by simp
          _ ≤ 4 * (5 * 2 ^ 19) := by nlinarith [show (k : Int) ≤ 4 by exact_mod_cast hk.2]
      have hb5_out : ∀ c : Fin k, c.val < r + 1 → (rdW b5 (outAddr p k c.val)).toInt = ∑ u : Fin k, bx u * B u c := by
        intro c hc
        rw [hb5_mem (outAddr p k c.val) (by unfold outAddr; omega)]
        by_cases heq : c.val = r
        · have hc_eq : c = ⟨r, hrlt⟩ := Fin.ext heq; subst hc_eq
          rw [if_pos rfl, hb0_6]; simp only [zero_add, Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _)]
          have := abs_le.mp hsum_bd; rw [bv64_toInt_ofInt_o _ (by omega) (by omega)]
        · rw [if_neg (by unfold outAddr; omega)]; exact hout' c (by omega)
      have hb5_B : HasB b5 k B := fun i j => by
        have hidx : k * i.val + j.val < k * k := by nlinarith [i.isLt, j.isLt]
        rw [hb5_mem (bAddr k i.val j.val) (by unfold bAddr; omega),
          if_neg (by unfold bAddr outAddr; omega)]; exact hB' i j
      have hb5_BX : HasBestX b5 sb k bx :=
        hBX'.of_eq hk.2 fun a h1 h2 => by rw [hb5_mem a (by omega), if_neg (by unfold outAddr; omega)]
      have hb5_keep : ∀ r' : Reg, r' ≠ .x5 → r' ≠ .x6 → r' ≠ .x7 → r' ≠ .x28 → r' ≠ .x29 → r' ≠ .x30 →
          b5.getReg r' = st.getReg r' := by
        intro r' h5' h6' h7' h28' h29' h30'
        rw [getReg_exec_jal_x0_o, getReg_exec_addi_ne_o _ _ _ _ h5'.symm, getReg_exec_sd_o, getReg_exec_add_ne_o _ _ _ _ h28'.symm, getReg_exec_slli_ne_o _ _ _ _ h28'.symm,
          hb0_r r' h6' h7' h28' h29' h30', getReg_exec_addi_ne_o _ _ _ _ h7'.symm, getReg_exec_addi_ne_o _ _ _ _ h6'.symm, getReg_exec_bge_o]
      have hb5_5 : b5.getReg .x5 = BitVec.ofNat 64 (r + 1) := by
        rw [getReg_exec_jal_x0_o, show b4.getReg .x5 = b3.getReg .x5 + signExtend12 1 from gr_pc_eq (by decide),
          getReg_exec_sd_o, getReg_exec_add_ne_o _ _ _ _ (by decide), getReg_exec_slli_ne_o _ _ _ _ (by decide), hb0_5, bv64_sext_1]
        exact (BitVec.ofNat_add r 1).symm
      obtain ⟨st', r_rest, pst', hout_f⟩ :=
        ih (r + 1) b5 (by omega) (by omega) pb5 hb5_5
          ((hb5_keep .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23)
          ((hb5_keep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24)
          ((hb5_keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25)
          ((hb5_keep .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26)
          ((hb5_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
          hb5_B hb5_BX hb5_out
      have r_step := ((GuardedRunsLe.of_exact r_hd).thenDo r_in).thenDo (GuardedRunsLe.of_exact r_tl)
      exact ⟨st', (r_step.thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega), pst', hout_f⟩
  obtain ⟨h0, r_out, ph0, hh0_out⟩ :=
    houter k 0 s1 (by omega) (by omega) p1
      (by rw [show s1.getReg .x5 = s.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0_o]; decide)
      (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), hs7])
      (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), hs8])
      (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), hs9])
      (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), hs10])
      (by rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), hs11])
      hB hBX (fun _ hc => by omega)
  -- `halt_ok`: `370..372`
  let h1 := execInstrBr h0 (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have ph1 : h1.pc = BitVec.ofNat 64 (4096 + 4 * 371) := (pc_exec_addi_o ..).trans (b_pc_adv h0 370 ph0)
  have ph2 : h2.pc = BitVec.ofNat 64 (4096 + 4 * 372) := (pc_exec_addi_o ..).trans (b_pc_adv h1 371 ph1)
  have r_halt := (b_pure (regions := regions) h0 370 _ (by decide) ph0 dec_370).thenDo
    (b_pure (regions := regions) h1 371 _ (by decide) ph1 dec_371)
  have hf_ecall : fetch image h2 = some (.base .ECALL) :=
    fetch_of_code image h2 372 (.base .ECALL) (by decide) ph2 dec_372
  have hh2_5 : h2.getReg .x5 = 1#64 := by
    rw [getReg_exec_addi_ne_o _ _ _ _ (by decide), show h1.getReg .x5 = h0.getReg .x0 + signExtend12 1 from gr_pc_eq (by decide), getReg_x0_o, bv64_sext_1]; decide
  have hh2_10 : h2.getReg .x10 = 0#64 := by
    rw [show h2.getReg .x10 = h1.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0_o]; decide
  have r_tot := ((GuardedRunsLe.of_exact r348).thenDo r_out).thenDo (GuardedRunsLe.of_exact r_halt)
  exact ⟨h2, r_tot.mono (by omega) (by simp only [instructionCycles]; omega), hf_ecall, hh2_5, hh2_10,
    fun r => by rw [rdW_of_mem_eq_o ((mem_exec_addi_o ..).trans (mem_exec_addi_o ..))]; exact hh0_out r⟩

end HermiteSVP.Dim4
