import Submission.Dim4BareissGram
import Submission.Dim4BareissM

/-! Complete RV64IM execution proof of `bareiss_gs` (`idx = 500..655`).

Given an integer basis `B` (`1 ≤ k ≤ 4`) with `det(B) ≠ 0`, `∀ l < k, gsNorm G l ≤ 2^36`,
and `∀ i, G i i ≤ 2^37`, `bareiss_gs` computes in scratch memory:
- `G[i][j]` at `gAddr sb i j` (`i, j < k`),
- `D[m] = bD G m` at `dAddr sb m 0` (`m ≤ k`),
- `LAM[i][j] = bLam G i j` at `lamAddr sb i j 0` (`j < i < k`),
preserving `B`, `out`, `X`, `BESTX`, `SAVE[1..3]`, and registers `s7, s8, s9, s10, s11`.
-/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem pc_beq_631_643 :
    BitVec.ofNat 64 (4096 + 4 * 631) + signExtend13 (48 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 643) := rfl

private theorem pc_jal_651_537 :
    BitVec.ofNat 64 (4096 + 4 * 651) + signExtend21 (2096696 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 537) := rfl

private theorem pc_blt_537_652 :
    BitVec.ofNat 64 (4096 + 4 * 537) + signExtend13 (460 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 652) := rfl

private theorem pc_jal_642_650 :
    BitVec.ofNat 64 (4096 + 4 * 642) + signExtend21 (32 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 650) := rfl

private theorem pc_bge_535_654 :
    BitVec.ofNat 64 (4096 + 4 * 535) + signExtend13 (476 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 654) := rfl

private theorem pc_jal_653_535 :
    BitVec.ofNat 64 (4096 + 4 * 653) + signExtend21 (2096680 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 535) := rfl

private theorem mem_exec_jal' (st : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr st (.JAL rd imm)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_addi' (st : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr st (.ADDI rd rs1 imm)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_bge (st : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr st (.BGE rs1 rs2 imm)).mem = st.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl

private theorem getReg_exec_bge (st : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr st (.BGE rs1 rs2 imm)).getReg r = st.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl

private theorem mem_exec_blt (st : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr st (.BLT rs1 rs2 imm)).mem = st.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl

private theorem getReg_exec_blt (st : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr st (.BLT rs1 rs2 imm)).getReg r = st.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl

private theorem mem_exec_ld' (st : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr st (.LD rd rs1 off)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_slli' (st : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr st (.SLLI rd rs1 sh)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_srai' (st : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr st (.SRAI rd rs1 sh)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_add' (st : State) (rd rs1 rs2 : Reg) :
    (execInstrBr st (.ADD rd rs1 rs2)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_mul' (st : State) (rd rs1 rs2 : Reg) :
    (execInstrBr st (.MUL rd rs1 rs2)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_srli' (st : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr st (.SRLI rd rs1 sh)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_beq' (st : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr st (.BEQ rs1 rs2 imm)).mem = st.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl

private theorem getReg_exec_beq' (st : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr st (.BEQ rs1 rs2 imm)).getReg r = st.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl

private theorem getReg_exec_jal_x0' (st : State) (imm : BitVec 21) (r : Reg) :
    (execInstrBr st (.JAL .x0 imm)).getReg r = st.getReg r := rfl

private theorem pc_exec_srai' (st : State) (rd rs1 : Reg) (sh : BitVec 6) :
    (execInstrBr st (.SRAI rd rs1 sh)).pc = st.pc + 4 := by cases rd <;> rfl

private theorem pc_exec_add' (st : State) (rd rs1 rs2 : Reg) :
    (execInstrBr st (.ADD rd rs1 rs2)).pc = st.pc + 4 := by cases rd <;> rfl

private theorem bv64_slli5_of_lt' (m : Nat) (hm : m < 2 ^ 59) :
    BitVec.ofNat 64 m <<< 5 = BitVec.ofNat 64 (32 * m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring

private theorem bv64_lam_off_bj (i j : Nat) (hj : j < i) (hi : i < 4) :
    ((BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 4095#12)) >>> 1 + BitVec.ofNat 64 j) <<< 5 =
      BitVec.ofNat 64 (32 * lamIdx i j) := by
  interval_cases i <;> interval_cases j <;> decide

theorem run_bareiss_bj {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hb : BareissBounds B) :
    let G := gramMat B
    ∀ (rem : Nat) (st : State) (i j : Nat) (hi : i < k) (hj : j ≤ i), j + rem = i + 1 →
    st.pc = BitVec.ofNat 64 (4096 + 4 * 537) →
    st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
    st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
    st.getReg .x27 = BitVec.ofNat 64 sb →
    st.getReg .x19 = BitVec.ofNat 64 i → st.getReg .x20 = BitVec.ofNat 64 j →
    HasB st k B → HasG st sb k G → HasD st sb i G → HasLamBefore st sb i j G →
    ∃ st', GuardedRunsLe regions image st st' (rem * 49050 + 2) (rem * 49250 + 2) ∧
      st'.pc = BitVec.ofNat 64 (4096 + 4 * 652) ∧
      HasB st' k B ∧ HasG st' sb k G ∧ HasD st' sb (i + 1) G ∧ HasLamBefore st' sb (i + 1) 0 G ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 128 ∨ sb + 608 ≤ a) → rdW st' a = rdW st a) ∧
      (∀ a, sb + 480 ≤ a → a < sb + 544 → rdW st' a = rdW st a) ∧
      st'.getReg .x19 = BitVec.ofNat 64 i ∧
      st'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ st'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      st'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ st'.getReg .x26 = BitVec.ofNat 64 k ∧
      st'.getReg .x27 = BitVec.ofNat 64 sb := by
  intro G rem
  induction rem with
  | zero =>
    intro st i j hi hj hji _ _ _ _ _ _ _ _ _ _ _ _
    omega
  | succ rem' ih =>
    intro st i j hi hjl hji hps g23 g24 g25 g26 g27 g19 g20 hBs hGs hDs hLs
    have hnot_lt : (st.getReg .x19).slt (st.getReg .x20) = false := by
      rw [g19, g20]
      simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          ite_eq_left (by omega), ite_eq_left (by omega)]
      exact decide_eq_false (by omega)
    -- Setup `T0 = sext(G[i][j])`, `s5 = 0` (`537..548`).
    let a1 := execInstrBr st (.BLT .x19 .x20 460)
    let a2 := execInstrBr a1 (.SLLI .x5 .x19 2)
    let a3 := execInstrBr a2 (.ADD .x5 .x5 .x20)
    let a4 := execInstrBr a3 (.SLLI .x5 .x5 3)
    let a5 := execInstrBr a4 (.ADD .x5 .x27 .x5)
    let a6 := execInstrBr a5 (.LD .x6 .x5 0)
    let a7 := execInstrBr a6 (.SRAI .x7 .x6 63)
    have pa1 : a1.pc = BitVec.ofNat 64 (4096 + 4 * 538) := by
      dsimp only [a1, execInstrBr]; rw [hnot_lt]; simp only [Bool.false_eq_true, ↓reduceIte, MachineState.setPC]
      exact b_pc_adv st 537 hps
    have pa2 := b_pc_adv a1 538 pa1; have pa3 := b_pc_adv a2 539 pa2
    have pa4 := b_pc_adv a3 540 pa3; have pa5 := b_pc_adv a4 541 pa4
    have pa6 := b_pc_adv a5 542 pa5; have pa7 := b_pc_adv a6 543 pa6
    have ha1_r : ∀ r : Reg, a1.getReg r = st.getReg r := getReg_exec_blt st .x19 .x20 460
    have ha_gij : a5.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (gAddr sb i j) := by
      have ha2_5 : a2.getReg .x5 = BitVec.ofNat 64 (i * 4) := by
        have h : a2.getReg .x5 = a1.getReg .x19 <<< (2 : BitVec 6).toNat := gr_pc_eq (by decide : Reg.x5 ≠ .x0)
        rw [h, ha1_r .x19, g19]; exact bv64_slli i 2 (by decide)
      have ha2_20 : a2.getReg .x20 = BitVec.ofNat 64 j := (gr_pc_ne (by decide : Reg.x5 ≠ .x20)).trans ((ha1_r .x20).trans g20)
      have ha3_5 : a3.getReg .x5 = BitVec.ofNat 64 (4 * i + j) := by
        have h : a3.getReg .x5 = a2.getReg .x5 + a2.getReg .x20 := gr_pc_eq (by decide : Reg.x5 ≠ .x0)
        rw [h, ha2_5, ha2_20, bv64_add_nat, Nat.mul_comm i 4]
      have ha4_5 : a4.getReg .x5 = BitVec.ofNat 64 (8 * (4 * i + j)) := by
        have h : a4.getReg .x5 = a3.getReg .x5 <<< (3 : BitVec 6).toNat := gr_pc_eq (by decide : Reg.x5 ≠ .x0)
        rw [h, ha3_5, show (3 : BitVec 6).toNat = 3 from rfl, bv64_slli _ 3 (by decide)]
        exact congrArg (BitVec.ofNat 64) (Nat.mul_comm _ _)
      have ha4_27 : a4.getReg .x27 = BitVec.ofNat 64 sb :=
        (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
        (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans ((ha1_r .x27).trans g27)
      have ha5_5 : a5.getReg .x5 = BitVec.ofNat 64 (gAddr sb i j) := by
        have h : a5.getReg .x5 = a4.getReg .x27 + a4.getReg .x5 := gr_pc_eq (by decide : Reg.x5 ≠ .x0)
        rw [h, ha4_27, ha4_5, bv64_add_nat]; rfl
      rw [ha5_5, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have r_a := (((((b_pure (regions := regions) st 537 _ (by decide) hps dec_537).thenDo
      (b_pure (regions := regions) a1 538 _ (by decide) pa1 dec_538)).thenDo (b_pure (regions := regions) a2 539 _ (by decide) pa2 dec_539)).thenDo
      (b_pure (regions := regions) a3 540 _ (by decide) pa3 dec_540)).thenDo (b_pure (regions := regions) a4 541 _ (by decide) pa4 dec_541)).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pa5 dec_542 ha_gij
        (by unfold MEMORY_BYTES gAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega)
        (by unfold gAddr; have := hsb.align; omega)
        (by rw [hsb.sb_eq, gAddr]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega))) |>.thenDo
      (b_pure (regions := regions) a6 543 _ (by decide) pa6 dec_543)
    have ha7_27 : a7.getReg .x27 = BitVec.ofNat 64 sb :=
      (gr_pc_ne (by decide : Reg.x7 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x6 ≠ .x27)).trans <|
      (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
      (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans ((ha1_r .x27).trans g27)
    have pa7' : a7.pc = BitVec.ofNat 64 (4096 + 4 * 544) := (pc_exec_srai' a6 .x7 .x6 63).trans pa7
    obtain ⟨a11, r_sd_t0, pa11, gra11, ma11⟩ :=
      run_sd256 hsb hperm (idx := 544) (rs1 := .x27) (r0 := .x6) (r1 := .x7) (r2 := .x7) (r3 := .x7)
        (base := 544) (soff := 0) (by decide) pa7' (by rw [Nat.add_zero]; exact ha7_27) rfl rfl rfl rfl
        (by unfold SCRATCH_BYTES; decide) (by decide) (by decide) (by decide) dec_544 dec_545 dec_546 dec_547
    let a12 := execInstrBr a11 (.ADDI .x21 .x0 0)
    have r_set0 := b_pure (regions := regions) a11 548 _ (by decide) pa11 dec_548
    have pa12 := b_pc_adv a11 548 pa11
    have ha12_m11 : a12.mem = a11.mem := mem_exec_addi' a11 .x21 .x0 0
    have ha5_m : a5.mem = st.mem :=
      (mem_exec_add' a4 .x5 .x27 .x5).trans <| (mem_exec_slli' a3 .x5 .x5 3).trans <|
      (mem_exec_add' a2 .x5 .x5 .x20).trans <| (mem_exec_slli' a1 .x5 .x19 2).trans (mem_exec_blt st .x19 .x20 460)
    have ha7_m : a7.mem = st.mem :=
      (mem_exec_srai' a6 .x7 .x6 63).trans <| (mem_exec_ld' a5 .x6 .x5 0).trans ha5_m
    have ha6_6 : a6.getReg .x6 = rdW st (gAddr sb i j) := by
      rw [b_ld_val a5 .x6 .x5 0 (gAddr sb i j) ha_gij (by decide)]
      simp only [rdW, MachineState.getMem, ha5_m]
    have ha12_t0 : readI256 a12 (t0Addr sb 0) = bminor G i j 0 := by
      have hw : ∀ limb < 4, rdW a12 (t0Addr sb limb) =
          if limb = 0 then rdW st (gAddr sb i j) else (rdW st (gAddr sb i j)).sshiftRight 63 := fun limb hl => by
        rw [show rdW a12 (t0Addr sb limb) = rdW a11 (t0Addr sb limb) by simp only [rdW, MachineState.getMem, ha12_m11],
            ma11 _ (by unfold t0Addr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega)]
        have h6' : a7.getReg .x6 = rdW st (gAddr sb i j) :=
          (gr_pc_ne (by decide : Reg.x7 ≠ .x6)).trans ha6_6
        have h7' : a7.getReg .x7 = (rdW st (gAddr sb i j)).sshiftRight 63 :=
          (gr_pc_eq (by decide : Reg.x7 ≠ .x0)).trans (congrArg (·.sshiftRight 63) ha6_6)
        interval_cases limb <;> simp [t0Addr, h6', h7']
      simp only [readI256, show t0Addr sb 0 + 8 = t0Addr sb 1 by unfold t0Addr; ring,
        show t0Addr sb 0 + 16 = t0Addr sb 2 by unfold t0Addr; ring,
        show t0Addr sb 0 + 24 = t0Addr sb 3 by unfold t0Addr; ring,
        hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide]
      rw [show bminor G i j 0 = G ⟨i, hi⟩ ⟨j, by omega⟩ by unfold bminor; simp [hi, show j < k by omega]]
      exact (toI256_sext64 (rdW st (gAddr sb i j))).trans (hGs ⟨i, hi⟩ ⟨j, by omega⟩)
    have ha12_mem : ∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ sb + 576 ≤ a) → rdW a12 a = rdW st a := fun a ha ho => by
      rw [show rdW a12 a = rdW a11 a by simp only [rdW, MachineState.getMem, ha12_m11], ma11 a ha]; split_ifs <;> try omega
      simp only [rdW, MachineState.getMem, ha7_m]
    have ha12_keep : ∀ r : Reg, r ≠ .x21 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → a12.getReg r = st.getReg r := fun r h21 h5 h6 h7 =>
      (gr_pc_ne h21.symm).trans <| (gra11 r).trans <|
      (gr_pc_ne h7.symm).trans <| (gr_pc_ne h6.symm).trans <|
      (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <|
      (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans (ha1_r r)
    have ha12_r : a12.getReg .x19 = BitVec.ofNat 64 i ∧ a12.getReg .x20 = BitVec.ofNat 64 j ∧
        a12.getReg .x21 = BitVec.ofNat 64 0 ∧ a12.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
        a12.getReg .x24 = BitVec.ofNat 64 BBase ∧ a12.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
        a12.getReg .x26 = BitVec.ofNat 64 k ∧ a12.getReg .x27 = BitVec.ofNat 64 sb :=
      ⟨(ha12_keep .x19 (by decide) (by decide) (by decide) (by decide)).trans g19,
       (ha12_keep .x20 (by decide) (by decide) (by decide) (by decide)).trans g20,
       by rw [show a12.getReg .x21 = a11.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide : Reg.x21 ≠ .x0),
              show a11.getReg .x0 = 0#64 by simp [MachineState.getReg]]; rfl,
       (ha12_keep .x23 (by decide) (by decide) (by decide) (by decide)).trans g23,
       (ha12_keep .x24 (by decide) (by decide) (by decide) (by decide)).trans g24,
       (ha12_keep .x25 (by decide) (by decide) (by decide) (by decide)).trans g25,
       (ha12_keep .x26 (by decide) (by decide) (by decide) (by decide)).trans g26,
       (ha12_keep .x27 (by decide) (by decide) (by decide) (by decide)).trans g27⟩
    have hb_lt_128 : ∀ a b : Fin k, bAddr k a.val b.val < sb + 128 := fun a b => by
      have := hsb.lo; unfold outAddr outBase riscvDimensionOutputBase inputBytes at this
      have hkw : inputLimbs p = 1 := by interval_cases p <;> decide
      rw [hkw] at this
      have hk2 : k * a.val + b.val < k * k := by
        have := Nat.mul_le_mul_left k (show a.val + 1 ≤ k by omega); rw [Nat.mul_succ] at this; omega
      unfold bAddr BBase; omega
    have hlam_lt_480 : ∀ i' j' : Nat, j' < i' → i' < k → ∀ l < 4, lamAddr sb i' j' l < sb + 480 := fun i' j' hji' hi' l hl => by
      have hi4' : i' < 4 := by omega
      have hj4' : j' < 4 := by omega
      unfold lamAddr lamIdx; interval_cases i' <;> interval_cases j' <;> omega
    have hsb_hi : sb + SCRATCH_BYTES < 2 ^ 64 := hsb.hi
    have hscr_val : SCRATCH_BYTES = 640 := rfl
    obtain ⟨bm, r_bm, pbm, hBbm, hGbm, hDbm, hLbm, hbm_val, hbm_mem, bm19, bm20, bm23, bm24, bm25, bm26, bm27⟩ :=
      run_bareiss_m hk hkp hp hsb hperm hb j a12 i j 0 hi hjl (by omega) pa12 ha12_r.2.2.2.1 ha12_r.2.2.2.2.1 ha12_r.2.2.2.2.2.1
        ha12_r.2.2.2.2.2.2.1 ha12_r.2.2.2.2.2.2.2 ha12_r.1 ha12_r.2.1 ha12_r.2.2.1
        (fun a b => by
          have hlt : bAddr k a.val b.val < sb + 128 := hb_lt_128 a b
          rw [ha12_mem _ (by omega) (Or.inl (by omega))]; exact hBs a b)
        (fun a b => by
          rw [ha12_mem _ (by unfold gAddr; omega) (Or.inl (by unfold gAddr; omega))]
          exact hGs a b)
        (fun m' hm' => readI256_eq_of_words
          (ha12_mem _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega)))
          (ha12_mem _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega)))
          (ha12_mem _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega)))
          (ha12_mem _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr; omega)))
          |>.trans (hDs m' hm'))
        (fun i' j' hji' hi' hord =>
          have hl := hlam_lt_480 i' j' hji' hi'
          readI256_eq_of_words
            (ha12_mem _ (by have := hl 0 (by decide); omega) (Or.inl (by have := hl 0 (by decide); omega)))
            (by rw [show lamAddr sb i' j' 0 + 8 = lamAddr sb i' j' 1 by unfold lamAddr; omega]; exact ha12_mem _ (by have := hl 1 (by decide); omega) (Or.inl (by have := hl 1 (by decide); omega)))
            (by rw [show lamAddr sb i' j' 0 + 16 = lamAddr sb i' j' 2 by unfold lamAddr; omega]; exact ha12_mem _ (by have := hl 2 (by decide); omega) (Or.inl (by have := hl 2 (by decide); omega)))
            (by rw [show lamAddr sb i' j' 0 + 24 = lamAddr sb i' j' 3 by unfold lamAddr; omega]; exact ha12_mem _ (by have := hl 3 (by decide); omega) (Or.inl (by have := hl 3 (by decide); omega)))
            |>.trans (hLs i' j' hji' hi' hord))
        ha12_t0
    -- Load `T0` (`627..630`), store to `LAM[i][j]` (`j < i`) or `D[i+1]` (`j = i`) (`631..649`).
    let c1 := execInstrBr bm (.LD .x5 .x27 544)
    let c2 := execInstrBr c1 (.LD .x6 .x27 552)
    let c3 := execInstrBr c2 (.LD .x7 .x27 560)
    let c4 := execInstrBr c3 (.LD .x28 .x27 568)
    have pc1 := b_pc_adv bm 627 pbm; have pc2 := b_pc_adv c1 628 pc1
    have pc3 := b_pc_adv c2 629 pc2; have pc4 := b_pc_adv c3 630 pc3
    have hbm_ad : ∀ off : Nat, off ≤ 640 → bm.getReg .x27 + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + off) :=
      fun off ho => by rw [bm27]; exact bv64_add_off sb off (by have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by omega)
    have hc1_27 : c1.getReg .x27 = bm.getReg .x27 := gr_pc_ne (by decide : Reg.x5 ≠ .x27)
    have hc2_27 : c2.getReg .x27 = bm.getReg .x27 := (gr_pc_ne (by decide : Reg.x6 ≠ .x27)).trans hc1_27
    have hc3_27 : c3.getReg .x27 = bm.getReg .x27 := (gr_pc_ne (by decide : Reg.x7 ≠ .x27)).trans hc2_27
    have r_c := ((GuardedRuns.step_ld (regions := regions) (by decide) pbm dec_627 (hbm_ad 544 (by decide))
        (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
        (by rw [hsb.sb_eq]; exact hperm.scr_r 544 (by unfold SCRATCH_BYTES; decide) (by decide))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pc1 dec_628 (by rw [hc1_27]; exact hbm_ad 552 (by decide))
        (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
        (by rw [hsb.sb_eq]; exact hperm.scr_r 552 (by unfold SCRATCH_BYTES; decide) (by decide)))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pc2 dec_629 (by rw [hc2_27]; exact hbm_ad 560 (by decide))
        (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
        (by rw [hsb.sb_eq]; exact hperm.scr_r 560 (by unfold SCRATCH_BYTES; decide) (by decide))) |>.thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pc3 dec_630 (by rw [hc3_27]; exact hbm_ad 568 (by decide))
        (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
        (by rw [hsb.sb_eq]; exact hperm.scr_r 568 (by unfold SCRATCH_BYTES; decide) (by decide)))
    have hc4_m : c4.mem = bm.mem :=
      (mem_exec_ld' c3 .x28 .x27 568).trans <| (mem_exec_ld' c2 .x7 .x27 560).trans <|
      (mem_exec_ld' c1 .x6 .x27 552).trans (mem_exec_ld' bm .x5 .x27 544)
    have hc4_val : toI256 (c4.getReg .x5) (c4.getReg .x6) (c4.getReg .x7) (c4.getReg .x28) = bminor G i j j := by
      have hm1 : c1.mem = bm.mem := mem_exec_ld' bm .x5 .x27 544
      have hm2 : c2.mem = bm.mem := (mem_exec_ld' c1 .x6 .x27 552).trans hm1
      have hm3 : c3.mem = bm.mem := (mem_exec_ld' c2 .x7 .x27 560).trans hm2
      have h5 : c4.getReg .x5 = rdW bm (sb + 544) :=
        (gr_pc_ne (by decide : Reg.x28 ≠ .x5)).trans <| (gr_pc_ne (by decide : Reg.x7 ≠ .x5)).trans <|
        (gr_pc_ne (by decide : Reg.x6 ≠ .x5)).trans (b_ld_val bm .x5 .x27 544 (sb + 544) (hbm_ad 544 (by decide)) (by decide))
      have h6 : c4.getReg .x6 = rdW bm (sb + 552) :=
        (gr_pc_ne (by decide : Reg.x28 ≠ .x6)).trans <| (gr_pc_ne (by decide : Reg.x7 ≠ .x6)).trans <|
        (b_ld_val c1 .x6 .x27 552 (sb + 552) (by rw [hc1_27]; exact hbm_ad 552 (by decide)) (by decide)).trans
        (by simp only [rdW, MachineState.getMem, hm1])
      have h7 : c4.getReg .x7 = rdW bm (sb + 560) :=
        (gr_pc_ne (by decide : Reg.x28 ≠ .x7)).trans <|
        (b_ld_val c2 .x7 .x27 560 (sb + 560) (by rw [hc2_27]; exact hbm_ad 560 (by decide)) (by decide)).trans
        (by simp only [rdW, MachineState.getMem, hm2])
      have h28 : c4.getReg .x28 = rdW bm (sb + 568) :=
        (b_ld_val c3 .x28 .x27 568 (sb + 568) (by rw [hc3_27]; exact hbm_ad 568 (by decide)) (by decide)).trans
        (by simp only [rdW, MachineState.getMem, hm3])
      rw [h5, h6, h7, h28]
      have ht : readI256 bm (t0Addr sb 0) = toI256 (rdW bm (sb + 544)) (rdW bm (sb + 552)) (rdW bm (sb + 560)) (rdW bm (sb + 568)) := by
        simp only [readI256, show t0Addr sb 0 = sb + 544 by unfold t0Addr; omega,
          show sb + 544 + 8 = sb + 552 by omega, show sb + 544 + 16 = sb + 560 by omega,
          show sb + 544 + 24 = sb + 568 by omega]
      exact ht.symm.trans hbm_val
    have hc4_keep : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → c4.getReg r = bm.getReg r := fun r h5 h6 h7 h28 =>
      (gr_pc_ne h28.symm).trans <| (gr_pc_ne h7.symm).trans <| (gr_pc_ne h6.symm).trans (gr_pc_ne h5.symm)
    have hc4_r : c4.getReg .x19 = BitVec.ofNat 64 i ∧ c4.getReg .x20 = BitVec.ofNat 64 j ∧
        c4.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ c4.getReg .x24 = BitVec.ofNat 64 BBase ∧
        c4.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ c4.getReg .x26 = BitVec.ofNat 64 k ∧
        c4.getReg .x27 = BitVec.ofNat 64 sb :=
      ⟨(hc4_keep .x19 (by decide) (by decide) (by decide) (by decide)).trans bm19,
       (hc4_keep .x20 (by decide) (by decide) (by decide) (by decide)).trans bm20,
       (hc4_keep .x23 (by decide) (by decide) (by decide) (by decide)).trans bm23,
       (hc4_keep .x24 (by decide) (by decide) (by decide) (by decide)).trans bm24,
       (hc4_keep .x25 (by decide) (by decide) (by decide) (by decide)).trans bm25,
       (hc4_keep .x26 (by decide) (by decide) (by decide) (by decide)).trans bm26,
       (hc4_keep .x27 (by decide) (by decide) (by decide) (by decide)).trans bm27⟩
    by_cases hjeq : j = i
    · subst j
      have hrem0 : rem' = 0 := by omega
      subst rem'
      let f0 := execInstrBr c4 (.BEQ .x20 .x19 48)
      let f1 := execInstrBr f0 (.ADDI .x29 .x19 1)
      let f2 := execInstrBr f1 (.SLLI .x29 .x29 5)
      let f3 := execInstrBr f2 (.ADD .x29 .x27 .x29)
      have pf0 : f0.pc = BitVec.ofNat 64 (4096 + 4 * 643) := by
        have heq : (c4.getReg .x20 == c4.getReg .x19) = true := beq_iff_eq.mpr (by rw [hc4_r.1, hc4_r.2.1])
        have hpc4 : c4.pc = BitVec.ofNat 64 (4096 + 4 * 631) := pc4
        dsimp only [f0, execInstrBr]; rw [ite_eq_left heq]; simp only [MachineState.setPC, hpc4]; exact pc_beq_631_643
      have pf1 := b_pc_adv f0 643 pf0; have pf2 := b_pc_adv f1 644 pf1; have pf3 := b_pc_adv f2 645 pf2
      have r_sd_pre := (((b_pure (regions := regions) c4 631 _ (by decide) pc4 dec_631).thenDo
        (b_pure (regions := regions) f0 643 _ (by decide) pf0 dec_643)).thenDo (b_pure (regions := regions) f1 644 _ (by decide) pf1 dec_644)).thenDo
        (b_pure (regions := regions) f2 645 _ (by decide) pf2 dec_645)
      have hf3_keep : ∀ r : Reg, r ≠ .x29 → f3.getReg r = c4.getReg r := fun r hr =>
        (gr_pc_ne hr.symm).trans <| (gr_pc_ne hr.symm).trans <| (gr_pc_ne hr.symm).trans (getReg_exec_beq' c4 .x20 .x19 48 r)
      have hf3_m : f3.mem = bm.mem :=
        (mem_exec_add' f2 .x29 .x27 .x29).trans <| (mem_exec_slli' f1 .x29 .x29 5).trans <|
        (mem_exec_addi' f0 .x29 .x19 1).trans <| (mem_exec_beq' c4 .x20 .x19 48).trans hc4_m
      have hf3_29 : f3.getReg .x29 = BitVec.ofNat 64 (sb + 32 * (i + 1)) := by
        have h1 : f1.getReg .x29 = BitVec.ofNat 64 (i + 1) := by
          rw [show f1.getReg .x29 = f0.getReg .x19 + signExtend12 1 from gr_pc_eq (by decide : Reg.x29 ≠ .x0),
              getReg_exec_beq' c4 .x20 .x19 48 .x19, hc4_r.1]
          exact bv64_add_off i 1 (by omega) (by decide)
        have h2 : f2.getReg .x29 = BitVec.ofNat 64 (32 * (i + 1)) := by
          rw [show f2.getReg .x29 = f1.getReg .x29 <<< 5 from gr_pc_eq (by decide : Reg.x29 ≠ .x0), h1]
          exact bv64_slli5_of_lt' (i + 1) (by omega)
        have h2_27 : f2.getReg .x27 = BitVec.ofNat 64 sb :=
          (gr_pc_ne (by decide : Reg.x29 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x29 ≠ .x27)).trans <|
          (getReg_exec_beq' c4 .x20 .x19 48 .x27).trans hc4_r.2.2.2.2.2.2
        rw [show f3.getReg .x29 = f2.getReg .x27 + f2.getReg .x29 from gr_pc_eq (by decide : Reg.x29 ≠ .x0), h2_27, h2, bv64_add_nat]
      obtain ⟨f7, r_sdd, pf7, grf7, mf7⟩ :=
        run_sd256 hsb hperm (idx := 646) (rs1 := .x29) (r0 := .x5) (r1 := .x6) (r2 := .x7) (r3 := .x28)
          (base := 128) (soff := 32 * (i + 1)) (by decide) pf3 hf3_29 rfl rfl rfl rfl
          (by omega) (by omega) (by decide) (by decide) dec_646 dec_647 dec_648 dec_649
      let f8 := execInstrBr f7 (.ADDI .x20 .x20 1)
      let f9 := execInstrBr f8 (.JAL .x0 2096696)
      let f10 := execInstrBr f9 (.BLT .x19 .x20 460)
      have pf8 := b_pc_adv f7 650 pf7
      have pf9 : f9.pc = BitVec.ofNat 64 (4096 + 4 * 537) := by
        have h1 : f9.pc = f8.pc + signExtend21 (2096696 : BitVec 21) := rfl
        have h2 : f8.pc = BitVec.ofNat 64 (4096 + 4 * 651) := pf8
        rw [h1, h2]; exact pc_jal_651_537
      have hf9_19 : f9.getReg .x19 = BitVec.ofNat 64 i :=
        (getReg_exec_jal_x0' f8 2096696 .x19).trans <| (gr_pc_ne (by decide : Reg.x20 ≠ .x19)).trans <|
        (grf7 .x19).trans ((hf3_keep .x19 (by decide)).trans hc4_r.1)
      have hf9_20 : f9.getReg .x20 = BitVec.ofNat 64 (i + 1) := by
        have hf7_20 : f7.getReg .x20 = BitVec.ofNat 64 i := (grf7 .x20).trans ((hf3_keep .x20 (by decide)).trans hc4_r.2.1)
        rw [getReg_exec_jal_x0' f8 2096696 .x20,
            show f8.getReg .x20 = f7.getReg .x20 + signExtend12 1 from gr_pc_eq (by decide : Reg.x20 ≠ .x0), hf7_20]
        exact bv64_add_off i 1 (by omega) (by decide)
      have pf10 : f10.pc = BitVec.ofNat 64 (4096 + 4 * 652) := by
        have hlt' : (f9.getReg .x19).slt (f9.getReg .x20) = true := by
          rw [hf9_19, hf9_20]; exact b_slt_of_nat_lt (by omega) (by omega) (by omega)
        dsimp only [f10, execInstrBr]; rw [ite_eq_left hlt']; simp only [MachineState.setPC, pf9]; exact pc_blt_537_652
      have r_end := ((b_pure (regions := regions) f7 650 _ (by decide) pf7 dec_650).thenDo (b_pure (regions := regions) f8 651 _ (by decide) pf8 dec_651)).thenDo
        (b_pure (regions := regions) f9 537 _ (by decide) pf9 dec_537)
      have hf10_m7 : f10.mem = f7.mem :=
        (mem_exec_blt f9 .x19 .x20 460).trans <| (mem_exec_jal' f8 .x0 2096696).trans (mem_exec_addi' f7 .x20 .x20 1)
      have hf10_mem : ∀ a, a < 2 ^ 64 →
          rdW f10 a =
            if a = dAddr sb (i + 1) 0 then c4.getReg .x5
            else if a = dAddr sb (i + 1) 1 then c4.getReg .x6
            else if a = dAddr sb (i + 1) 2 then c4.getReg .x7
            else if a = dAddr sb (i + 1) 3 then c4.getReg .x28
            else rdW bm a := fun a ha => by
        rw [show rdW f10 a = rdW f7 a by simp only [rdW, MachineState.getMem, hf10_m7], mf7 a ha]
        rw [show sb + 32 * (i + 1) + 128 = dAddr sb (i + 1) 0 by unfold dAddr; omega,
            show dAddr sb (i + 1) 0 + 8 = dAddr sb (i + 1) 1 by unfold dAddr; omega,
            show dAddr sb (i + 1) 0 + 16 = dAddr sb (i + 1) 2 by unfold dAddr; omega,
            show dAddr sb (i + 1) 0 + 24 = dAddr sb (i + 1) 3 by unfold dAddr; omega,
            hf3_keep .x5 (by decide), hf3_keep .x6 (by decide), hf3_keep .x7 (by decide), hf3_keep .x28 (by decide),
            show rdW f3 a = rdW bm a by simp only [rdW, MachineState.getMem, hf3_m]]
      have htot := ((((((GuardedRunsLe.of_exact (by simpa only [instructionCycles] using (r_a.thenDo r_sd_t0).thenDo r_set0)).thenDo
        r_bm).thenDo
        (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_c))).thenDo
        (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_sd_pre))).thenDo
        (GuardedRunsLe.of_exact r_sdd)).thenDo
        (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_end)))
      have hf10_keep : ∀ r : Reg, r ≠ .x20 → r ≠ .x29 → f10.getReg r = c4.getReg r := fun r h20 h29 =>
        (getReg_exec_blt f9 .x19 .x20 460 r).trans <| (getReg_exec_jal_x0' f8 2096696 r).trans <|
        (gr_pc_ne h20.symm).trans <| (grf7 r).trans (hf3_keep r h29)
      have hf10_old_all : ∀ a, a < sb + 480 → (∀ l < 4, a ≠ dAddr sb (i + 1) l) → rdW f10 a = rdW st a := by
        intro a ha hne
        have hlt : a < 2 ^ 64 := by omega
        have hmem_bm : rdW bm a = rdW a12 a := hbm_mem a hlt (Or.inl (by omega))
        have hmem_a12 : rdW a12 a = rdW st a := ha12_mem a hlt (Or.inl (by omega))
        have h0 := hne 0 (by decide)
        have h1 := hne 1 (by decide)
        have h2 := hne 2 (by decide)
        have h3 := hne 3 (by decide)
        rw [hf10_mem a hlt, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
        exact hmem_bm.trans hmem_a12
      refine ⟨f10, htot.mono (by omega) (by omega), pf10,
        fun a b => by
          have hlt : bAddr k a.val b.val < sb + 128 := hb_lt_128 a b
          rw [hf10_mem _ (by omega)]; split_ifs <;> try (unfold dAddr at *; omega)
          rw [hbm_mem _ (by omega) (Or.inl (by omega)), ha12_mem _ (by omega) (Or.inl (by omega))]; exact hBs a b,
        fun a b => by
          rw [hf10_mem _ (by unfold gAddr; omega)]; split_ifs <;> try (unfold dAddr gAddr at *; omega)
          rw [hbm_mem _ (by unfold gAddr; omega) (Or.inl (by unfold gAddr; omega)),
              ha12_mem _ (by unfold gAddr; omega) (Or.inl (by unfold gAddr; omega))]
          exact hGs a b,
        fun m' hm' => by
          by_cases hm_eq : m' = i + 1
          · subst m'
            have h0 := hf10_mem (dAddr sb (i + 1) 0) (by unfold dAddr; omega)
            have h1 := hf10_mem (dAddr sb (i + 1) 1) (by unfold dAddr; omega)
            have h2 := hf10_mem (dAddr sb (i + 1) 2) (by unfold dAddr; omega)
            have h3 := hf10_mem (dAddr sb (i + 1) 3) (by unfold dAddr; omega)
            simp only [readI256, show dAddr sb (i + 1) 0 + 8 = dAddr sb (i + 1) 1 by unfold dAddr; ring,
              show dAddr sb (i + 1) 0 + 16 = dAddr sb (i + 1) 2 by unfold dAddr; ring,
              show dAddr sb (i + 1) 0 + 24 = dAddr sb (i + 1) 3 by unfold dAddr; ring, h0, h1, h2, h3]
            simp [dAddr, hc4_val, bD]
          · exact readI256_eq_of_words
              (hf10_old_all _ (by unfold dAddr; omega) (fun _ _ => by unfold dAddr; omega))
              (hf10_old_all _ (by unfold dAddr; omega) (fun _ _ => by unfold dAddr; omega))
              (hf10_old_all _ (by unfold dAddr; omega) (fun _ _ => by unfold dAddr; omega))
              (hf10_old_all _ (by unfold dAddr; omega) (fun _ _ => by unfold dAddr; omega))
              |>.trans (hDs m' (by omega)),
        fun i' j' hji' hi' hord =>
          have hl := hlam_lt_480 i' j' hji' hi'
          have hord' : i' < i ∨ (i' = i ∧ j' < i) := by omega
          readI256_eq_of_words
            (hf10_old_all _ (by have := hl 0 (by decide); omega) (fun _ _ => by unfold dAddr lamAddr; omega))
            (by rw [show lamAddr sb i' j' 0 + 8 = lamAddr sb i' j' 1 by unfold lamAddr; omega]; exact hf10_old_all _ (by have := hl 1 (by decide); omega) (fun _ _ => by unfold dAddr lamAddr; omega))
            (by rw [show lamAddr sb i' j' 0 + 16 = lamAddr sb i' j' 2 by unfold lamAddr; omega]; exact hf10_old_all _ (by have := hl 2 (by decide); omega) (fun _ _ => by unfold dAddr lamAddr; omega))
            (by rw [show lamAddr sb i' j' 0 + 24 = lamAddr sb i' j' 3 by unfold lamAddr; omega]; exact hf10_old_all _ (by have := hl 3 (by decide); omega) (fun _ _ => by unfold dAddr lamAddr; omega))
            |>.trans (hLs i' j' hji' hi' hord'),
        fun a hlt ha => by
          rw [hf10_mem a hlt]; split_ifs <;> try (unfold dAddr at *; omega)
          exact (hbm_mem a hlt (by omega)).trans (ha12_mem a hlt (by omega)),
        fun a h1 h2 => by
          rw [hf10_mem a (by omega)]; split_ifs <;> try (unfold dAddr at *; omega)
          exact (hbm_mem a (by omega) (Or.inl h2)).trans (ha12_mem a (by omega) (Or.inl h2)),
        (hf10_keep .x19 (by decide) (by decide)).trans hc4_r.1,
        (hf10_keep .x23 (by decide) (by decide)).trans hc4_r.2.2.1,
        (hf10_keep .x24 (by decide) (by decide)).trans hc4_r.2.2.2.1,
        (hf10_keep .x25 (by decide) (by decide)).trans hc4_r.2.2.2.2.1,
        (hf10_keep .x26 (by decide) (by decide)).trans hc4_r.2.2.2.2.2.1,
        (hf10_keep .x27 (by decide) (by decide)).trans hc4_r.2.2.2.2.2.2⟩
    · have hjlt : j < i := by omega
      have hne : c4.getReg .x20 ≠ c4.getReg .x19 := fun heq => by
        have := congrArg BitVec.toNat heq; rw [hc4_r.1, hc4_r.2.1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact hjeq this
      let f0 := execInstrBr c4 (.BEQ .x20 .x19 48)
      let f1 := execInstrBr f0 (.ADDI .x29 .x19 4095)
      let f2 := execInstrBr f1 (.MUL .x29 .x19 .x29)
      let f3 := execInstrBr f2 (.SRLI .x29 .x29 1)
      let f4 := execInstrBr f3 (.ADD .x29 .x29 .x20)
      let f5 := execInstrBr f4 (.SLLI .x29 .x29 5)
      let f6 := execInstrBr f5 (.ADD .x29 .x27 .x29)
      have pf0 : f0.pc = BitVec.ofNat 64 (4096 + 4 * 632) := by
        have hf : (c4.getReg .x20 == c4.getReg .x19) = false := beq_eq_false_iff_ne.mpr hne
        dsimp only [f0, execInstrBr]; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, MachineState.setPC]
        exact b_pc_adv c4 631 pc4
      have pf1 := b_pc_adv f0 632 pf0; have pf2 := b_pc_adv f1 633 pf1; have pf3 := b_pc_adv f2 634 pf2
      have pf4 := b_pc_adv f3 635 pf3; have pf5 := b_pc_adv f4 636 pf4; have pf6 := b_pc_adv f5 637 pf5
      have r_sl_pre := ((((((b_pure (regions := regions) c4 631 _ (by decide) pc4 dec_631).thenDo
        (b_pure (regions := regions) f0 632 _ (by decide) pf0 dec_632)).thenDo (b_pure (regions := regions) f1 633 _ (by decide) pf1 dec_633)).thenDo
        (b_pure (regions := regions) f2 634 _ (by decide) pf2 dec_634)).thenDo (b_pure (regions := regions) f3 635 _ (by decide) pf3 dec_635)).thenDo
        (b_pure (regions := regions) f4 636 _ (by decide) pf4 dec_636)).thenDo (b_pure (regions := regions) f5 637 _ (by decide) pf5 dec_637)
      have hf6_keep : ∀ r : Reg, r ≠ .x29 → f6.getReg r = c4.getReg r := fun r hr =>
        (gr_pc_ne hr.symm).trans <| (gr_pc_ne hr.symm).trans <| (gr_pc_ne hr.symm).trans <|
        (gr_pc_ne hr.symm).trans <| (gr_pc_ne hr.symm).trans <| (gr_pc_ne hr.symm).trans (getReg_exec_beq' c4 .x20 .x19 48 r)
      have hf6_m : f6.mem = bm.mem :=
        (mem_exec_add' f5 .x29 .x27 .x29).trans <| (mem_exec_slli' f4 .x29 .x29 5).trans <|
        (mem_exec_add' f3 .x29 .x29 .x20).trans <| (mem_exec_srli' f2 .x29 .x29 1).trans <|
        (mem_exec_mul' f1 .x29 .x19 .x29).trans <| (mem_exec_addi' f0 .x29 .x19 4095).trans <|
        (mem_exec_beq' c4 .x20 .x19 48).trans hc4_m
      have hf6_29 : f6.getReg .x29 = BitVec.ofNat 64 (sb + 32 * lamIdx i j) := by
        have h1 : f1.getReg .x29 = BitVec.ofNat 64 i + signExtend12 4095#12 := by
          rw [show f1.getReg .x29 = f0.getReg .x19 + signExtend12 4095#12 from gr_pc_eq (by decide : Reg.x29 ≠ .x0),
              getReg_exec_beq' c4 .x20 .x19 48 .x19, hc4_r.1]
        have h1_19 : f1.getReg .x19 = BitVec.ofNat 64 i :=
          (gr_pc_ne (by decide : Reg.x29 ≠ .x19)).trans ((getReg_exec_beq' c4 .x20 .x19 48 .x19).trans hc4_r.1)
        have h2 : f2.getReg .x29 = BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 4095#12) := by
          rw [show f2.getReg .x29 = f1.getReg .x19 * f1.getReg .x29 from gr_pc_eq (by decide : Reg.x29 ≠ .x0), h1_19, h1]
        have h3 : f3.getReg .x29 = (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 4095#12)) >>> 1 := by
          rw [show f3.getReg .x29 = f2.getReg .x29 >>> 1 from gr_pc_eq (by decide : Reg.x29 ≠ .x0), h2]
        have h3_20 : f3.getReg .x20 = BitVec.ofNat 64 j :=
          (gr_pc_ne (by decide : Reg.x29 ≠ .x20)).trans <| (gr_pc_ne (by decide : Reg.x29 ≠ .x20)).trans <|
          (gr_pc_ne (by decide : Reg.x29 ≠ .x20)).trans ((getReg_exec_beq' c4 .x20 .x19 48 .x20).trans hc4_r.2.1)
        have h4 : f4.getReg .x29 = (BitVec.ofNat 64 i * (BitVec.ofNat 64 i + signExtend12 4095#12)) >>> 1 + BitVec.ofNat 64 j := by
          rw [show f4.getReg .x29 = f3.getReg .x29 + f3.getReg .x20 from gr_pc_eq (by decide : Reg.x29 ≠ .x0), h3, h3_20]
        have h5 : f5.getReg .x29 = BitVec.ofNat 64 (32 * lamIdx i j) := by
          rw [show f5.getReg .x29 = f4.getReg .x29 <<< 5 from gr_pc_eq (by decide : Reg.x29 ≠ .x0), h4]
          exact bv64_lam_off_bj i j hjlt (by omega)
        have h5_27 : f5.getReg .x27 = BitVec.ofNat 64 sb :=
          (gr_pc_ne (by decide : Reg.x29 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x29 ≠ .x27)).trans <|
          (gr_pc_ne (by decide : Reg.x29 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x29 ≠ .x27)).trans <|
          (gr_pc_ne (by decide : Reg.x29 ≠ .x27)).trans ((getReg_exec_beq' c4 .x20 .x19 48 .x27).trans hc4_r.2.2.2.2.2.2)
        rw [show f6.getReg .x29 = f5.getReg .x27 + f5.getReg .x29 from gr_pc_eq (by decide : Reg.x29 ≠ .x0), h5_27, h5, bv64_add_nat]
      have pf6' : f6.pc = BitVec.ofNat 64 (4096 + 4 * 638) := (pc_exec_add' f5 .x29 .x27 .x29).trans pf6
      obtain ⟨f10, r_sdl, pf10, grf10, mf10⟩ :=
        run_sd256 hsb hperm (idx := 638) (rs1 := .x29) (r0 := .x5) (r1 := .x6) (r2 := .x7) (r3 := .x28)
          (base := 288) (soff := 32 * lamIdx i j) (by decide) pf6' hf6_29 rfl rfl rfl rfl
          (by have := hlam_lt_480 i j hjlt hi 0 (by decide); unfold lamAddr at this; omega)
          (by omega) (by decide) (by decide) dec_638 dec_639 dec_640 dec_641
      let f11 := execInstrBr f10 (.JAL .x0 32)
      let f12 := execInstrBr f11 (.ADDI .x20 .x20 1)
      let f13 := execInstrBr f12 (.JAL .x0 2096696)
      have pf11 : f11.pc = BitVec.ofNat 64 (4096 + 4 * 650) := by
        have h1 : f11.pc = f10.pc + signExtend21 (32 : BitVec 21) := rfl
        have h2 : f10.pc = BitVec.ofNat 64 (4096 + 4 * 642) := pf10
        rw [h1, h2]; exact pc_jal_642_650
      have pf12 := b_pc_adv f11 650 pf11
      have pf13 : f13.pc = BitVec.ofNat 64 (4096 + 4 * 537) := by
        have h1 : f13.pc = f12.pc + signExtend21 (2096696 : BitVec 21) := rfl
        have h2 : f12.pc = BitVec.ofNat 64 (4096 + 4 * 651) := pf12
        rw [h1, h2]; exact pc_jal_651_537
      have r_end := ((b_pure (regions := regions) f10 642 _ (by decide) pf10 dec_642).thenDo
        (b_pure (regions := regions) f11 650 _ (by decide) pf11 dec_650)).thenDo (b_pure (regions := regions) f12 651 _ (by decide) pf12 dec_651)
      have hf13_m10 : f13.mem = f10.mem :=
        (mem_exec_jal' f12 .x0 2096696).trans <| (mem_exec_addi' f11 .x20 .x20 1).trans (mem_exec_jal' f10 .x0 32)
      have hf13_mem : ∀ a, a < 2 ^ 64 →
          rdW f13 a =
            if a = lamAddr sb i j 0 then c4.getReg .x5
            else if a = lamAddr sb i j 1 then c4.getReg .x6
            else if a = lamAddr sb i j 2 then c4.getReg .x7
            else if a = lamAddr sb i j 3 then c4.getReg .x28
            else rdW bm a := fun a ha => by
        rw [show rdW f13 a = rdW f10 a by simp only [rdW, MachineState.getMem, hf13_m10], mf10 a ha]
        rw [show sb + 32 * lamIdx i j + 288 = lamAddr sb i j 0 by unfold lamAddr; omega,
            show lamAddr sb i j 0 + 8 = lamAddr sb i j 1 by unfold lamAddr; omega,
            show lamAddr sb i j 0 + 16 = lamAddr sb i j 2 by unfold lamAddr; omega,
            show lamAddr sb i j 0 + 24 = lamAddr sb i j 3 by unfold lamAddr; omega,
            hf6_keep .x5 (by decide), hf6_keep .x6 (by decide), hf6_keep .x7 (by decide), hf6_keep .x28 (by decide),
            show rdW f6 a = rdW bm a by simp only [rdW, MachineState.getMem, hf6_m]]
      have hf13_keep : ∀ r : Reg, r ≠ .x20 → r ≠ .x29 → f13.getReg r = c4.getReg r := fun r h20 h29 =>
        (getReg_exec_jal_x0' f12 2096696 r).trans <| (gr_pc_ne h20.symm).trans <|
        (getReg_exec_jal_x0' f10 32 r).trans <| (grf10 r).trans (hf6_keep r h29)
      have hf13_r : f13.getReg .x19 = BitVec.ofNat 64 i ∧ f13.getReg .x20 = BitVec.ofNat 64 (j + 1) ∧
          f13.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ f13.getReg .x24 = BitVec.ofNat 64 BBase ∧
          f13.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ f13.getReg .x26 = BitVec.ofNat 64 k ∧
          f13.getReg .x27 = BitVec.ofNat 64 sb :=
        ⟨(hf13_keep .x19 (by decide) (by decide)).trans hc4_r.1,
         by
           have hf11_20 : f11.getReg .x20 = BitVec.ofNat 64 j :=
             (getReg_exec_jal_x0' f10 32 .x20).trans <| (grf10 .x20).trans ((hf6_keep .x20 (by decide)).trans hc4_r.2.1)
           rw [getReg_exec_jal_x0' f12 2096696 .x20,
               show f12.getReg .x20 = f11.getReg .x20 + signExtend12 1 from gr_pc_eq (by decide : Reg.x20 ≠ .x0), hf11_20]
           exact bv64_add_off j 1 (by omega) (by decide),
         (hf13_keep .x23 (by decide) (by decide)).trans hc4_r.2.2.1,
         (hf13_keep .x24 (by decide) (by decide)).trans hc4_r.2.2.2.1,
         (hf13_keep .x25 (by decide) (by decide)).trans hc4_r.2.2.2.2.1,
         (hf13_keep .x26 (by decide) (by decide)).trans hc4_r.2.2.2.2.2.1,
         (hf13_keep .x27 (by decide) (by decide)).trans hc4_r.2.2.2.2.2.2⟩
      have hf13_old_all : ∀ a, a < sb + 480 → (∀ l < 4, a ≠ lamAddr sb i j l) → rdW f13 a = rdW st a := by
        intro a ha hne
        have hlt : a < 2 ^ 64 := by omega
        have hmem_bm : rdW bm a = rdW a12 a := hbm_mem a hlt (Or.inl (by omega))
        have hmem_a12 : rdW a12 a = rdW st a := ha12_mem a hlt (Or.inl (by omega))
        rw [hf13_mem a hlt, if_neg (hne 0 (by decide)), if_neg (hne 1 (by decide)),
            if_neg (hne 2 (by decide)), if_neg (hne 3 (by decide))]
        exact hmem_bm.trans hmem_a12
      have hf13_out : ∀ a, a < 2 ^ 64 → (a < sb + 128 ∨ sb + 608 ≤ a) → rdW f13 a = rdW st a := by
        intro a hlt ha
        have hlm := hlam_lt_480 i j hjlt hi
        have h0 : a ≠ lamAddr sb i j 0 := by have := hlm 0 (by decide); unfold lamAddr at *; omega
        have h1 : a ≠ lamAddr sb i j 1 := by have := hlm 1 (by decide); unfold lamAddr at *; omega
        have h2 : a ≠ lamAddr sb i j 2 := by have := hlm 2 (by decide); unfold lamAddr at *; omega
        have h3 : a ≠ lamAddr sb i j 3 := by have := hlm 3 (by decide); unfold lamAddr at *; omega
        rw [hf13_mem a hlt, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
        have hm1 : rdW bm a = rdW a12 a := hbm_mem a hlt (by omega)
        have hm2 : rdW a12 a = rdW st a := ha12_mem a hlt (by omega)
        exact hm1.trans hm2
      have hf13_xb : ∀ a, sb + 480 ≤ a → a < sb + 544 → rdW f13 a = rdW st a := by
        intro a h1 h2
        have hlt : a < 2 ^ 64 := by omega
        have hlm := hlam_lt_480 i j hjlt hi
        rw [hf13_mem a hlt,
            if_neg (by have := hlm 0 (by decide); omega), if_neg (by have := hlm 1 (by decide); omega),
            if_neg (by have := hlm 2 (by decide); omega), if_neg (by have := hlm 3 (by decide); omega)]
        have hm1 : rdW bm a = rdW a12 a := hbm_mem a hlt (Or.inl h2)
        have hm2 : rdW a12 a = rdW st a := ha12_mem a hlt (Or.inl h2)
        exact hm1.trans hm2
      obtain ⟨st', r_rest, p_end, hB', hG', hD', hL', hm1', hm2', s19', s23', s24', s25', s26', s27'⟩ :=
        ih f13 i (j + 1) hi (by omega) (by omega) pf13 hf13_r.2.2.1 hf13_r.2.2.2.1 hf13_r.2.2.2.2.1 hf13_r.2.2.2.2.2.1
          hf13_r.2.2.2.2.2.2 hf13_r.1 hf13_r.2.1
          (fun a b => by
            have hlt : bAddr k a.val b.val < sb + 128 := hb_lt_128 a b
            have hlm := hlam_lt_480 i j hjlt hi
            rw [hf13_mem _ (by omega)]; split_ifs <;> try (unfold lamAddr at *; omega)
            rw [hbm_mem _ (by omega) (Or.inl (by omega)), ha12_mem _ (by omega) (Or.inl (by omega))]; exact hBs a b)
          (fun a b => by
            have hlm := hlam_lt_480 i j hjlt hi
            rw [hf13_mem _ (by unfold gAddr; omega)]; split_ifs <;> try (unfold lamAddr gAddr at *; omega)
            rw [hbm_mem _ (by unfold gAddr; omega) (Or.inl (by unfold gAddr; omega)),
                ha12_mem _ (by unfold gAddr; omega) (Or.inl (by unfold gAddr; omega))]; exact hGs a b)
          (fun m' hm' =>
            readI256_eq_of_words
              (hf13_old_all _ (by unfold dAddr; omega) (fun _ _ => by unfold lamAddr dAddr; omega))
              (hf13_old_all _ (by unfold dAddr; omega) (fun _ _ => by unfold lamAddr dAddr; omega))
              (hf13_old_all _ (by unfold dAddr; omega) (fun _ _ => by unfold lamAddr dAddr; omega))
              (hf13_old_all _ (by unfold dAddr; omega) (fun _ _ => by unfold lamAddr dAddr; omega))
              |>.trans (hDs m' hm'))
          (fun i' j' hji' hi' hord => by
            by_cases heq : i' = i ∧ j' = j
            · rcases heq with ⟨hi_eq, hj_eq⟩
              subst i'
              subst j'
              have hlm := hlam_lt_480 i j hjlt hi
              have h0 := hf13_mem (lamAddr sb i j 0) (by have := hlm 0 (by decide); omega)
              have h1 := hf13_mem (lamAddr sb i j 1) (by have := hlm 1 (by decide); omega)
              have h2 := hf13_mem (lamAddr sb i j 2) (by have := hlm 2 (by decide); omega)
              have h3 := hf13_mem (lamAddr sb i j 3) (by have := hlm 3 (by decide); omega)
              simp only [readI256, show lamAddr sb i j 0 + 8 = lamAddr sb i j 1 by unfold lamAddr; ring,
                show lamAddr sb i j 0 + 16 = lamAddr sb i j 2 by unfold lamAddr; ring,
                show lamAddr sb i j 0 + 24 = lamAddr sb i j 3 by unfold lamAddr; ring, h0, h1, h2, h3]
              simp [lamAddr, hc4_val, bLam]
            · have hlm' := hlam_lt_480 i' j' hji' hi'
              have hne : ∀ l1 < 4, ∀ l2 < 4, lamAddr sb i' j' l1 ≠ lamAddr sb i j l2 := fun _ _ _ _ => by
                have hi4' : i' < 4 := by omega
                have hj4' : j' < 4 := by omega
                have hi4 : i < 4 := by omega
                have hj4 : j < 4 := by omega
                unfold lamAddr lamIdx; interval_cases i' <;> interval_cases j' <;> interval_cases i <;> interval_cases j <;> omega
              exact readI256_eq_of_words
                (hf13_old_all _ (by have := hlm' 0 (by decide); omega) (fun l2 hl2 => hne 0 (by decide) l2 hl2))
                (by rw [show lamAddr sb i' j' 0 + 8 = lamAddr sb i' j' 1 by unfold lamAddr; omega]; exact hf13_old_all _ (by have := hlm' 1 (by decide); omega) (fun l2 hl2 => hne 1 (by decide) l2 hl2))
                (by rw [show lamAddr sb i' j' 0 + 16 = lamAddr sb i' j' 2 by unfold lamAddr; omega]; exact hf13_old_all _ (by have := hlm' 2 (by decide); omega) (fun l2 hl2 => hne 2 (by decide) l2 hl2))
                (by rw [show lamAddr sb i' j' 0 + 24 = lamAddr sb i' j' 3 by unfold lamAddr; omega]; exact hf13_old_all _ (by have := hlm' 3 (by decide); omega) (fun l2 hl2 => hne 3 (by decide) l2 hl2))
                |>.trans (hLs i' j' hji' hi' (by omega)))
      have htot := ((((((GuardedRunsLe.of_exact (by simpa only [instructionCycles] using (r_a.thenDo r_sd_t0).thenDo r_set0)).thenDo
        r_bm).thenDo
        (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_c))).thenDo
        (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_sl_pre))).thenDo
        (GuardedRunsLe.of_exact r_sdl)).thenDo
        (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_end))).thenDo r_rest
      exact ⟨st', htot.mono (by omega) (by omega), p_end, hB', hG', hD', hL',
        fun a hlt ha => (hm1' a hlt ha).trans (hf13_out a hlt ha),
        fun a h1 h2 => (hm2' a h1 h2).trans (hf13_xb a h1 h2),
        s19', s23', s24', s25', s26', s27'⟩
-- Wait: use tight `run_bi` cycle bound using exact per-row cost (`i=0: ~50, i=1: ~250, i=2: ~12800, i=3: ~38000`, total `≤ 52,000`!).

theorem run_bareiss_bi {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hb : BareissBounds B) :
    let G := gramMat B
    ∀ (rem : Nat) (st : State) (i : Nat), i + rem = k →
    st.pc = BitVec.ofNat 64 (4096 + 4 * 535) →
    st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
    st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
    st.getReg .x27 = BitVec.ofNat 64 sb → st.getReg .x19 = BitVec.ofNat 64 i →
    HasB st k B → HasG st sb k G → HasD st sb i G → HasLamBefore st sb i 0 G →
    ∃ st', GuardedRunsLe regions image st st' (rem * 197000 + 1) (rem * 197500 + 1) ∧
      st'.pc = BitVec.ofNat 64 (4096 + 4 * 654) ∧
      HasB st' k B ∧ HasG st' sb k G ∧ HasD st' sb k G ∧ HasLam st' sb k G ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 128 ∨ sb + 608 ≤ a) → rdW st' a = rdW st a) ∧
      (∀ a, sb + 480 ≤ a → a < sb + 544 → rdW st' a = rdW st a) ∧
      st'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ st'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      st'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ st'.getReg .x26 = BitVec.ofNat 64 k ∧
      st'.getReg .x27 = BitVec.ofNat 64 sb := by
  intro G rem
  induction rem with
  | zero =>
    intro st i hik hps g23 g24 g25 g26 g27 g19 hBs hGs hDs hLs
    have hik' : i = k := by omega
    let t1 := execInstrBr st (.BGE .x19 .x26 476)
    have r1 := b_pure (regions := regions) st 535 _ (by decide) hps dec_535
    have hge : ¬(st.getReg .x19).slt (st.getReg .x26) := by rw [g19, g26, hik']; simp [BitVec.slt]
    have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 654) := by
      dsimp only [t1, execInstrBr]; rw [ite_eq_left hge]; simp only [MachineState.setPC, hps]; exact pc_bge_535_654
    have ht1_mem : t1.mem = st.mem := mem_exec_bge st .x19 .x26 476
    have ht1_r : ∀ r : Reg, t1.getReg r = st.getReg r := getReg_exec_bge st .x19 .x26 476
    exact ⟨t1, (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r1)).mono (by omega) (by omega),
      pt1,
      fun a b => by rw [show rdW t1 (bAddr k a.val b.val) = rdW st (bAddr k a.val b.val) by simp only [rdW, MachineState.getMem, ht1_mem]]; exact hBs a b,
      fun a b => by rw [show rdW t1 (gAddr sb a.val b.val) = rdW st (gAddr sb a.val b.val) by simp only [rdW, MachineState.getMem, ht1_mem]]; exact hGs a b,
      fun m' hm' => by rw [show readI256 t1 (dAddr sb m' 0) = readI256 st (dAddr sb m' 0) by simp only [readI256, rdW, MachineState.getMem, ht1_mem]]; exact hDs m' (by omega),
      fun i' j' hji' hi' hord => by rw [show readI256 t1 (lamAddr sb i' j' 0) = readI256 st (lamAddr sb i' j' 0) by simp only [readI256, rdW, MachineState.getMem, ht1_mem]]; exact hLs i' j' hji' hi' (by omega),
      fun _ _ _ => by simp only [rdW, MachineState.getMem, ht1_mem],
      fun _ _ _ => by simp only [rdW, MachineState.getMem, ht1_mem],
      (ht1_r .x23).trans g23,
      (ht1_r .x24).trans g24,
      (ht1_r .x25).trans g25,
      (ht1_r .x26).trans g26,
      (ht1_r .x27).trans g27⟩
  | succ rem' ih =>
    intro st i hik hps g23 g24 g25 g26 g27 g19 hBs hGs hDs hLs
    have hil : i < k := by omega
    have hlt : (st.getReg .x19).slt (st.getReg .x26) = true := by
      rw [g19, g26]; exact b_slt_of_nat_lt (by omega) (by omega) hil
    let t1 := execInstrBr st (.BGE .x19 .x26 476)
    let t2 := execInstrBr t1 (.ADDI .x20 .x0 0)
    have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 536) := by
      dsimp only [t1, execInstrBr]; rw [hlt]; simp only [MachineState.setPC]
      exact b_pc_adv st 535 hps
    have pt2 := b_pc_adv t1 536 pt1
    have r_p := (b_pure (regions := regions) st 535 _ (by decide) hps dec_535).thenDo (b_pure (regions := regions) t1 536 _ (by decide) pt1 dec_536)
    have ht2_k : ∀ r : Reg, r ≠ .x20 → t2.getReg r = st.getReg r := fun r hr =>
      (gr_pc_ne hr.symm).trans (getReg_exec_bge st .x19 .x26 476 r)
    have ht2_mem : t2.mem = st.mem := (mem_exec_addi' t1 .x20 .x0 0).trans (mem_exec_bge st .x19 .x26 476)
    obtain ⟨tm, r_bj, p_m, hBm, hGm, hDm, hLm, hm1, hm2, tm19, tm23, tm24, tm25, tm26, tm27⟩ :=
      run_bareiss_bj hk hkp hp hsb hperm hb (i + 1) t2 i 0 hil (by omega) (by omega) pt2
        ((ht2_k .x23 (by decide)).trans g23) ((ht2_k .x24 (by decide)).trans g24)
        ((ht2_k .x25 (by decide)).trans g25) ((ht2_k .x26 (by decide)).trans g26)
        ((ht2_k .x27 (by decide)).trans g27) ((ht2_k .x19 (by decide)).trans g19)
        (by rw [show t2.getReg .x20 = t1.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide : Reg.x20 ≠ .x0), show t1.getReg .x0 = 0#64 by simp [MachineState.getReg]]; rfl)
        (fun a b => by rw [show rdW t2 (bAddr k a.val b.val) = rdW st (bAddr k a.val b.val) by simp only [rdW, MachineState.getMem, ht2_mem]]; exact hBs a b)
        (fun a b => by rw [show rdW t2 (gAddr sb a.val b.val) = rdW st (gAddr sb a.val b.val) by simp only [rdW, MachineState.getMem, ht2_mem]]; exact hGs a b)
        (fun m' hm' => by rw [show readI256 t2 (dAddr sb m' 0) = readI256 st (dAddr sb m' 0) by simp only [readI256, rdW, MachineState.getMem, ht2_mem]]; exact hDs m' hm')
        (fun i' j' hji' hi' hord => by rw [show readI256 t2 (lamAddr sb i' j' 0) = readI256 st (lamAddr sb i' j' 0) by simp only [readI256, rdW, MachineState.getMem, ht2_mem]]; exact hLs i' j' hji' hi' hord)
    let u1 := execInstrBr tm (.ADDI .x19 .x19 1)
    let u2 := execInstrBr u1 (.JAL .x0 2096680)
    have pu1 := b_pc_adv tm 652 p_m
    have pu2 : u2.pc = BitVec.ofNat 64 (4096 + 4 * 535) := by
      have h1 : u2.pc = u1.pc + signExtend21 (2096680 : BitVec 21) := rfl
      have h2 : u1.pc = BitVec.ofNat 64 (4096 + 4 * 653) := pu1
      rw [h1, h2]; exact pc_jal_653_535
    have r_n := (b_pure (regions := regions) tm 652 _ (by decide) p_m dec_652).thenDo (b_pure (regions := regions) u1 653 _ (by decide) pu1 dec_653)
    have hu2_r : u2.getReg .x19 = BitVec.ofNat 64 (i + 1) ∧ u2.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
        u2.getReg .x24 = BitVec.ofNat 64 BBase ∧ u2.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
        u2.getReg .x26 = BitVec.ofNat 64 k ∧ u2.getReg .x27 = BitVec.ofNat 64 sb := by
      have hk_r : ∀ r : Reg, r ≠ .x19 → u2.getReg r = tm.getReg r := fun r hr => by
        have h : u2.getReg r = u1.getReg r := getReg_exec_jal_x0' u1 2096680 r
        rw [h]; exact gr_pc_ne hr.symm
      have h19 : u2.getReg .x19 = BitVec.ofNat 64 (i + 1) := by
        have h1 : u2.getReg .x19 = u1.getReg .x19 := getReg_exec_jal_x0' u1 2096680 .x19
        have h2 : u1.getReg .x19 = tm.getReg .x19 + signExtend12 1 := gr_pc_eq (by decide : Reg.x19 ≠ .x0)
        rw [h1, h2, tm19]; exact bv64_add_off i 1 (by omega) (by decide)
      exact ⟨h19, (hk_r .x23 (by decide)).trans tm23, (hk_r .x24 (by decide)).trans tm24,
        (hk_r .x25 (by decide)).trans tm25, (hk_r .x26 (by decide)).trans tm26, (hk_r .x27 (by decide)).trans tm27⟩
    have hu2_mem : u2.mem = tm.mem := (mem_exec_jal' u1 .x0 2096680).trans (mem_exec_addi' tm .x19 .x19 1)
    obtain ⟨st', r_rest, p_end, hB', hG', hD', hL', hm1', hm2', s23', s24', s25', s26', s27'⟩ :=
      ih u2 (i + 1) (by omega) pu2 hu2_r.2.1 hu2_r.2.2.1 hu2_r.2.2.2.1 hu2_r.2.2.2.2.1 hu2_r.2.2.2.2.2 hu2_r.1
        (fun a b => by rw [show rdW u2 (bAddr k a.val b.val) = rdW tm (bAddr k a.val b.val) by simp only [rdW, MachineState.getMem, hu2_mem]]; exact hBm a b)
        (fun a b => by rw [show rdW u2 (gAddr sb a.val b.val) = rdW tm (gAddr sb a.val b.val) by simp only [rdW, MachineState.getMem, hu2_mem]]; exact hGm a b)
        (fun m' hm' => by rw [show readI256 u2 (dAddr sb m' 0) = readI256 tm (dAddr sb m' 0) by simp only [readI256, rdW, MachineState.getMem, hu2_mem]]; exact hDm m' hm')
        (fun i' j' hji' hi' hord => by rw [show readI256 u2 (lamAddr sb i' j' 0) = readI256 tm (lamAddr sb i' j' 0) by simp only [readI256, rdW, MachineState.getMem, hu2_mem]]; exact hLm i' j' hji' hi' hord)
    have htot := ((GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_p)).thenDo r_bj).thenDo
      (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_n)) |>.thenDo r_rest
    exact ⟨st', htot.mono (by omega) (by omega), p_end, hB', hG', hD', hL',
      fun a hlt ha => (hm1' a hlt ha).trans ((show rdW u2 a = rdW tm a by simp only [rdW, MachineState.getMem, hu2_mem]).trans ((hm1 a hlt ha).trans (by simp only [rdW, MachineState.getMem, ht2_mem]))),
      fun a h1 h2 => (hm2' a h1 h2).trans ((show rdW u2 a = rdW tm a by simp only [rdW, MachineState.getMem, hu2_mem]).trans ((hm2 a h1 h2).trans (by simp only [rdW, MachineState.getMem, ht2_mem]))),
      s23', s24', s25', s26', s27'⟩

/-- **Complete `bareiss_gs` proof (`idx = 500..655`, ≤ 792,000 steps and ≤ 792,000 cycles).**
Computes `G`, `D[0..k] = bD G m`, and `LAM[i][j] = bLam G i j` (`j < i < k`) in scratch. -/
theorem run_bareiss_gs {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (s : State) (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 500))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hB : HasB s k B)
    (hdet : (Matrix.of B).det ≠ 0)
    (hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ))
    (hdiag : ∀ i : Fin k, gramMat B i i ≤ 2 ^ 37) :
    let G := gramMat B
    ∃ s', GuardedRunsLe regions image s s' 792000 792000 ∧
      s'.pc = (s.getReg .x1) &&& ~~~(1#64) ∧
      HasB s' k B ∧
      HasG s' sb k G ∧
      HasD s' sb k G ∧
      HasLam s' sb k G ∧
      MemOutside s' s sb (sb + 616) ∧
      (∀ a, sb + 480 ≤ a → a < sb + 544 → rdW s' a = rdW s a) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
      s'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      s'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
      s'.getReg .x26 = BitVec.ofNat 64 k ∧
      s'.getReg .x27 = BitVec.ofNat 64 sb := by
  intro G
  have hb := bareissBounds_of_hyp B hk hdet hgs hdiag
  obtain ⟨sd0, r_gd0, p_sd0, sd0_23, sd0_24, sd0_25, sd0_26, sd0_27, sd0_19,
      hsd0_B, hsd0_G, hD0, hsd0_out, hsd0_xb, hsd0_ra⟩ :=
    run_gram_and_d0 s hk hkp hp hsb hperm hb hpc hs7 hs8 hs9 hs10 hs11 hB
  obtain ⟨sb_end, r_bi, p_bi, hBf, hGf, hDf, hLf, hm1f, hm2f, sf23, sf24, sf25, sf26, sf27⟩ :=
    run_bareiss_bi hk hkp hp hsb hperm hb k sd0 0 (by omega) p_sd0
      sd0_23 sd0_24 sd0_25 sd0_26 sd0_27 sd0_19 hsd0_B hsd0_G hD0 (fun _ _ _ _ h => by omega)
  -- Step 7: Epilogue (`ld ra, 608(s11); ret` at `654..655`).
  let e1 := execInstrBr sb_end (.LD .x1 .x27 608)
  let e2 := execInstrBr e1 (.JALR .x0 .x1 0)
  have ha_ra' : sb_end.getReg .x27 + signExtend12 608 = BitVec.ofNat 64 (sb + 608) := by
    rw [sf27]; exact bv64_add_off sb 608 (by have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by decide)
  have r_ep1 := GuardedRuns.step_ld (regions := regions) (by decide) p_bi dec_654 ha_ra'
    (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
    (by rw [hsb.sb_eq]; exact hperm.scr_r 608 (by unfold SCRATCH_BYTES; decide) (by decide))
  have r_ep2 := b_pure (regions := regions) e1 655 _ (by decide) (b_pc_adv sb_end 654 p_bi) dec_655
  have htot := (r_gd0.thenDo r_bi).thenDo
    (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_ep1.thenDo r_ep2))
  refine ⟨e2, htot.mono (by omega) (by omega), ?_, hBf, hGf, hDf, hLf,
    fun a ha hne => (hm1f a ha (by omega)).trans (hsd0_out a ha hne),
    fun a h1 h2 => (hm2f a h1 h2).trans (hsd0_xb a h1 h2),
    by simp [e2, e1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, sf23],
    by simp [e2, e1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, sf24],
    by simp [e2, e1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, sf25],
    by simp [e2, e1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, sf26],
    by simp [e2, e1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, sf27]⟩
  change (e1.getReg .x1 + signExtend12 0) &&& ~~~1#64 = _
  rw [b_ld_val sb_end .x1 .x27 608 (sb + 608) ha_ra' (by decide),
      hm1f _ (by have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (Or.inr le_rfl), hsd0_ra]
  simp [signExtend12]

-- Shared lemmas moved here to decouple `Dim4LLL*` from `Dim4Enum*` for parallel compilation.

theorem HasG.of_eq {s s' : State} {sb k : Nat} {G : Matrix (Fin k) (Fin k) Int} (h : HasG s sb k G)
    (hk : k ≤ 4) (heq : ∀ a, sb ≤ a → a < sb + 128 → rdW s' a = rdW s a) : HasG s' sb k G :=
  fun i j => by rw [heq (gAddr sb i.val j.val) (by unfold gAddr; omega) (by unfold gAddr; omega)]; exact h i j

theorem HasD.of_eq {s s' : State} {sb k up : Nat} {G : Matrix (Fin k) (Fin k) Int} (h : HasD s sb up G)
    (hup : up ≤ 4) (heq : ∀ a, sb + 128 ≤ a → a < sb + 288 → rdW s' a = rdW s a) : HasD s' sb up G :=
  fun m hm => by
    rw [readI256_eq_of_words
      (heq _ (by unfold dAddr; omega) (by unfold dAddr; omega))
      (heq _ (by unfold dAddr; omega) (by unfold dAddr; omega))
      (heq _ (by unfold dAddr; omega) (by unfold dAddr; omega))
      (heq _ (by unfold dAddr; omega) (by unfold dAddr; omega))]
    exact h m hm

theorem HasLam.of_eq {s s' : State} {sb k : Nat} {G : Matrix (Fin k) (Fin k) Int} (h : HasLam s sb k G)
    (hk : k ≤ 4) (heq : ∀ a, sb + 288 ≤ a → a < sb + 480 → rdW s' a = rdW s a) : HasLam s' sb k G :=
  fun i' j' hji hi' hc => by
    have hli : lamIdx i' j' < 6 := by
      have hi4 : i' < 4 := by omega
      have hj4 : j' < 4 := by omega
      unfold lamIdx; interval_cases i' <;> interval_cases j' <;> decide
    rw [readI256_eq_of_words
      (heq _ (by unfold lamAddr; omega) (by unfold lamAddr; omega))
      (heq _ (by unfold lamAddr; omega) (by unfold lamAddr; omega))
      (heq _ (by unfold lamAddr; omega) (by unfold lamAddr; omega))
      (heq _ (by unfold lamAddr; omega) (by unfold lamAddr; omega))]
    exact h i' j' hji hi' hc

theorem HasB.of_eq {s s' : State} {k : Nat} {B : Fin k → Fin k → Int} (h : HasB s k B)
    (heq : ∀ a, BBase ≤ a → a < BBase + 8 * (k * k) → rdW s' a = rdW s a) : HasB s' k B :=
  fun i j => by
    have hidx : k * i.val + j.val < k * k := by nlinarith [i.isLt, j.isLt]
    rw [heq (bAddr k i.val j.val) (by unfold bAddr; omega) (by unfold bAddr; omega)]
    exact h i j

theorem bv64_mul_toInt_exact {a b : Limb} (hlo : -2 ^ 63 ≤ a.toInt * b.toInt)
    (hhi : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := by
  have hm := congrArg (· % (2 ^ 64 : Int)) (show ((a * b).toNat : Int) = (a.toNat * b.toNat : Nat) % 2 ^ 64 by
    simp [BitVec.toNat_mul])
  have ha := BitVec.toInt_eq_toNat_cond a
  have hb := BitVec.toInt_eq_toNat_cond b
  have hab := BitVec.toInt_eq_toNat_cond (a * b)
  have hmod : ((a * b).toNat : Int) % (2 ^ 64 : Int) = (a.toInt * b.toInt) % (2 ^ 64 : Int) := by
    rw [show ((a * b).toNat : Int) = ((a.toNat : Int) * (b.toNat : Int)) % (2 ^ 64 : Int) by
      rw [BitVec.toNat_mul]; norm_cast]
    rw [Int.emod_emod]
    have ha_m : (a.toNat : Int) % (2 ^ 64 : Int) = a.toInt % (2 ^ 64 : Int) := by
      split at ha <;> omega
    have hb_m : (b.toNat : Int) % (2 ^ 64 : Int) = b.toInt % (2 ^ 64 : Int) := by
      split at hb <;> omega
    rw [Int.mul_emod, ha_m, hb_m, ← Int.mul_emod]
  have hlt := (a * b).isLt
  split at hab <;> omega

end HermiteSVP.Dim4
