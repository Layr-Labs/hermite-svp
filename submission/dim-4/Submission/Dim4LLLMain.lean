import Submission.Dim4LLLSR
import Submission.Dim4LLLSRDone

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem gr_addi_eq {s : State} {rd rs : Reg} {imm : BitVec 12} (h : rd ≠ .x0) :
    (execInstrBr s (.ADDI rd rs imm)).getReg rd = s.getReg rs + signExtend12 imm := gr_pc_eq h
private theorem gr_addi_ne {s : State} {rd rs r : Reg} {imm : BitVec 12} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_bge {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BGE rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem gr_sd {s : State} {rs1 rs2 r : Reg} {off : BitVec 12} :
    (execInstrBr s (.SD rs1 rs2 off)).getReg r = s.getReg r := rfl
private theorem gr_ld_ne {s : State} {rd rs1 r : Reg} {off : BitVec 12} (h : rd ≠ r) :
    (execInstrBr s (.LD rd rs1 off)).getReg r = s.getReg r := gr_pc_ne h
private theorem gr_jal_eq {s : State} {rd : Reg} {imm : BitVec 21} (h : rd ≠ .x0) :
    (execInstrBr s (.JAL rd imm)).getReg rd = s.pc + 4 := gr_pc_eq h
private theorem gr_jal_ne {s : State} {rd r : Reg} {imm : BitVec 21} (h : rd ≠ r) :
    (execInstrBr s (.JAL rd imm)).getReg r = s.getReg r := gr_pc_ne h
private theorem mem_addi {s : State} {rd rs : Reg} {imm : BitVec 12} :
    (execInstrBr s (.ADDI rd rs imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_bge {s : State} {rs1 rs2 : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BGE rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem mem_jal {s : State} {rd : Reg} {imm : BitVec 21} :
    (execInstrBr s (.JAL rd imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_ld {s : State} {rd rs1 : Reg} {off : BitVec 12} :
    (execInstrBr s (.LD rd rs1 off)).mem = s.mem := by cases rd <;> rfl
private theorem pc_jal {s : State} {rd : Reg} {imm : BitVec 21} :
    (execInstrBr s (.JAL rd imm)).pc = s.pc + signExtend21 imm := by
  dsimp only [execInstrBr]; cases rd <;> rfl
private theorem pc_addi {s : State} {rd rs : Reg} {imm : BitVec 12} :
    (execInstrBr s (.ADDI rd rs imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_ld {s : State} {rd rs1 : Reg} {off : BitVec 12} :
    (execInstrBr s (.LD rd rs1 off)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_sd {s : State} {rs1 rs2 : Reg} {off : BitVec 12} :
    (execInstrBr s (.SD rs1 rs2 off)).pc = s.pc + 4 := rfl
private theorem rdW_mem_eq {s s' : State} (h : s'.mem = s.mem) (a : Nat) : rdW s' a = rdW s a := by
  simp [rdW, MachineState.getMem, h]

private theorem sext13_1000 : signExtend13 (1000 : BitVec 13) = BitVec.ofNat 64 1000 := by
  apply BitVec.eq_of_toNat_eq
  unfold signExtend13
  have hm : (1000 : BitVec 13).msb = false := by rw [BitVec.msb_eq_toNat]; norm_num
  rw [BitVec.toNat_signExtend, hm, BitVec.toNat_ofNat]
  simp only [Bool.false_eq_true, ite_false]
  norm_num

private theorem pc_bge_taken {s : State} {rs1 rs2 : Reg} {imm : BitVec 13}
    (h : ¬((s.getReg rs1).slt (s.getReg rs2) = true)) :
    (execInstrBr s (.BGE rs1 rs2 imm)).pc = s.pc + signExtend13 imm := by
  dsimp only [execInstrBr]; rw [ite_eq_left h]; rfl

private theorem pc_bge_not_taken {s : State} {rs1 rs2 : Reg} {imm : BitVec 13}
    (h : (s.getReg rs1).slt (s.getReg rs2) = true) :
    (execInstrBr s (.BGE rs1 rs2 imm)).pc = s.pc + 4 := by
  dsimp only [execInstrBr]; rw [ite_eq_right (by simp [h])]; rfl

private theorem run_lll_exit {regions : MemoryRegions} {p k sb : Nat} {B0 B : Fin k → Fin k → Int}
    (st : State) (s_idx : Nat) (hsk_eq : s_idx = k)
    (spc : st.pc = BitVec.ofNat 64 (4096 + 4 * 31))
    (s19 : st.getReg .x19 = BitVec.ofNat 64 s_idx)
    (s23 : st.getReg .x23 = BitVec.ofNat 64 (8 * k)) (s24 : st.getReg .x24 = BitVec.ofNat 64 BBase)
    (s25 : st.getReg .x25 = BitVec.ofNat 64 (outBase p k)) (s26 : st.getReg .x26 = BitVec.ofNat 64 k)
    (s27 : st.getReg .x27 = BitVec.ofNat 64 sb)
    (hB : HasB st k B) (hlat : SameRowLat B0 B) (hdet_eq : (Matrix.of B).det ^ 2 = (Matrix.of B0).det ^ 2)
    (hgs : ∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ))
    (hdiag : ∀ i : Fin k, gramMat B i i ≤ 2 ^ 37)
    (hred : ∀ i m : Nat, m < i → i < s_idx → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1))
    (hlov : ∀ u : Nat, 1 ≤ u → u < s_idx →
      3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2))
    (hk4 : k ≤ 4) (bd : Nat) (hbd : 1 ≤ bd) :
    ∃ (Bf : Fin k → Fin k → Int) (stf : State),
      GuardedRunsLe regions image st stf bd bd ∧
      stf.pc = BitVec.ofNat 64 (4096 + 4 * 281) ∧
      stf.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ stf.getReg .x24 = BitVec.ofNat 64 BBase ∧
      stf.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ stf.getReg .x26 = BitVec.ofNat 64 k ∧
      stf.getReg .x27 = BitVec.ofNat 64 sb ∧
      HasB stf k Bf ∧ SameRowLat B0 Bf ∧ (Matrix.of Bf).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
      (∀ l < k, gsNorm (gramMat Bf) l ≤ (2 ^ 36 : ℚ)) ∧
      (∀ i : Fin k, gramMat Bf i i ≤ 2 ^ 37) ∧
      (∀ i m : Nat, m < i → i < k → |2 * bLam (gramMat Bf) i m| ≤ bD (gramMat Bf) (m + 1)) ∧
      (∀ u : Nat, 1 ≤ u → u < k →
        3 * bD (gramMat Bf) u ^ 2 ≤ 4 * (bD (gramMat Bf) (u + 1) * bD (gramMat Bf) (u - 1) + bLam (gramMat Bf) u (u - 1) ^ 2)) := by
  let st1 := execInstrBr st (.BGE .x19 .x26 1000)
  have hge : ¬((st.getReg .x19).slt (st.getReg .x26) = true) := by
    rw [s19, s26, hsk_eq]; simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
  have sp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 281) := by
    rw [pc_bge_taken hge, spc, sext13_1000, ← BitVec.ofNat_add]
  have hst1_B : HasB st1 k B := hB.of_eq fun a _ _ => rdW_mem_eq mem_bge a
  exact ⟨B, st1, (GuardedRunsLe.of_exact (b_pure (regions := regions) st 31 _ (by decide) spc dec_31)).mono
    hbd (by simp only [instructionCycles]; omega), sp1,
    gr_bge.trans s23, gr_bge.trans s24, gr_bge.trans s25, gr_bge.trans s26, gr_bge.trans s27,
    hst1_B, hlat, hdet_eq, hgs, hdiag,
    fun i m hmi hi => hred i m hmi (hsk_eq.symm ▸ hi),
    fun u hu1 hu => hlov u hu1 (hsk_eq.symm ▸ hu)⟩

theorem run_lll_outer {regions : MemoryRegions} {p k sb : Nat} {B0 : Fin k → Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 30))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hB0 : HasB s k B0) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hdiag0 : ∀ i : Fin k, gramMat B0 i i < 2 ^ 36) :
    ∃ (B : Fin k → Fin k → Int) (s' : State),
      GuardedRunsLe regions image s s' 881000000 881000000 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 281) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
      s'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      s'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
      s'.getReg .x26 = BitVec.ofNat 64 k ∧
      s'.getReg .x27 = BitVec.ofNat 64 sb ∧
      HasB s' k B ∧ SameRowLat B0 B ∧ (Matrix.of B).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
      (∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ)) ∧
      (∀ i : Fin k, gramMat B i i ≤ 2 ^ 37) ∧
      (∀ i m : Nat, m < i → i < k → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1)) ∧
      (∀ u : Nat, 1 ≤ u → u < k →
        3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2)) := by
  have hsbl := hsb.hi; have hsba := hsb.align; have hsbb := hsb.sb_eq
  have hsbl' : sb + 640 < 2 ^ 64 := by unfold SCRATCH_BYTES at hsbl; omega
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have hB_lo : BBase + 8 * (k * k) ≤ sb := by
    have := hsb.lo; unfold outAddr outBase riscvDimensionOutputBase inputBytes at this
    rw [iw] at this; unfold BBase; omega
  have hB_lt : BBase + 8 * (k * k) < 2 ^ 64 := by omega
  have hpot0_lt : lllPot B0 < 2 ^ 216 := lllPot_lt_2p216_strict B0 hdet0 hk hdiag0
  have hgs0 : ∀ l < k, gsNorm (gramMat B0) l ≤ (2 ^ 36 : ℚ) := fun l hl => by
    have hS : ∀ a b, gramMat B0 a b = gramMat B0 b a := fun a b => by simp [gramMat, vdot, mul_comm]
    have hpos : ∀ j < k, 0 < bD (gramMat B0) (j + 1) := fun j hj => bD_pos B0 hdet0 ⟨by omega, hk.2⟩ (by omega)
    exact (gsNorm_le_diag (gramMat B0) hS hpos ⟨by omega, hk.2⟩ ⟨l, hl⟩).trans (by exact_mod_cast (hdiag0 ⟨l, hl⟩).le)
  -- 30: s3 := 1
  let s1 := execInstrBr s (.ADDI .x19 .x0 1)
  have ps1 : s1.pc = _ := pc_addi.trans (b_pc_adv s 30 hpc)
  have r30 := b_pure (regions := regions) s 30 _ (by decide) hpc dec_30
  -- Outer induction on `fuel` bounding `Φ = 2 * (525 - swaps) + (k - s_idx) ≤ 1053`
  have houter : ∀ (fuel s_idx swaps : Nat) (B : Fin k → Fin k → Int) (st : State),
      2 * (525 - swaps) + (k - s_idx) ≤ fuel →
      1 ≤ s_idx → s_idx ≤ k → swaps ≤ 525 →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 31) →
      st.getReg .x19 = BitVec.ofNat 64 s_idx →
      st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
      st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
      st.getReg .x27 = BitVec.ofNat 64 sb →
      HasB st k B → SameRowLat B0 B → (Matrix.of B).det ^ 2 = (Matrix.of B0).det ^ 2 →
      4 ^ swaps * lllPot B ≤ 3 ^ swaps * lllPot B0 →
      (∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ)) →
      (∀ i : Fin k, gramMat B i i ≤ 2 ^ 37) →
      (∀ i m : Nat, m < i → i < s_idx → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1)) →
      (∀ u : Nat, 1 ≤ u → u < s_idx →
        3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2)) →
      ∃ (Bf : Fin k → Fin k → Int) (stf : State),
        GuardedRunsLe regions image st stf (fuel * 836000 + 1) (fuel * 836000 + 1) ∧
        stf.pc = BitVec.ofNat 64 (4096 + 4 * 281) ∧
        stf.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ stf.getReg .x24 = BitVec.ofNat 64 BBase ∧
        stf.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ stf.getReg .x26 = BitVec.ofNat 64 k ∧
        stf.getReg .x27 = BitVec.ofNat 64 sb ∧
        HasB stf k Bf ∧ SameRowLat B0 Bf ∧ (Matrix.of Bf).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
        (∀ l < k, gsNorm (gramMat Bf) l ≤ (2 ^ 36 : ℚ)) ∧
        (∀ i : Fin k, gramMat Bf i i ≤ 2 ^ 37) ∧
        (∀ i m : Nat, m < i → i < k → |2 * bLam (gramMat Bf) i m| ≤ bD (gramMat Bf) (m + 1)) ∧
        (∀ u : Nat, 1 ≤ u → u < k →
          3 * bD (gramMat Bf) u ^ 2 ≤ 4 * (bD (gramMat Bf) (u + 1) * bD (gramMat Bf) (u - 1) + bLam (gramMat Bf) u (u - 1) ^ 2)) := by
    intro fuel; induction fuel with
    | zero =>
      intro s_idx swaps B st hfuel hs1 hsk hsw spc s19 s23 s24 s25 s26 s27 hB hlat hdet_eq hpot hgs hdiag hred hlov
      exact run_lll_exit st s_idx (by omega) spc s19 s23 s24 s25 s26 s27 hB hlat hdet_eq hgs hdiag hred hlov hk.2 _ (by omega)
    | succ mf ih =>
      intro s_idx swaps B st hfuel hs1 hsk hsw spc s19 s23 s24 s25 s26 s27 hB hlat hdet_eq hpot hgs hdiag hred hlov
      by_cases hexit : s_idx = k
      · exact run_lll_exit st s_idx hexit spc s19 s23 s24 s25 s26 s27 hB hlat hdet_eq hgs hdiag hred hlov hk.2 _ (by omega)
      · have hslt : s_idx < k := by omega
        have hdetB : (Matrix.of B).det ≠ 0 := fun hz => by rw [hz] at hdet_eq; norm_num at hdet_eq; exact hdet0 (sq_eq_zero_iff.mp hdet_eq.symm)
        -- 31..33: BGE (not taken), SD s3 616(s11), JAL bareiss_gs
        obtain ⟨t1, r31, pt1, hm1, ht1_reg⟩ : ∃ t1 : State,
            GuardedRuns regions image st t1 1 (instructionCycles (.base (.BGE .x19 .x26 1000))) ∧
            t1.pc = BitVec.ofNat 64 (4096 + 4 * 32) ∧
            t1.mem = st.mem ∧
            (∀ r : Reg, t1.getReg r = st.getReg r) := by
          have hbr : (st.getReg .x19).slt (st.getReg .x26) = true := by
            rw [s19, s26]; simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
          refine ⟨execInstrBr st (.BGE .x19 .x26 1000), b_pure (regions := regions) st 31 _ (by decide) spc dec_31,
            (pc_bge_not_taken hbr).trans (b_pc_adv st 31 spc), mem_bge, fun _ => gr_bge⟩
        let t2 := execInstrBr t1 (.SD .x27 .x19 616)
        let t3 := execInstrBr t2 (.JAL .x1 1868)
        have pt2 : t2.pc = _ := pc_sd.trans (b_pc_adv t1 32 pt1)
        have ha32 : t1.getReg .x27 + signExtend12 616 = BitVec.ofNat 64 (sb + 616) := by
          rw [(ht1_reg .x27).trans s27, show (616 : BitVec 12) = BitVec.ofNat 12 616 from rfl,
            bv64_add_off sb 616 (by omega) (by decide)]
        have pt3 : t3.pc = BitVec.ofNat 64 (4096 + 4 * 500) := by
          have ht2pc : t2.pc = BitVec.ofNat 64 (4096 + 4 * 33) := pt2
          rw [pc_jal, ht2pc, show signExtend21 (1868 : BitVec 21) = BitVec.ofNat 64 1868 by decide, ← BitVec.ofNat_add]
        have hrt3 : t3.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 34) := by
          rw [gr_jal_eq (by decide)]; exact b_pc_adv t2 33 pt2
        have hsb616_hi : sb + 616 + 8 ≤ MEMORY_BYTES := by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega
        have hsb616_lt : sb + 616 < 2 ^ 64 := by omega
        have hsb616_mod : (sb + 616) % 8 = 0 := by omega
        have r_call := (r31.thenDo
          (GuardedRuns.step_sd (regions := regions) (by decide) pt1 dec_32 ha32 hsb616_hi hsb616_mod
            (by rw [hsbb]; exact hperm.scr_w 616 (by unfold SCRATCH_BYTES; omega) (by decide)))).thenDo
          (b_pure (regions := regions) t2 33 _ (by decide) pt2 dec_33)
        have ht3_B : HasB t3 k B := hB.of_eq fun a h1 h2 => by
          rw [rdW_mem_eq mem_jal, rdW_exec_sd t1 .x27 .x19 616 (sb + 616) a ha32 hsb616_lt (by omega),
            ite_eq_right (by omega), rdW_mem_eq hm1]
        have ht3_616 : rdW t3 (sb + 616) = BitVec.ofNat 64 s_idx := by
          rw [rdW_mem_eq mem_jal, rdW_exec_sd t1 .x27 .x19 616 (sb + 616) (sb + 616) ha32 hsb616_lt (by omega), ite_eq_left rfl]
          exact (ht1_reg .x19).trans s19
        obtain ⟨t4, r_bgs, pt4, ht4_B, _, ht4_D, ht4_L, ht4_mo, _, ht4_23, ht4_24, ht4_25, ht4_26, ht4_27⟩ :=
          run_bareiss_gs (regions := regions) t3 ⟨by omega, hk.2⟩ hkp hp hsb hperm pt3
            ((gr_jal_ne (by decide)).trans (gr_sd.trans ((ht1_reg .x23).trans s23)))
            ((gr_jal_ne (by decide)).trans (gr_sd.trans ((ht1_reg .x24).trans s24)))
            ((gr_jal_ne (by decide)).trans (gr_sd.trans ((ht1_reg .x25).trans s25)))
            ((gr_jal_ne (by decide)).trans (gr_sd.trans ((ht1_reg .x26).trans s26)))
            ((gr_jal_ne (by decide)).trans (gr_sd.trans ((ht1_reg .x27).trans s27)))
            ht3_B hdetB hgs hdiag
        have pt4' : t4.pc = BitVec.ofNat 64 (4096 + 4 * 34) := by rw [pt4, hrt3]; exact even_pc_mask (by omega) (by omega)
        -- 34..35: restore s3, set s4 := s3 - 1
        let t5 := execInstrBr t4 (.LD .x19 .x27 616)
        let t6 := execInstrBr t5 (.ADDI .x20 .x19 4095)
        have pt5 : t5.pc = _ := pc_ld.trans (b_pc_adv t4 34 pt4'); have pt6 : t6.pc = _ := pc_addi.trans (b_pc_adv t5 35 pt5)
        have ha34 : t4.getReg .x27 + signExtend12 616 = BitVec.ofNat 64 (sb + 616) := by
          rw [ht4_27, show (616 : BitVec 12) = BitVec.ofNat 12 616 from rfl,
            bv64_add_off sb 616 (by omega) (by decide)]
        have r_rst := (GuardedRuns.step_ld (regions := regions) (by decide) pt4' dec_34 ha34 hsb616_hi hsb616_mod
            (by rw [hsbb]; exact hperm.scr_r 616 (by unfold SCRATCH_BYTES; omega) (by decide))).thenDo
          (b_pure (regions := regions) t5 35 _ (by decide) pt5 dec_35)
        have ht5_19 : t5.getReg .x19 = BitVec.ofNat 64 s_idx := by
          rw [b_ld_val t4 .x19 .x27 616 (sb + 616) ha34 (by decide), ht4_mo (sb + 616) (by omega) (Or.inr le_rfl), ht3_616]
        have ht6_19 : t6.getReg .x19 = BitVec.ofNat 64 s_idx := (gr_addi_ne (by decide)).trans ht5_19
        have ht6_20 : t6.getReg .x20 = BitVec.ofNat 64 (s_idx - 1) := by
          rw [gr_addi_eq (by decide), ht5_19, bv64_sext_4095_l,
            show BitVec.ofInt 64 (-1) = BitVec.ofNat 64 (2 ^ 64 - 1) by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; norm_num,
            ← BitVec.ofNat_add]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have ht6_23 : t6.getReg .x23 = BitVec.ofNat 64 (8 * k) := (gr_addi_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ht4_23)
        have ht6_24 : t6.getReg .x24 = BitVec.ofNat 64 BBase := (gr_addi_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ht4_24)
        have ht6_25 : t6.getReg .x25 = BitVec.ofNat 64 (outBase p k) := (gr_addi_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ht4_25)
        have ht6_26 : t6.getReg .x26 = BitVec.ofNat 64 k := (gr_addi_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ht4_26)
        have ht6_27 : t6.getReg .x27 = BitVec.ofNat 64 sb := (gr_addi_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ht4_27)
        have ht6_mem : t6.mem = t4.mem := mem_addi.trans mem_ld
        have ht6_B : HasB t6 k B := ht4_B.of_eq fun a _ _ => rdW_mem_eq ht6_mem a
        have ht6_D : HasD t6 sb k (gramMat B) := ht4_D.of_eq hk.2 fun a _ _ => rdW_mem_eq ht6_mem a
        have ht6_L : HasLam t6 sb k (gramMat B) := ht4_L.of_eq hk.2 fun a _ _ => rdW_mem_eq ht6_mem a
        -- `sr_loop` (`36..164`)
        obtain ⟨B1, t7, r_sr, pt7, ht7_19, ht7_23, ht7_24, ht7_25, ht7_26, ht7_27, ht7_B, ht7_D, ht7_L, hlat1, hdet1, hpot1, hgs1, hdiag1, hred1, hlov1⟩ :=
          run_sr_loop (regions := regions) t6 hk hkp hp hs1 hslt hsb hperm pt6 ht6_19 ht6_20 ht6_23 ht6_24 ht6_25 ht6_26 ht6_27
            ht6_B ht6_D ht6_L hdetB hgs (hdiag ⟨s_idx, hslt⟩) hred hlov (fun i _ => hdiag i)
        have hpot1_drop : 4 ^ swaps * lllPot B1 ≤ 3 ^ swaps * lllPot B0 := by rw [hpot1]; exact hpot
        -- `sr_done` (`165..280`)
        obtain ⟨B2, s_next, swaps_next, t8, r_sd, pt8, hsn1, hsnk, hsw_le, hphi_step, hok_c, hsw_c,
            ht8_19, ht8_23, ht8_24, ht8_25, ht8_26, ht8_27, ht8_B, hlat2, hdet2, hpot2, hgs2, hdiag2, hred2, hlov2⟩ :=
          run_sr_done (regions := regions) t7 hk hkp hp hs1 hslt hsb hperm pt7 ht7_19 ht7_23 ht7_24 ht7_25 ht7_26 ht7_27
            ht7_B ht7_D ht7_L hdet0 (hlat.trans hlat1) (hdet1.trans hdet_eq) hpot1_drop hgs1 hdiag1 hred1 hlov1
        have hsw_next_le : swaps_next ≤ 525 := by
          have hdet2_nz : (Matrix.of B2).det ≠ 0 := fun hz => by rw [hz] at hdet2; norm_num at hdet2; exact hdet0 (sq_eq_zero_iff.mp hdet2.symm)
          exact lll_swaps_le_525 (lllPot_pos B2 hdet2_nz ⟨by omega, hk.2⟩) hpot0_lt hpot2
        have hfuel_next : 2 * (525 - swaps_next) + (k - s_next) ≤ mf := by omega
        obtain ⟨Bf, stf, r_rest, pstf, h23f, h24f, h25f, h26f, h27f, hBf, hlatf, hdetf, hgsf, hdiagf, hredf, hlovf⟩ :=
          ih s_next swaps_next B2 t8 hfuel_next hsn1 hsnk hsw_next_le pt8 ht8_19 ht8_23 ht8_24 ht8_25 ht8_26 ht8_27
            ht8_B hlat2 hdet2 hpot2 hgs2 hdiag2 hred2 hlov2
        have r_iter := (((GuardedRunsLe.of_exact r_call).thenDo r_bgs).thenDo (GuardedRunsLe.of_exact r_rst)).thenDo (r_sr.thenDo r_sd)
        exact ⟨Bf, stf, (r_iter.thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
          pstf, h23f, h24f, h25f, h26f, h27f, hBf, hlatf, hdetf, hgsf, hdiagf, hredf, hlovf⟩
  have hdiag0_le : ∀ i : Fin k, gramMat B0 i i ≤ 2 ^ 37 := fun i => (hdiag0 i).le.trans (by norm_num)
  have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 1 := by
    rw [gr_addi_eq (by decide), show s.getReg .x0 = 0#64 by simp [MachineState.getReg], bv64_sext_1_l]
    apply BitVec.eq_of_toNat_eq; simp
  have hs1_B : HasB s1 k B0 := hB0.of_eq fun a _ _ => rdW_mem_eq mem_addi a
  obtain ⟨Bf, stf, r_all, pstf, h23f, h24f, h25f, h26f, h27f, hBf, hlatf, hdetf, hgsf, hdiagf, hredf, hlovf⟩ :=
    houter 1053 1 0 B0 s1 (by omega) (by omega) (by omega) (by omega) ps1 hs1_19
      ((gr_addi_ne (by decide)).trans hs7) ((gr_addi_ne (by decide)).trans hs8)
      ((gr_addi_ne (by decide)).trans hs9) ((gr_addi_ne (by decide)).trans hs10)
      ((gr_addi_ne (by decide)).trans hs11) hs1_B (SameRowLat.refl B0) rfl (by simp) hgs0 hdiag0_le (fun _ _ _ hi => by omega) (fun _ hu1 hus => by omega)
  exact ⟨Bf, stf, ((GuardedRunsLe.of_exact r30).thenDo r_all).mono (by omega) (by simp only [instructionCycles]; omega),
    pstf, h23f, h24f, h25f, h26f, h27f, hBf, hlatf, hdetf, hgsf, hdiagf, hredf, hlovf⟩

end HermiteSVP.Dim4
