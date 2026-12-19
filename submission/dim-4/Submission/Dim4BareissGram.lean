import Submission.Dim4BareissBase

/-! Gram matrix computation and `D[0] = 1` initialization for `bareiss_gs` (`idx = 500..534`). -/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem mem_exec_jal (st : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr st (.JAL rd imm)).mem = st.mem := by cases rd <;> rfl

private theorem mem_exec_addi (st : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr st (.ADDI rd rs1 imm)).mem = st.mem := by cases rd <;> rfl

theorem run_gr_loop {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hb : BareissBounds B) :
    ∀ (rem : Nat) (st : State) (i j : Nat) (hi : i < k) (hj : j < k) (r : Nat),
    r + rem = k →
    st.pc = BitVec.ofNat 64 (4096 + 4 * 511) →
    st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
    st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
    st.getReg .x27 = BitVec.ofNat 64 sb →
    st.getReg .x19 = BitVec.ofNat 64 i → st.getReg .x20 = BitVec.ofNat 64 j →
    st.getReg .x28 = BitVec.ofNat 64 r →
    st.getReg .x5 = BitVec.ofNat 64 (bAddr k i r) →
    st.getReg .x6 = BitVec.ofNat 64 (bAddr k j r) →
    (st.getReg .x7).toInt = ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < r), B ⟨i, hi⟩ c * B ⟨j, hj⟩ c →
    HasB st k B →
    ∃ st', GuardedRuns regions image st st' (9 * rem + 1) (10 * rem + 1) ∧
      st'.pc = BitVec.ofNat 64 (4096 + 4 * 520) ∧ st'.mem = st.mem ∧
      (st'.getReg .x7).toInt = gramMat B ⟨i, hi⟩ ⟨j, hj⟩ ∧
      st'.getReg .x19 = BitVec.ofNat 64 i ∧ st'.getReg .x20 = BitVec.ofNat 64 j ∧
      st'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ st'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      st'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ st'.getReg .x26 = BitVec.ofNat 64 k ∧
      st'.getReg .x27 = BitVec.ofNat 64 sb := by
  intro rem
  induction rem with
  | zero =>
    intro st i j hi hj r hrk hps g23 g24 g25 g26 g27 g19 g20 g28 g5 g6 hacc hBs
    have hrk' : r = k := by omega
    let t1 := execInstrBr st (.BGE .x28 .x26 36)
    have r1 := b_pure (regions := regions) st 511 _ (by decide) hps dec_511
    have hge : ¬(st.getReg .x28).slt (st.getReg .x26) := by
      rw [g28, g26, hrk']; simp [BitVec.slt]
    have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 520) := by
      simp [t1, execInstrBr, hge, MachineState.setPC, hps]; decide
    refine ⟨t1, by simpa only [Nat.mul_zero, Nat.zero_add, instructionCycles] using r1, pt1,
      by dsimp [t1, execInstrBr]; split_ifs <;> rfl, ?_,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g19,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g20,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g23,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g24,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g25,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g26,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g27⟩
    have heq_u : Finset.univ.filter (fun c : Fin k => c.val < r) = Finset.univ := by
      ext c; simp [hrk', c.isLt]
    rw [show t1.getReg .x7 = st.getReg .x7 by dsimp [t1, execInstrBr]; split_ifs <;> rfl, hacc, heq_u]
    rfl
  | succ rem' ih =>
    intro st i j hi hj r hrk hps g23 g24 g25 g26 g27 g19 g20 g28 g5 g6 hacc hBs
    have hrl : r < k := by omega
    have hlt : (st.getReg .x28).slt (st.getReg .x26) = true := by
      rw [g28, g26]; exact b_slt_of_nat_lt (by omega) (by omega) hrl
    let t1 := execInstrBr st (.BGE .x28 .x26 36)
    let t2 := execInstrBr t1 (.LD .x29 .x5 0)
    let t3 := execInstrBr t2 (.LD .x30 .x6 0)
    let t4 := execInstrBr t3 (.MUL .x29 .x29 .x30)
    let t5 := execInstrBr t4 (.ADD .x7 .x7 .x29)
    let t6 := execInstrBr t5 (.ADDI .x5 .x5 8)
    let t7 := execInstrBr t6 (.ADDI .x6 .x6 8)
    let t8 := execInstrBr t7 (.ADDI .x28 .x28 1)
    let t9 := execInstrBr t8 (.JAL .x0 2097120)
    have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 512) := by
      dsimp only [t1, execInstrBr]; rw [hlt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, MachineState.setPC]
      exact b_pc_adv st 511 hps
    have pt2 := b_pc_adv t1 512 pt1; have pt3 := b_pc_adv t2 513 pt2
    have pt4 := b_pc_adv t3 514 pt3; have pt5 := b_pc_adv t4 515 pt4
    have pt6 := b_pc_adv t5 516 pt5; have pt7 := b_pc_adv t6 517 pt6
    have pt8 := b_pc_adv t7 518 pt7
    have pt9 : t9.pc = BitVec.ofNat 64 (4096 + 4 * 511) := by
      have hpc9 : t9.pc = t8.pc + signExtend21 (2097120 : BitVec 21) := rfl
      have hpc8 : t8.pc = BitVec.ofNat 64 (4096 + 4 * 519) := pt8
      rw [hpc9, hpc8]; exact pc_jal_519_511
    have ha5 : t1.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (bAddr k i r) := by
      have : t1.getReg .x5 = st.getReg .x5 := by dsimp only [t1, execInstrBr]; split_ifs <;> rfl
      rw [this, g5, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have ha6 : t2.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k j r) := by
      have h2 : t2.getReg .x6 = t1.getReg .x6 := by
        simp only [t2, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
          show (Reg.x29 : Reg) ≠ .x6 by decide, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      have h1 : t1.getReg .x6 = st.getReg .x6 := by dsimp only [t1, execInstrBr]; split_ifs <;> rfl
      rw [h2, h1, g6, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have rb0 := b_pure (regions := regions) st 511 _ (by decide) hps dec_511
    have rb1 := GuardedRuns.step_ld (regions := regions) (by decide) pt1 dec_512 ha5
      (by unfold MEMORY_BYTES bAddr BBase DIMENSION_INPUT_BASE; nlinarith)
      (by unfold bAddr BBase DIMENSION_INPUT_BASE; omega) (hperm.b_r i hi r hrl)
    have rb2 := GuardedRuns.step_ld (regions := regions) (by decide) pt2 dec_513 ha6
      (by unfold MEMORY_BYTES bAddr BBase DIMENSION_INPUT_BASE; nlinarith)
      (by unfold bAddr BBase DIMENSION_INPUT_BASE; omega) (hperm.b_r j hj r hrl)
    have rb3 := b_pure (regions := regions) t3 514 _ (by decide) pt3 dec_514
    have rb4 := b_pure (regions := regions) t4 515 _ (by decide) pt4 dec_515
    have rb5 := b_pure (regions := regions) t5 516 _ (by decide) pt5 dec_516
    have rb6 := b_pure (regions := regions) t6 517 _ (by decide) pt6 dec_517
    have rb7 := b_pure (regions := regions) t7 518 _ (by decide) pt7 dec_518
    have rb8 := b_pure (regions := regions) t8 519 _ (by decide) pt8 dec_519
    have h9 := (((((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8
    have hacc_abs : |(st.getReg .x7).toInt| < 2 ^ 40 := by
      rw [hacc]
      calc |∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < r), B ⟨i, hi⟩ c * B ⟨j, hj⟩ c|
          ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < r), |B ⟨i, hi⟩ c * B ⟨j, hj⟩ c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.univ.filter (fun c : Fin k => c.val < r), ((2 ^ 19 : Int) * 2 ^ 19) := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [abs_mul]; exact mul_le_mul (hb.B_abs _ _).le (hb.B_abs _ _).le (abs_nonneg _) (by norm_num)
        _ = ((Finset.univ.filter (fun c : Fin k => c.val < r)).card : Int) * (2 ^ 38) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ < 2 ^ 40 := by
            have hcard : (Finset.univ.filter (fun c : Fin k => c.val < r)).card ≤ 3 := by
              have hlt_c : (Finset.univ.filter (fun c : Fin k => c.val < r)).card < (Finset.univ : Finset (Fin k)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
                  have : (⟨r, hrl⟩ : Fin k) ∈ Finset.univ.filter (fun c : Fin k => c.val < r) := by rw [heq]; exact Finset.mem_univ _
                  simp at this⟩)
              simp [Fintype.card_fin] at hlt_c; omega
            have hci : ((Finset.univ.filter (fun c : Fin k => c.val < r)).card : Int) ≤ 3 := by exact_mod_cast hcard
            nlinarith
    have hprod_abs : |B ⟨i, hi⟩ ⟨r, hrl⟩ * B ⟨j, hj⟩ ⟨r, hrl⟩| < 2 ^ 38 := by
      rw [abs_mul]; nlinarith [hb.B_abs ⟨i, hi⟩ ⟨r, hrl⟩, hb.B_abs ⟨j, hj⟩ ⟨r, hrl⟩,
        abs_nonneg (B ⟨i, hi⟩ ⟨r, hrl⟩), abs_nonneg (B ⟨j, hj⟩ ⟨r, hrl⟩)]
    have hacc' : (t9.getReg .x7).toInt =
        ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < r + 1), B ⟨i, hi⟩ c * B ⟨j, hj⟩ c := by
      have ht1_reg : ∀ reg : Reg, t1.getReg reg = st.getReg reg := fun _ => by
        dsimp only [t1, execInstrBr]; split_ifs <;> rfl
      have ht1_mem : t1.mem = st.mem := by
        dsimp only [t1, execInstrBr]; split_ifs <;> rfl
      have ht9_7 : t9.getReg .x7 = st.getReg .x7 + rdW st (bAddr k i r) * rdW st (bAddr k j r) := by
        have ht9 : t9.getReg .x7 = t8.getReg .x7 := gr_pc_ne (by decide)
        have ht8 : t8.getReg .x7 = t7.getReg .x7 := gr_pc_ne (by decide)
        have ht7 : t7.getReg .x7 = t6.getReg .x7 := gr_pc_ne (by decide)
        have ht6 : t6.getReg .x7 = t5.getReg .x7 := gr_pc_ne (by decide)
        have ht5 : t5.getReg .x7 = t4.getReg .x7 + t4.getReg .x29 := gr_pc_eq (by decide)
        have ht4_7 : t4.getReg .x7 = t1.getReg .x7 := by
          exact (gr_pc_ne (by decide : Reg.x29 ≠ .x7)).trans
            ((gr_pc_ne (by decide : Reg.x30 ≠ .x7)).trans (gr_pc_ne (by decide : Reg.x29 ≠ .x7)))
        have ht4_29 : t4.getReg .x29 = t3.getReg .x29 * t3.getReg .x30 := gr_pc_eq (by decide)
        have ht3_29 : t3.getReg .x29 = t2.getReg .x29 := gr_pc_ne (by decide)
        have ht2_29 : t2.getReg .x29 = rdW t1 (bAddr k i r) := by
          rw [show t2.getReg .x29 = t1.getMem (t1.getReg .x5 + signExtend12 0) from gr_pc_eq (by decide), ha5]; rfl
        have ht3_30 : t3.getReg .x30 = rdW t2 (bAddr k j r) := by
          rw [show t3.getReg .x30 = t2.getMem (t2.getReg .x6 + signExtend12 0) from gr_pc_eq (by decide), ha6]; rfl
        rw [ht9, ht8, ht7, ht6, ht5, ht4_7, ht4_29, ht3_29, ht2_29, ht3_30, ht1_reg .x7]
        simp only [rdW, MachineState.getMem, show t2.mem = t1.mem from rfl, ht1_mem]
      rw [ht9_7, i64_add_exact hacc_abs (by
        rw [i64_mul_exact (by rw [hBs ⟨i, hi⟩ ⟨r, hrl⟩]; exact hb.B_abs _ _) (by rw [hBs ⟨j, hj⟩ ⟨r, hrl⟩]; exact hb.B_abs _ _),
            hBs ⟨i, hi⟩ ⟨r, hrl⟩, hBs ⟨j, hj⟩ ⟨r, hrl⟩]; exact hprod_abs),
        i64_mul_exact (by rw [hBs ⟨i, hi⟩ ⟨r, hrl⟩]; exact hb.B_abs _ _) (by rw [hBs ⟨j, hj⟩ ⟨r, hrl⟩]; exact hb.B_abs _ _),
        hBs ⟨i, hi⟩ ⟨r, hrl⟩, hBs ⟨j, hj⟩ ⟨r, hrl⟩, hacc]
      have hsplit : Finset.univ.filter (fun c : Fin k => c.val < r + 1) =
          insert ⟨r, hrl⟩ (Finset.univ.filter (fun c : Fin k => c.val < r)) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp)]; ring
    have ht1_reg : ∀ reg : Reg, t1.getReg reg = st.getReg reg := fun _ => by
      dsimp only [t1, execInstrBr]; split_ifs <;> rfl
    have ht1_mem : t1.mem = st.mem := by
      dsimp only [t1, execInstrBr]; split_ifs <;> rfl
    have hmem9 : t9.mem = st.mem := ht1_mem
    have hreg9 : ∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 →
        t9.getReg reg = st.getReg reg := fun reg h5 h6 h7 h28 h29 h30 => by
      by_cases h0 : reg = .x0
      · subst h0; rfl
      · exact (gr_pc_ne (Ne.symm h0)).trans <| (gr_pc_ne h28.symm).trans <| (gr_pc_ne h6.symm).trans <|
          (gr_pc_ne h5.symm).trans <| (gr_pc_ne h7.symm).trans <| (gr_pc_ne h29.symm).trans <|
          (gr_pc_ne h30.symm).trans <| (gr_pc_ne h29.symm).trans (ht1_reg reg)
    have hg5' : t9.getReg .x5 = BitVec.ofNat 64 (bAddr k i (r + 1)) := by
      have h : t9.getReg .x5 = t6.getReg .x5 :=
        (gr_pc_ne (by decide : Reg.x0 ≠ .x5)).trans <| (gr_pc_ne (by decide : Reg.x28 ≠ .x5)).trans (gr_pc_ne (by decide : Reg.x6 ≠ .x5))
      have h6 : t6.getReg .x5 = t5.getReg .x5 + signExtend12 8 := gr_pc_eq (by decide)
      have h5 : t5.getReg .x5 = st.getReg .x5 :=
        (gr_pc_ne (by decide : Reg.x7 ≠ .x5)).trans <| (gr_pc_ne (by decide : Reg.x29 ≠ .x5)).trans <|
          (gr_pc_ne (by decide : Reg.x30 ≠ .x5)).trans <| (gr_pc_ne (by decide : Reg.x29 ≠ .x5)).trans (ht1_reg .x5)
      rw [h, h6, h5, g5, show signExtend12 8 = BitVec.ofNat 64 8 from rfl, bv64_add_nat]
      exact congrArg (BitVec.ofNat 64) (by unfold bAddr; ring)
    have hg6' : t9.getReg .x6 = BitVec.ofNat 64 (bAddr k j (r + 1)) := by
      have h : t9.getReg .x6 = t7.getReg .x6 :=
        (gr_pc_ne (by decide : Reg.x0 ≠ .x6)).trans (gr_pc_ne (by decide : Reg.x28 ≠ .x6))
      have h7 : t7.getReg .x6 = t6.getReg .x6 + signExtend12 8 := gr_pc_eq (by decide)
      have h6 : t6.getReg .x6 = st.getReg .x6 :=
        (gr_pc_ne (by decide : Reg.x5 ≠ .x6)).trans <| (gr_pc_ne (by decide : Reg.x7 ≠ .x6)).trans <|
          (gr_pc_ne (by decide : Reg.x29 ≠ .x6)).trans <| (gr_pc_ne (by decide : Reg.x30 ≠ .x6)).trans <|
          (gr_pc_ne (by decide : Reg.x29 ≠ .x6)).trans (ht1_reg .x6)
      rw [h, h7, h6, g6, show signExtend12 8 = BitVec.ofNat 64 8 from rfl, bv64_add_nat]
      exact congrArg (BitVec.ofNat 64) (by unfold bAddr; ring)
    have hg28' : t9.getReg .x28 = BitVec.ofNat 64 (r + 1) := by
      have h : t9.getReg .x28 = t8.getReg .x28 := gr_pc_ne (by decide : Reg.x0 ≠ .x28)
      have h8 : t8.getReg .x28 = t7.getReg .x28 + signExtend12 1 := gr_pc_eq (by decide)
      have h7 : t7.getReg .x28 = st.getReg .x28 :=
        (gr_pc_ne (by decide : Reg.x6 ≠ .x28)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x28)).trans <|
          (gr_pc_ne (by decide : Reg.x7 ≠ .x28)).trans <| (gr_pc_ne (by decide : Reg.x29 ≠ .x28)).trans <|
          (gr_pc_ne (by decide : Reg.x30 ≠ .x28)).trans <| (gr_pc_ne (by decide : Reg.x29 ≠ .x28)).trans (ht1_reg .x28)
      rw [h, h8, h7, g28, show signExtend12 1 = BitVec.ofNat 64 1 from rfl, bv64_add_nat]
    obtain ⟨st', hrun', hp', hm', hgx', hg19', hg20', hg23', hg24', hg25', hg26', hg27'⟩ :=
      ih t9 i j hi hj (r + 1) (by omega) pt9
        ((hreg9 .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g23)
        ((hreg9 .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g24)
        ((hreg9 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g25)
        ((hreg9 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g26)
        ((hreg9 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g27)
        ((hreg9 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g19)
        ((hreg9 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g20)
        hg28' hg5' hg6' hacc' (fun a b => by rw [← hBs a b]; simp [rdW, MachineState.getMem, hmem9])
    refine ⟨st', gr_cast (h9.thenDo hrun') (by omega) (by simp only [instructionCycles]; omega),
      hp', hm'.trans hmem9, hgx', hg19', hg20', hg23', hg24', hg25', hg26', hg27'⟩

theorem run_gj_loop {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hb : BareissBounds B) :
    let G := gramMat B
    ∀ (rem : Nat) (st : State) (i j : Nat) (hi : i < k), j + rem = k →
    st.pc = BitVec.ofNat 64 (4096 + 4 * 504) →
    st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
    st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
    st.getReg .x27 = BitVec.ofNat 64 sb →
    st.getReg .x19 = BitVec.ofNat 64 i → st.getReg .x20 = BitVec.ofNat 64 j →
    HasB st k B →
    (∀ i' j' : Fin k, (i'.val < i ∨ (i'.val = i ∧ j'.val < j)) → (rdW st (gAddr sb i'.val j'.val)).toInt = G i' j') →
    ∃ st', GuardedRunsLe regions image st st' (rem * 60 + 2) (rem * 68 + 2) ∧
      st'.pc = BitVec.ofNat 64 (4096 + 4 * 527) ∧
      HasB st' k B ∧
      MemOutside st' st sb (sb + 128) ∧
      (∀ i' j' : Fin k, (i'.val < i ∨ (i'.val = i ∧ j'.val < k)) → (rdW st' (gAddr sb i'.val j'.val)).toInt = G i' j') ∧
      st'.getReg .x19 = BitVec.ofNat 64 i ∧
      st'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ st'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      st'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ st'.getReg .x26 = BitVec.ofNat 64 k ∧
      st'.getReg .x27 = BitVec.ofNat 64 sb := by
  intro G rem
  induction rem with
  | zero =>
    intro st i j hi hjk hps g23 g24 g25 g26 g27 g19 g20 hBs hGp
    have hjk' : j = k := by omega
    let t1 := execInstrBr st (.BGE .x20 .x26 92)
    have r1 := b_pure (regions := regions) st 504 _ (by decide) hps dec_504
    have hge : ¬(st.getReg .x20).slt (st.getReg .x26) := by rw [g20, g26, hjk']; simp [BitVec.slt]
    have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 527) := by
      dsimp only [t1, execInstrBr]; rw [ite_eq_left hge]; simp only [MachineState.setPC, hps]; rfl
    have ht1_mem : t1.mem = st.mem := by dsimp only [t1, execInstrBr]; split_ifs <;> rfl
    refine ⟨t1, (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r1)).mono (by omega) (by omega),
      pt1, fun a b => by rw [show rdW t1 (bAddr k a.val b.val) = rdW st (bAddr k a.val b.val) by simp only [rdW, MachineState.getMem, ht1_mem]]; exact hBs a b,
      fun _ _ _ => by simp only [rdW, MachineState.getMem, ht1_mem],
      fun i' j' h => by rw [show rdW t1 (gAddr sb i'.val j'.val) = rdW st (gAddr sb i'.val j'.val) by simp only [rdW, MachineState.getMem, ht1_mem]]; exact hGp i' j' (by omega),
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g19,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g23,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g24,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g25,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g26,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g27⟩
  | succ rem' ih =>
    intro st i j hi hjk hps g23 g24 g25 g26 g27 g19 g20 hBs hGp
    have hjl : j < k := by omega
    have hlt : (st.getReg .x20).slt (st.getReg .x26) = true := by
      rw [g20, g26]; exact b_slt_of_nat_lt (by omega) (by omega) hjl
    let t1 := execInstrBr st (.BGE .x20 .x26 92)
    let t2 := execInstrBr t1 (.MUL .x5 .x19 .x23)
    let t3 := execInstrBr t2 (.ADD .x5 .x24 .x5)
    let t4 := execInstrBr t3 (.MUL .x6 .x20 .x23)
    let t5 := execInstrBr t4 (.ADD .x6 .x24 .x6)
    let t6 := execInstrBr t5 (.ADDI .x7 .x0 0)
    let t7 := execInstrBr t6 (.ADDI .x28 .x0 0)
    have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 505) := by
      dsimp only [t1, execInstrBr]; rw [hlt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, MachineState.setPC]
      exact b_pc_adv st 504 hps
    have pt2 := b_pc_adv t1 505 pt1; have pt3 := b_pc_adv t2 506 pt2
    have pt4 := b_pc_adv t3 507 pt3; have pt5 := b_pc_adv t4 508 pt4
    have pt6 := b_pc_adv t5 509 pt5; have pt7 := b_pc_adv t6 510 pt6
    have r_pre := ((((((b_pure (regions := regions) st 504 _ (by decide) hps dec_504).thenDo
      (b_pure (regions := regions) t1 505 _ (by decide) pt1 dec_505)).thenDo
      (b_pure (regions := regions) t2 506 _ (by decide) pt2 dec_506)).thenDo
      (b_pure (regions := regions) t3 507 _ (by decide) pt3 dec_507)).thenDo
      (b_pure (regions := regions) t4 508 _ (by decide) pt4 dec_508)).thenDo
      (b_pure (regions := regions) t5 509 _ (by decide) pt5 dec_509)).thenDo
      (b_pure (regions := regions) t6 510 _ (by decide) pt6 dec_510)
    have h7_keep : ∀ reg : Reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x28 → t7.getReg reg = st.getReg reg := by
      intro reg h5 h6 h7 h28
      simp [t7, t6, t5, t4, t3, t2, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h5.symm, h6.symm, h7.symm, h28.symm]
      dsimp [t1, execInstrBr]; split_ifs <;> rfl
    have hg5 : t7.getReg .x5 = BitVec.ofNat 64 (bAddr k i 0) := by
      have ht1_r : ∀ reg, t1.getReg reg = st.getReg reg := fun _ => by dsimp only [t1, execInstrBr]; split_ifs <;> rfl
      have ht2_5 : t2.getReg .x5 = BitVec.ofNat 64 (i * (8 * k)) := by
        rw [show t2.getReg .x5 = t1.getReg .x19 * t1.getReg .x23 from gr_pc_eq (by decide),
            ht1_r, ht1_r, g19, g23, bv64_mul_nat]
      have ht2_24 : t2.getReg .x24 = BitVec.ofNat 64 BBase := by
        rw [show t2.getReg .x24 = t1.getReg .x24 from gr_pc_ne (by decide), ht1_r, g24]
      have ht3_5 : t3.getReg .x5 = BitVec.ofNat 64 (BBase + i * (8 * k)) := by
        rw [show t3.getReg .x5 = t2.getReg .x24 + t2.getReg .x5 from gr_pc_eq (by decide),
            ht2_24, ht2_5, bv64_add_nat]
      have hkeep5 : t7.getReg .x5 = t3.getReg .x5 :=
        (gr_pc_ne (by decide : Reg.x28 ≠ .x5)).trans <| (gr_pc_ne (by decide : Reg.x7 ≠ .x5)).trans <|
          (gr_pc_ne (by decide : Reg.x6 ≠ .x5)).trans (gr_pc_ne (by decide : Reg.x6 ≠ .x5))
      rw [hkeep5, ht3_5]
      exact congrArg (BitVec.ofNat 64) (by unfold bAddr; simp only [Nat.add_zero]; rw [Nat.mul_comm i (8 * k), Nat.mul_assoc])
    have hg6 : t7.getReg .x6 = BitVec.ofNat 64 (bAddr k j 0) := by
      have ht1_r : ∀ reg, t1.getReg reg = st.getReg reg := fun _ => by dsimp only [t1, execInstrBr]; split_ifs <;> rfl
      have ht3_r : ∀ reg, reg ≠ .x5 → t3.getReg reg = st.getReg reg := fun reg hr =>
        (gr_pc_ne hr.symm).trans <| (gr_pc_ne hr.symm).trans (ht1_r reg)
      have ht4_6 : t4.getReg .x6 = BitVec.ofNat 64 (j * (8 * k)) := by
        rw [show t4.getReg .x6 = t3.getReg .x20 * t3.getReg .x23 from gr_pc_eq (by decide),
            ht3_r .x20 (by decide), ht3_r .x23 (by decide), g20, g23, bv64_mul_nat]
      have ht4_24 : t4.getReg .x24 = BitVec.ofNat 64 BBase := by
        rw [show t4.getReg .x24 = t3.getReg .x24 from gr_pc_ne (by decide), ht3_r .x24 (by decide), g24]
      have ht5_6 : t5.getReg .x6 = BitVec.ofNat 64 (BBase + j * (8 * k)) := by
        rw [show t5.getReg .x6 = t4.getReg .x24 + t4.getReg .x6 from gr_pc_eq (by decide),
            ht4_24, ht4_6, bv64_add_nat]
      have hkeep6 : t7.getReg .x6 = t5.getReg .x6 :=
        (gr_pc_ne (by decide : Reg.x28 ≠ .x6)).trans (gr_pc_ne (by decide : Reg.x7 ≠ .x6))
      rw [hkeep6, ht5_6]
      exact congrArg (BitVec.ofNat 64) (by unfold bAddr; simp only [Nat.add_zero]; rw [Nat.mul_comm j (8 * k), Nat.mul_assoc])
    have hg7 : (t7.getReg .x7).toInt = ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < 0), B ⟨i, hi⟩ c * B ⟨j, hjl⟩ c := by
      have : t7.getReg .x7 = 0#64 := by
        simp [t7, t6, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne, MachineState.getReg_setPC]
        rfl
      rw [this]; simp
    have hg28 : t7.getReg .x28 = BitVec.ofNat 64 0 := by
      simp [t7, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC]; rfl
    have hmt7 : t7.mem = st.mem := by
      simp [t7, t6, t5, t4, t3, t2, execInstrBr, MachineState.setReg, MachineState.setPC]
      dsimp [t1, execInstrBr]; split_ifs <;> rfl
    obtain ⟨tm, r_gr, p_m, m_m, hg_ij, tm19, tm20, tm23, tm24, tm25, tm26, tm27⟩ :=
      run_gr_loop hk hkp hp hsb hperm hb k t7 i j hi hjl 0 (by omega) pt7
        ((h7_keep .x23 (by decide) (by decide) (by decide) (by decide)).trans g23)
        ((h7_keep .x24 (by decide) (by decide) (by decide) (by decide)).trans g24)
        ((h7_keep .x25 (by decide) (by decide) (by decide) (by decide)).trans g25)
        ((h7_keep .x26 (by decide) (by decide) (by decide) (by decide)).trans g26)
        ((h7_keep .x27 (by decide) (by decide) (by decide) (by decide)).trans g27)
        ((h7_keep .x19 (by decide) (by decide) (by decide) (by decide)).trans g19)
        ((h7_keep .x20 (by decide) (by decide) (by decide) (by decide)).trans g20)
        hg28 hg5 hg6 hg7 (fun a b => by rw [← hBs a b]; simp [rdW, MachineState.getMem, hmt7])
    -- Store `G[i][j]` at `gAddr sb i j` (idx 520..526).
    let u1 := execInstrBr tm (.SLLI .x5 .x19 2)
    let u2 := execInstrBr u1 (.ADD .x5 .x5 .x20)
    let u3 := execInstrBr u2 (.SLLI .x5 .x5 3)
    let u4 := execInstrBr u3 (.ADD .x5 .x27 .x5)
    let u5 := execInstrBr u4 (.SD .x5 .x7 0)
    let u6 := execInstrBr u5 (.ADDI .x20 .x20 1)
    let u7 := execInstrBr u6 (.JAL .x0 2097064)
    have pu1 := b_pc_adv tm 520 p_m; have pu2 := b_pc_adv u1 521 pu1
    have pu3 := b_pc_adv u2 522 pu2; have pu4 := b_pc_adv u3 523 pu3
    have pu5 := b_pc_adv u4 524 pu4; have pu6 := b_pc_adv u5 525 pu5
    have pu7 : u7.pc = BitVec.ofNat 64 (4096 + 4 * 504) := by
      have hpc7 : u7.pc = u6.pc + signExtend21 (2097064 : BitVec 21) := rfl
      have hpc6 : u6.pc = BitVec.ofNat 64 (4096 + 4 * 526) := pu6
      rw [hpc7, hpc6]; exact pc_jal_526_504
    have ha_g : u4.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (gAddr sb i j) := by
      have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (i * 4) := by
        rw [show u1.getReg .x5 = tm.getReg .x19 <<< (2 : BitVec 6).toNat from gr_pc_eq (by decide), tm19]
        exact bv64_slli i 2 (by decide)
      have hu1_20 : u1.getReg .x20 = BitVec.ofNat 64 j := by
        rw [show u1.getReg .x20 = tm.getReg .x20 from gr_pc_ne (by decide), tm20]
      have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (4 * i + j) := by
        rw [show u2.getReg .x5 = u1.getReg .x5 + u1.getReg .x20 from gr_pc_eq (by decide),
            hu1_5, hu1_20, bv64_add_nat, Nat.mul_comm i 4]
      have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 (8 * (4 * i + j)) := by
        rw [show u3.getReg .x5 = u2.getReg .x5 <<< (3 : BitVec 6).toNat from gr_pc_eq (by decide),
            hu2_5, show (3 : BitVec 6).toNat = 3 from rfl, bv64_slli _ 3 (by decide)]
        exact congrArg (BitVec.ofNat 64) (by change (4 * i + j) * 8 = 8 * (4 * i + j); exact Nat.mul_comm _ _)
      have hu3_27 : u3.getReg .x27 = BitVec.ofNat 64 sb :=
        (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans <|
          (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans tm27
      have hu4_5 : u4.getReg .x5 = BitVec.ofNat 64 (gAddr sb i j) := by
        rw [show u4.getReg .x5 = u3.getReg .x27 + u3.getReg .x5 from gr_pc_eq (by decide),
            hu3_27, hu3_5, bv64_add_nat]; rfl
      rw [hu4_5, show signExtend12 0 = 0#64 from rfl, BitVec.add_zero]
    have r_st := (((((b_pure (regions := regions) tm 520 _ (by decide) p_m dec_520).thenDo
      (b_pure (regions := regions) u1 521 _ (by decide) pu1 dec_521)).thenDo
      (b_pure (regions := regions) u2 522 _ (by decide) pu2 dec_522)).thenDo
      (b_pure (regions := regions) u3 523 _ (by decide) pu3 dec_523)).thenDo
      (GuardedRuns.step_sd (regions := regions) (by decide) pu4 dec_524 ha_g
        (by unfold MEMORY_BYTES gAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega)
        (by unfold gAddr; have := hsb.align; omega)
        (by rw [hsb.sb_eq, gAddr]; exact hperm.scr_w _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
      (b_pure (regions := regions) u5 525 _ (by decide) pu5 dec_525) |>.thenDo
      (b_pure (regions := regions) u6 526 _ (by decide) pu6 dec_526)
    have hu7_mem : ∀ a, a < 2 ^ 64 → rdW u7 a = if a = gAddr sb i j then tm.getReg .x7 else rdW st a := fun a ha => by
      have hm_jal : u7.mem = u6.mem := mem_exec_jal u6 .x0 2097064
      have hm_add : u6.mem = u5.mem := mem_exec_addi u5 .x20 .x20 1
      have hm5 : rdW u7 a = rdW u5 a := by simp only [rdW, MachineState.getMem, hm_jal, hm_add]
      have ha_g_hi : gAddr sb i j < 2 ^ 64 := by unfold gAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega
      have hu4_7 : u4.getReg .x7 = tm.getReg .x7 :=
        (gr_pc_ne (by decide : Reg.x5 ≠ .x7)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x7)).trans <|
        (gr_pc_ne (by decide : Reg.x5 ≠ .x7)).trans (gr_pc_ne (by decide : Reg.x5 ≠ .x7))
      have hu4_mem : u4.mem = st.mem := m_m.trans hmt7
      rw [hm5, rdW_exec_sd u4 _ _ _ _ _ ha_g ha_g_hi ha, hu4_7]
      have hru : rdW u4 a = rdW st a := by simp only [rdW, MachineState.getMem, hu4_mem]
      rw [hru]
    have hB_u7 : HasB u7 k B := fun a b => by
      have hlt_a : bAddr k a.val b.val < sb := by
        have := hsb.lo; unfold outAddr outBase riscvDimensionOutputBase inputBytes at this
        have hkw : inputLimbs p = 1 := by interval_cases p <;> decide
        rw [hkw] at this
        have hk2 : k * a.val + b.val < k * k := by
          have h1 := Nat.mul_le_mul_left k (show a.val + 1 ≤ k by omega)
          rw [Nat.mul_succ] at h1; omega
        unfold bAddr BBase; omega
      have ha_lt : bAddr k a.val b.val < 2 ^ 64 := by have := hsb.hi; unfold SCRATCH_BYTES at this; omega
      rw [hu7_mem _ ha_lt, ite_eq_right (by unfold gAddr; omega)]; exact hBs a b
    have hG_u7 : ∀ i' j' : Fin k, (i'.val < i ∨ (i'.val = i ∧ j'.val < j + 1)) →
        (rdW u7 (gAddr sb i'.val j'.val)).toInt = G i' j' := fun i' j' h => by
      have ha_lt : gAddr sb i'.val j'.val < 2 ^ 64 := by
        unfold gAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; have := i'.isLt; have := j'.isLt; omega
      rw [hu7_mem _ ha_lt]
      by_cases heq : i'.val = i ∧ j'.val = j
      · have hi' : i' = ⟨i, hi⟩ := Fin.ext heq.1; have hj' : j' = ⟨j, hjl⟩ := Fin.ext heq.2
        have hga : gAddr sb i'.val j'.val = gAddr sb i j := by rw [heq.1, heq.2]
        rw [ite_eq_left hga, hi', hj']; exact hg_ij
      · have hne : gAddr sb i'.val j'.val ≠ gAddr sb i j := by unfold gAddr; omega
        rw [ite_eq_right hne]; exact hGp i' j' (by omega)
    have hu7_regs : u7.getReg .x20 = BitVec.ofNat 64 (j + 1) ∧ u7.getReg .x19 = BitVec.ofNat 64 i ∧
        u7.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ u7.getReg .x24 = BitVec.ofNat 64 BBase ∧
        u7.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ u7.getReg .x26 = BitVec.ofNat 64 k ∧
        u7.getReg .x27 = BitVec.ofNat 64 sb := by
      have hkeep : ∀ reg : Reg, reg ≠ .x5 → reg ≠ .x20 → u7.getReg reg = tm.getReg reg := fun reg h5 h20 => by
        by_cases h0 : reg = .x0
        · subst h0; rfl
        · exact (gr_pc_ne (Ne.symm h0)).trans <| (gr_pc_ne h20.symm).trans <|
            (show u5.getReg reg = u4.getReg reg from rfl).trans <|
            (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans <| (gr_pc_ne h5.symm).trans (gr_pc_ne h5.symm)
      have hu7_20 : u7.getReg .x20 = BitVec.ofNat 64 (j + 1) := by
        have h1 : u7.getReg .x20 = u6.getReg .x20 := gr_pc_ne (by decide : Reg.x0 ≠ .x20)
        have h2 : u6.getReg .x20 = u5.getReg .x20 + signExtend12 1 := gr_pc_eq (by decide)
        have h3 : u5.getReg .x20 = tm.getReg .x20 :=
          (show u5.getReg .x20 = u4.getReg .x20 from rfl).trans <|
          (gr_pc_ne (by decide : Reg.x5 ≠ .x20)).trans <| (gr_pc_ne (by decide : Reg.x5 ≠ .x20)).trans <|
            (gr_pc_ne (by decide : Reg.x5 ≠ .x20)).trans (gr_pc_ne (by decide : Reg.x5 ≠ .x20))
        rw [h1, h2, h3, tm20, show signExtend12 1 = BitVec.ofNat 64 1 from rfl, bv64_add_nat]
      exact ⟨hu7_20, (hkeep .x19 (by decide) (by decide)).trans tm19,
        (hkeep .x23 (by decide) (by decide)).trans tm23,
        (hkeep .x24 (by decide) (by decide)).trans tm24,
        (hkeep .x25 (by decide) (by decide)).trans tm25,
        (hkeep .x26 (by decide) (by decide)).trans tm26,
        (hkeep .x27 (by decide) (by decide)).trans tm27⟩
    obtain ⟨st', r_rest, p_end, hB', hmo', hG', s19', s23', s24', s25', s26', s27'⟩ :=
      ih u7 i (j + 1) hi (by omega) pu7 hu7_regs.2.2.1 hu7_regs.2.2.2.1 hu7_regs.2.2.2.2.1
        hu7_regs.2.2.2.2.2.1 hu7_regs.2.2.2.2.2.2 hu7_regs.2.1 hu7_regs.1 hB_u7 hG_u7
    have htot : GuardedRunsLe regions image st st' ((7 + (9 * k + 1) + 7) + (rem' * 60 + 2))
        ((9 + (10 * k + 1) + 7) + (rem' * 68 + 2)) := by
      have hstep := (GuardedRunsLe.of_exact (by
        have := (r_pre.thenDo r_gr).thenDo r_st
        simp only [instructionCycles] at this
        exact this)).thenDo r_rest
      exact hstep.mono (by omega) (by omega)
    refine ⟨st', htot.mono (by omega) (by omega), p_end, hB',
      fun a ha hne => (hmo' a ha hne).trans (by
        rw [hu7_mem a ha, ite_eq_right (by unfold gAddr; omega)]),
      hG', s19', s23', s24', s25', s26', s27'⟩

theorem run_gi_loop {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hb : BareissBounds B) :
    let G := gramMat B
    ∀ (rem : Nat) (st : State) (i : Nat), i + rem = k →
    st.pc = BitVec.ofNat 64 (4096 + 4 * 502) →
    st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
    st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
    st.getReg .x27 = BitVec.ofNat 64 sb → st.getReg .x19 = BitVec.ofNat 64 i →
    HasB st k B →
    (∀ i' j' : Fin k, i'.val < i → (rdW st (gAddr sb i'.val j'.val)).toInt = G i' j') →
    ∃ st', GuardedRunsLe regions image st st' (rem * 246 + 1) (rem * 278 + 1) ∧
      st'.pc = BitVec.ofNat 64 (4096 + 4 * 529) ∧
      HasB st' k B ∧ HasG st' sb k G ∧
      MemOutside st' st sb (sb + 128) ∧
      st'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ st'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      st'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ st'.getReg .x26 = BitVec.ofNat 64 k ∧
      st'.getReg .x27 = BitVec.ofNat 64 sb := by
  intro G rem
  induction rem with
  | zero =>
    intro st i hik hps g23 g24 g25 g26 g27 g19 hBs hGp
    have hik' : i = k := by omega
    let t1 := execInstrBr st (.BGE .x19 .x26 108)
    have r1 := b_pure (regions := regions) st 502 _ (by decide) hps dec_502
    have hge : ¬(st.getReg .x19).slt (st.getReg .x26) := by rw [g19, g26, hik']; simp [BitVec.slt]
    have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 529) := by
      dsimp only [t1, execInstrBr]; rw [ite_eq_left hge]; simp only [MachineState.setPC, hps]; rfl
    have ht1_mem : t1.mem = st.mem := by dsimp only [t1, execInstrBr]; split_ifs <;> rfl
    exact ⟨t1, (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r1)).mono (by omega) (by omega),
      pt1, fun a b => by rw [show rdW t1 (bAddr k a.val b.val) = rdW st (bAddr k a.val b.val) by simp only [rdW, MachineState.getMem, ht1_mem]]; exact hBs a b,
      fun a b => by rw [show rdW t1 (gAddr sb a.val b.val) = rdW st (gAddr sb a.val b.val) by simp only [rdW, MachineState.getMem, ht1_mem]]; exact hGp a b (by omega),
      fun _ _ _ => by simp only [rdW, MachineState.getMem, ht1_mem],
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g23,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g24,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g25,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g26,
      by dsimp [t1, execInstrBr]; split_ifs <;> exact g27⟩
  | succ rem' ih =>
    intro st i hik hps g23 g24 g25 g26 g27 g19 hBs hGp
    have hil : i < k := by omega
    have hlt : (st.getReg .x19).slt (st.getReg .x26) = true := by
      rw [g19, g26]; exact b_slt_of_nat_lt (by omega) (by omega) hil
    let t1 := execInstrBr st (.BGE .x19 .x26 108)
    let t2 := execInstrBr t1 (.ADDI .x20 .x0 0)
    have pt1 : t1.pc = BitVec.ofNat 64 (4096 + 4 * 503) := by
      dsimp only [t1, execInstrBr]; rw [hlt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, MachineState.setPC]
      exact b_pc_adv st 502 hps
    have pt2 := b_pc_adv t1 503 pt1
    have r_p := (b_pure (regions := regions) st 502 _ (by decide) hps dec_502).thenDo (b_pure (regions := regions) t1 503 _ (by decide) pt1 dec_503)
    have ht2_k : ∀ r : Reg, r ≠ .x20 → t2.getReg r = st.getReg r := fun r hr => by
      simp [t2, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, hr.symm]
      dsimp [t1, execInstrBr]; split_ifs <;> rfl
    have ht2_mem : t2.mem = st.mem := by
      dsimp only [t2, t1, execInstrBr]; split_ifs <;> rfl
    obtain ⟨tm, r_gj, p_m, hBm, hmom, hGm, tm19, tm23, tm24, tm25, tm26, tm27⟩ :=
      run_gj_loop hk hkp hp hsb hperm hb k t2 i 0 hil (by omega) pt2
        ((ht2_k .x23 (by decide)).trans g23) ((ht2_k .x24 (by decide)).trans g24)
        ((ht2_k .x25 (by decide)).trans g25) ((ht2_k .x26 (by decide)).trans g26)
        ((ht2_k .x27 (by decide)).trans g27) ((ht2_k .x19 (by decide)).trans g19)
        (by simp [t2, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC]; rfl)
        (fun a b => by rw [show rdW t2 (bAddr k a.val b.val) = rdW st (bAddr k a.val b.val) by simp only [rdW, MachineState.getMem, ht2_mem]]; exact hBs a b)
        (fun a b h => by rw [show rdW t2 (gAddr sb a.val b.val) = rdW st (gAddr sb a.val b.val) by simp only [rdW, MachineState.getMem, ht2_mem]]; exact hGp a b (by omega))
    let u1 := execInstrBr tm (.ADDI .x19 .x19 1)
    let u2 := execInstrBr u1 (.JAL .x0 2097048)
    have pu1 := b_pc_adv tm 527 p_m
    have pu2 : u2.pc = BitVec.ofNat 64 (4096 + 4 * 502) := by
      have hpc2 : u2.pc = u1.pc + signExtend21 (2097048 : BitVec 21) := rfl
      have hpc1 : u1.pc = BitVec.ofNat 64 (4096 + 4 * 528) := pu1
      rw [hpc2, hpc1]; exact pc_jal_528_502
    have r_n := (b_pure (regions := regions) tm 527 _ (by decide) p_m dec_527).thenDo (b_pure (regions := regions) u1 528 _ (by decide) pu1 dec_528)
    have hu2_r : u2.getReg .x19 = BitVec.ofNat 64 (i + 1) ∧ u2.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
        u2.getReg .x24 = BitVec.ofNat 64 BBase ∧ u2.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
        u2.getReg .x26 = BitVec.ofNat 64 k ∧ u2.getReg .x27 = BitVec.ofNat 64 sb := by
      have hk : ∀ reg : Reg, reg ≠ .x19 → u2.getReg reg = tm.getReg reg := fun reg hr => by
        by_cases h0 : reg = .x0
        · subst h0; rfl
        · simp only [u2, u1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
            Ne.symm h0, hr.symm, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      have hu19 : u2.getReg .x19 = BitVec.ofNat 64 (i + 1) := by
        simp only [u2, u1, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
          MachineState.getReg_setPC, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, tm19]
        rw [show signExtend12 1 = BitVec.ofNat 64 1 from rfl, bv64_add_nat]
      exact ⟨hu19, (hk .x23 (by decide)).trans tm23, (hk .x24 (by decide)).trans tm24,
        (hk .x25 (by decide)).trans tm25, (hk .x26 (by decide)).trans tm26, (hk .x27 (by decide)).trans tm27⟩
    obtain ⟨st', r_rest, p_end, hB', hG', hmo', s23', s24', s25', s26', s27'⟩ :=
      ih u2 (i + 1) (by omega) pu2 hu2_r.2.1 hu2_r.2.2.1 hu2_r.2.2.2.1 hu2_r.2.2.2.2.1 hu2_r.2.2.2.2.2 hu2_r.1 hBm
        (fun a b h => hGm a b (by omega))
    have htot := ((GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_p)).thenDo r_gj).thenDo
      (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_n)) |>.thenDo r_rest
    exact ⟨st', htot.mono (by omega) (by omega), p_end, hB', hG',
      fun a ha hne => (hmo' a ha hne).trans ((hmom a ha hne).trans (by simp only [rdW, MachineState.getMem, ht2_mem])),
      s23', s24', s25', s26', s27'⟩

/-- Steps 1..4 of `bareiss_gs` (`idx = 500..534`): save `ra`, compute `G`, initialize `D[0] = 1`. -/
theorem run_gram_and_d0 {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (s : State) (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions) (hb : BareissBounds B)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 500))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hB : HasB s k B) :
    let G := gramMat B
    ∃ sd0,
      GuardedRunsLe regions image s sd0 (k * 246 + 9) (k * 278 + 9) ∧
      sd0.pc = BitVec.ofNat 64 (4096 + 4 * 535) ∧
      sd0.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
      sd0.getReg .x24 = BitVec.ofNat 64 BBase ∧
      sd0.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
      sd0.getReg .x26 = BitVec.ofNat 64 k ∧
      sd0.getReg .x27 = BitVec.ofNat 64 sb ∧
      sd0.getReg .x19 = BitVec.ofNat 64 0 ∧
      HasB sd0 k B ∧ HasG sd0 sb k G ∧ HasD sd0 sb 0 G ∧
      MemOutside sd0 s sb (sb + 616) ∧
      (∀ a, sb + 480 ≤ a → a < sb + 544 → rdW sd0 a = rdW s a) ∧
      rdW sd0 (sb + 608) = s.getReg .x1 := by
  intro G
  let s1 := execInstrBr s (.SD .x27 .x1 608)
  let s2 := execInstrBr s1 (.ADDI .x19 .x0 0)
  have ha_ra : s.getReg .x27 + signExtend12 608 = BitVec.ofNat 64 (sb + 608) := by
    rw [hs11]; exact bv64_add_off sb 608 (by have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by decide)
  have r0 := GuardedRuns.step_sd (regions := regions) (by decide) hpc dec_500 ha_ra
    (by unfold MEMORY_BYTES; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (by have := hsb.align; omega)
    (by rw [hsb.sb_eq]; exact hperm.scr_w 608 (by unfold SCRATCH_BYTES; decide) (by decide))
  have p1 := b_pc_adv s 500 hpc
  have r1 := b_pure (regions := regions) s1 501 _ (by decide) p1 dec_501
  have p2 := b_pc_adv s1 501 p1
  have hs2_ra_mem : rdW s2 (sb + 608) = s.getReg .x1 := by
    have hhi : sb + 608 < 2 ^ 64 := by have := hsb.hi; unfold SCRATCH_BYTES at this; omega
    rw [rdW_exec_pure s1 _ _ rfl, rdW_exec_sd s _ _ _ _ _ ha_ra hhi hhi, ite_eq_left rfl]
  have hs2_keep_mem : ∀ a, a < 2 ^ 64 → a ≠ sb + 608 → rdW s2 a = rdW s a := fun a ha hne => by
    have hhi : sb + 608 < 2 ^ 64 := by have := hsb.hi; unfold SCRATCH_BYTES at this; omega
    rw [rdW_exec_pure s1 _ _ rfl, rdW_exec_sd s _ _ _ _ _ ha_ra hhi ha, ite_eq_right hne]
  have hs2_regs : s2.getReg .x19 = 0#64 ∧ s2.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
      s2.getReg .x24 = BitVec.ofNat 64 BBase ∧ s2.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
      s2.getReg .x26 = BitVec.ofNat 64 k ∧ s2.getReg .x27 = BitVec.ofNat 64 sb := by
    have hsm : ∀ r, s1.getReg r = s.getReg r := fun _ => rfl
    refine ⟨?_, (hsm .x23).trans hs7, (hsm .x24).trans hs8, (hsm .x25).trans hs9, (hsm .x26).trans hs10, (hsm .x27).trans hs11⟩
    simp only [s2, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC,
      show (Reg.x19 : Reg) ≠ .x0 by decide, ↓reduceIte, hsm .x0,
      show s.getReg .x0 = 0#64 from rfl, show signExtend12 0#12 = 0#64 from rfl]
    rfl
  obtain ⟨sg, r_gi, p_g, hBg, hGg, hmog, sg23, sg24, sg25, sg26, sg27⟩ :=
    run_gi_loop hk hkp hp hsb hperm hb k s2 0 (by omega) p2 hs2_regs.2.1 hs2_regs.2.2.1 hs2_regs.2.2.2.1 hs2_regs.2.2.2.2.1
      hs2_regs.2.2.2.2.2 hs2_regs.1 (fun a b => by
        have hk2 : k * a.val + b.val < k * k := by
          have h1 := Nat.mul_le_mul_left k (show a.val + 1 ≤ k by omega)
          rw [Nat.mul_succ] at h1; omega
        have hlo : bAddr k a.val b.val < sb := by
          have := hsb.lo; unfold outAddr outBase riscvDimensionOutputBase inputBytes at this
          have hkw : inputLimbs p = 1 := by interval_cases p <;> decide
          rw [hkw] at this
          unfold bAddr BBase; omega
        rw [hs2_keep_mem _ (by have := hsb.hi; omega) (by omega)]; exact hB a b) (fun _ _ h => by omega)
  -- Step 4: Initialize `D[0] = 1`, `s3 = 0` (idx 529..534).
  let d0s1 := execInstrBr sg (.ADDI .x5 .x0 1)
  have hd_init_base : d0s1.getReg .x27 = BitVec.ofNat 64 sb := (gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans sg27
  have hd_init_val : d0s1.getReg .x5 = 1#64 := by
    rw [show d0s1.getReg .x5 = sg.getReg .x0 + signExtend12 1 from gr_pc_eq (by decide),
        show sg.getReg .x0 = 0#64 from rfl]; rfl
  obtain ⟨d0s5, r_d0sd, p_d0, hd0_regs, hd0_mem⟩ :=
    run_sd256 hsb hperm (idx := 530) (base := 128) (soff := 0) (by decide) (b_pc_adv sg 529 p_g)
      (by simpa using hd_init_base) rfl rfl rfl rfl (by unfold SCRATCH_BYTES; decide) (by decide) (by decide) (by decide)
      dec_530 dec_531 dec_532 dec_533
  let sd0 := execInstrBr d0s5 (.ADDI .x19 .x0 0)
  have r_d0 := ((b_pure (regions := regions) sg 529 _ (by decide) p_g dec_529).thenDo r_d0sd).thenDo (b_pure (regions := regions) d0s5 534 _ (by decide) p_d0 dec_534)
  have p_sd0 := b_pc_adv d0s5 534 p_d0
  have hD0 : HasD sd0 sb 0 G := by
    intro m hm; rcases Nat.eq_zero_of_le_zero hm with rfl
    have hr : ∀ limb < 4, rdW sd0 (dAddr sb 0 limb) = if limb = 0 then 1#64 else 0#64 := fun limb hl => by
      have hm0 : rdW sd0 (dAddr sb 0 limb) = rdW d0s5 (dAddr sb 0 limb) := by
        simp only [sd0, execInstrBr, rdW, MachineState.getMem, MachineState.setReg, MachineState.setPC]
      rw [hm0, hd0_mem _ (by unfold dAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega)]
      interval_cases limb <;> simp [dAddr, hd0_regs, hd_init_val, show d0s1.getReg .x0 = 0#64 from rfl]
    simp only [readI256, show dAddr sb 0 0 + 8 = dAddr sb 0 1 by unfold dAddr; ring,
      show dAddr sb 0 0 + 16 = dAddr sb 0 2 by unfold dAddr; ring,
      show dAddr sb 0 0 + 24 = dAddr sb 0 3 by unfold dAddr; ring,
      hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
    rfl
  have hsd0_out : MemOutside sd0 s sb (sb + 616) := fun a ha hne => by
    have hm0 : rdW sd0 a = rdW d0s5 a := rfl
    rw [hm0, hd0_mem a ha]; split_ifs <;> try omega
    have hms : rdW d0s1 a = rdW sg a := rfl
    rw [hms, hmog a ha (by omega), hs2_keep_mem a ha (by omega)]
  have hsd0_xb : ∀ a, sb + 480 ≤ a → a < sb + 544 → rdW sd0 a = rdW s a := fun a h1 h2 => by
    have ha : a < 2 ^ 64 := by have := hsb.hi; unfold SCRATCH_BYTES at this; omega
    have hm0 : rdW sd0 a = rdW d0s5 a := rfl
    rw [hm0, hd0_mem a ha]; split_ifs <;> try omega
    have hms : rdW d0s1 a = rdW sg a := rfl
    rw [hms, hmog a ha (Or.inr (by omega)), hs2_keep_mem a ha (by omega)]
  have hsd0_ra : rdW sd0 (sb + 608) = s.getReg .x1 := by
    have ha : sb + 608 < 2 ^ 64 := by have := hsb.hi; unfold SCRATCH_BYTES at this; omega
    have hm0 : rdW sd0 (sb + 608) = rdW d0s5 (sb + 608) := rfl
    rw [hm0, hd0_mem _ ha]; split_ifs <;> try omega
    have hms : rdW d0s1 (sb + 608) = rdW sg (sb + 608) := rfl
    rw [hms, hmog _ ha (Or.inr (by omega)), hs2_ra_mem]
  have hsd0_B : HasB sd0 k B := fun a b => by
    have hlt : bAddr k a.val b.val < sb := by
      have := hsb.lo; unfold outAddr outBase riscvDimensionOutputBase inputBytes at this
      have hkw : inputLimbs p = 1 := by interval_cases p <;> decide
      rw [hkw] at this
      have hk2 : k * a.val + b.val < k * k := by
        have := Nat.mul_le_mul_left k (show a.val + 1 ≤ k by omega); rw [Nat.mul_succ] at this; omega
      unfold bAddr BBase; omega
    rw [hsd0_out _ (by unfold bAddr BBase at *; have := hsb.hi; unfold SCRATCH_BYTES at this; omega) (Or.inl hlt)]; exact hB a b
  have hsd0_G : HasG sd0 sb k G := fun a b => by
    rw [rdW_exec_pure d0s5 _ _ rfl, hd0_mem _ (by unfold gAddr; have := hsb.hi; unfold SCRATCH_BYTES at this; omega)]
    split_ifs <;> try (unfold gAddr at *; omega)
    rw [rdW_exec_pure sg _ _ rfl]; exact hGg a b
  refine ⟨sd0, ?_, p_sd0,
    (gr_pc_ne (by decide : Reg.x19 ≠ .x23)).trans ((hd0_regs .x23).trans ((gr_pc_ne (by decide : Reg.x5 ≠ .x23)).trans sg23)),
    (gr_pc_ne (by decide : Reg.x19 ≠ .x24)).trans ((hd0_regs .x24).trans ((gr_pc_ne (by decide : Reg.x5 ≠ .x24)).trans sg24)),
    (gr_pc_ne (by decide : Reg.x19 ≠ .x25)).trans ((hd0_regs .x25).trans ((gr_pc_ne (by decide : Reg.x5 ≠ .x25)).trans sg25)),
    (gr_pc_ne (by decide : Reg.x19 ≠ .x26)).trans ((hd0_regs .x26).trans ((gr_pc_ne (by decide : Reg.x5 ≠ .x26)).trans sg26)),
    (gr_pc_ne (by decide : Reg.x19 ≠ .x27)).trans ((hd0_regs .x27).trans ((gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans sg27)),
    by simp [sd0, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setPC]; rfl,
    hsd0_B, hsd0_G, hD0, hsd0_out, hsd0_xb, hsd0_ra⟩
  have htot := (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r0.thenDo r1)).thenDo r_gi
    |>.thenDo (GuardedRunsLe.of_exact (by simpa only [instructionCycles] using r_d0))
  exact htot.mono (by omega) (by omega)

end HermiteSVP.Dim4
