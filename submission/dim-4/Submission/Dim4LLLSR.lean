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
private theorem gr_bge {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BGE rs1 rs2 imm)).getReg r = s.getReg r := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem gr_blt {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BLT rs1 rs2 imm)).getReg r = s.getReg r := by dsimp only [execInstrBr]; split_ifs <;> rfl
private theorem gr_beq {s : State} {rs1 rs2 r : Reg} {imm : BitVec 13} :
    (execInstrBr s (.BEQ rs1 rs2 imm)).getReg r = s.getReg r := by dsimp only [execInstrBr]; split_ifs <;> rfl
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
private theorem mem_beq {s : State} {rs1 rs2 : Reg} {imm : BitVec 13} : (execInstrBr s (.BEQ rs1 rs2 imm)).mem = s.mem := by dsimp only [execInstrBr]; split_ifs <;> rfl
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

private theorem lamIdx_lt_6 (a b : Nat) (hb : b < a) (ha : a < 4) : lamIdx a b < 6 := by
  unfold lamIdx; interval_cases a <;> interval_cases b <;> decide

private theorem lamIdx_inj (a b c d : Nat) (hb : b < a) (ha : a < 4) (hd : d < c) (hc : c < 4)
    (hne : ¬(a = c ∧ b = d)) : lamIdx a b ≠ lamIdx c d := by
  unfold lamIdx; intro h; interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp_all

private theorem sr_lam_loop {regions : MemoryRegions} {p k sb s_idx j : Nat} {B : Fin k → Fin k → Int}
    (st : State) (hk : 2 ≤ k ∧ k ≤ 4) (hjs : j < s_idx) (hsk : s_idx < k)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (q : Int) (hq_bd : |q| < 2 ^ 58) (hB_lo : BBase + 8 * (k * k) ≤ sb)
    (hm_bds : ∀ m < j, |bLam (gramMat B) s_idx m| < 2 ^ 112 ∧ |q * bLam (gramMat B) j m| < 2 ^ 132 ∧
      |bLam (gramMat B) s_idx m - q * bLam (gramMat B) j m| < 2 ^ 134) :
    let hjk : j < k := by omega
    let G := gramMat B
    let B' := rowUpdate B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ q
    let G' := gramMat B'
    ∀ (rem m : Nat) (lst : State),
    j - m = rem → m ≤ j →
    lst.pc = BitVec.ofNat 64 (4096 + 4 * 77) →
    lst.getReg .x19 = BitVec.ofNat 64 s_idx →
    lst.getReg .x20 = BitVec.ofNat 64 j →
    lst.getReg .x21 = BitVec.ofInt 64 q →
    lst.getReg .x22 = BitVec.ofNat 64 m →
    lst.getReg .x27 = BitVec.ofNat 64 sb →
    HasB lst k B' → HasD lst sb k G →
    (∀ i' m', m' < i' → i' ≤ s_idx →
      readI256 lst (lamAddr sb i' m' 0) =
        if i' = s_idx ∧ m' < m then bLam G' s_idx m' else bLam G i' m') →
    (∀ rg : Reg, rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → lst.getReg rg = st.getReg rg) →
    ∃ lst', GuardedRunsLe regions image lst lst' (rem * 97 + 1) (rem * 115 + 1) ∧
      lst'.pc = BitVec.ofNat 64 (4096 + 4 * 123) ∧
      lst'.getReg .x19 = BitVec.ofNat 64 s_idx ∧ lst'.getReg .x20 = BitVec.ofNat 64 j ∧
      lst'.getReg .x21 = BitVec.ofInt 64 q ∧ lst'.getReg .x27 = BitVec.ofNat 64 sb ∧
      HasB lst' k B' ∧ HasD lst' sb k G ∧
      (∀ i' m', m' < i' → i' ≤ s_idx →
        readI256 lst' (lamAddr sb i' m' 0) =
          if i' = s_idx ∧ m' < j then bLam G' s_idx m' else bLam G i' m') ∧
      (∀ rg : Reg, rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → lst'.getReg rg = st.getReg rg) := by
  intro hjk G B' G'
  have hsbl : sb + SCRATCH_BYTES < 2 ^ 64 := hsb.hi
  have hsbl' : sb + 640 < 2 ^ 64 := by unfold SCRATCH_BYTES at hsbl; omega
  have hsba := hsb.align
  have hsbb := hsb.sb_eq
  have hli_lt : ∀ a b : Nat, b < a → a < 4 → lamIdx a b < 6 := lamIdx_lt_6
  have hli_ne : ∀ a b c d : Nat, b < a → a < 4 → d < c → c < 4 → ¬(a = c ∧ b = d) → lamIdx a b ≠ lamIdx c d := lamIdx_inj
  have hq_bv : (BitVec.ofInt 64 q).toInt = q := by
    rw [BitVec.toInt_ofInt]
    have hqb := abs_le.mp hq_bd.le
    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by norm_num
    rw [h264]; unfold Int.bmod
    simp only [show ((18446744073709551616 : Nat) + 1) / 2 = 9223372036854775808 by decide]
    split <;> omega
  intro rem
  induction rem with
  | zero =>
    intro m lst hrem hmj lpc l19 l20 l21 l22 l27 lB lD lL lreg
    have hm_eq : m = j := by omega
    subst hm_eq
    let lst1 := execInstrBr lst (.BGE .x22 .x20 184)
    have hge : ¬((lst.getReg .x22).toInt < (lst.getReg .x20).toInt) := by
      rw [l22, l20]; simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
    have lp1 : lst1.pc = BitVec.ofNat 64 (4096 + 4 * 123) := by
      dsimp [lst1, execInstrBr]
      rw [ite_eq_left (by simp only [BitVec.slt, decide_eq_true_eq]; exact hge), lpc,
        show signExtend13 (184#13) = BitVec.ofNat 64 184 by decide, ← BitVec.ofNat_add]
      simp only [MachineState.setPC]
    exact ⟨lst1, (GuardedRunsLe.of_exact (b_pure (regions := regions) lst 77 _ (by decide) lpc dec_77)).mono
      (by omega) (by simp [instructionCycles]), lp1,
      gr_bge.trans l19, gr_bge.trans l20, gr_bge.trans l21, gr_bge.trans l27,
      lB.of_eq fun a _ _ => rdW_mem_eq mem_bge a,
      lD.of_eq hk.2 fun a _ _ => rdW_mem_eq mem_bge a,
      fun i' m' hm' hi' => by
        rw [readI256_eq_of_words (rdW_mem_eq mem_bge _) (rdW_mem_eq mem_bge _) (rdW_mem_eq mem_bge _) (rdW_mem_eq mem_bge _)]
        exact lL i' m' hm' hi',
      fun rg hrg => gr_bge.trans (lreg rg hrg)⟩
  | succ mr ihm =>
    intro m lst hrem hmj lpc l19 l20 l21 l22 l27 lB lD lL lreg
    have hmlt : m < j := by omega
    have hmb := hm_bds m hmlt
    -- 77: BGE s6 s4 184 (not taken)
    let e0 := execInstrBr lst (.BGE .x22 .x20 184)
    have hslt : (lst.getReg .x22).slt (lst.getReg .x20) = true := by
      rw [l22, l20]; simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
    have pe0 : e0.pc = BitVec.ofNat 64 (4096 + 4 * 78) := by
      dsimp [e0, execInstrBr]; rw [hslt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact b_pc_adv lst 77 lpc
    -- 78..81: sext q into a0..a3
    obtain ⟨e1, r_sx, pe1, hme1, he1_a, hre1⟩ :=
      run_sext64_a (regions := regions) (s := e0) (idx := 78) (rs := .x21) (by decide) pe0 (by decide)
        dec_78 dec_79 dec_80 dec_81
    have he1_q : toI256 (e1.getReg .x10) (e1.getReg .x11) (e1.getReg .x12) (e1.getReg .x13) = q := by
      rw [he1_a, show e0.getReg .x21 = BitVec.ofInt 64 q from gr_bge.trans l21, hq_bv]
    -- 82..87: t0 := sb + 32 * lamIdx j m
    have he1_20 : e1.getReg .x20 = BitVec.ofNat 64 j := (hre1 .x20 (by decide) (by decide) (by decide) (by decide)).trans (gr_bge.trans l20)
    have he1_22 : e1.getReg .x22 = BitVec.ofNat 64 m := (hre1 .x22 (by decide) (by decide) (by decide) (by decide)).trans (gr_bge.trans l22)
    have he1_27 : e1.getReg .x27 = BitVec.ofNat 64 sb := (hre1 .x27 (by decide) (by decide) (by decide) (by decide)).trans (gr_bge.trans l27)
    obtain ⟨e2, r_p1, pe2, hme2, he2_5, hre2⟩ :=
      run_lam_ptr (regions := regions) (s := e1) (idx := 82) (row := j) (col := m) (sb := sb)
        (rd := .x5) (rrow := .x20) (rcol := .x22) (by decide) pe1 (by omega) hmlt he1_20 he1_22 he1_27 (by decide)
        dec_82 dec_83 dec_84 dec_85 dec_86 dec_87
    -- 88..91: load LAM[j][m] into a4..a7
    have hljm : lamIdx j m < 6 := hli_lt j m hmlt (by omega)
    let f1 := execInstrBr e2 (.LD .x14 .x5 288)
    let f2 := execInstrBr f1 (.LD .x15 .x5 296)
    let f3 := execInstrBr f2 (.LD .x16 .x5 304)
    let f4 := execInstrBr f3 (.LD .x17 .x5 312)
    have pf1 : f1.pc = _ := pc_ld.trans (b_pc_adv e2 88 pe2); have pf2 : f2.pc = _ := pc_ld.trans (b_pc_adv f1 89 pf1); have pf3 : f3.pc = _ := pc_ld.trans (b_pc_adv f2 90 pf2); have pf4 : f4.pc = _ := pc_ld.trans (b_pc_adv f3 91 pf3)
    have hf88 : e2.getReg .x5 + signExtend12 288 = BitVec.ofNat 64 (sb + 32 * lamIdx j m + 288) := by
      rw [he2_5, show (288 : BitVec 12) = BitVec.ofNat 12 288 from rfl, bv64_add_off _ 288 (by omega) (by decide)]
    have hf89 : f1.getReg .x5 + signExtend12 296 = BitVec.ofNat 64 (sb + 32 * lamIdx j m + 296) := by
      rw [(gr_ld_ne (by decide)).trans he2_5, show (296 : BitVec 12) = BitVec.ofNat 12 296 from rfl, bv64_add_off _ 296 (by omega) (by decide)]
    have hf90 : f2.getReg .x5 + signExtend12 304 = BitVec.ofNat 64 (sb + 32 * lamIdx j m + 304) := by
      rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans he2_5), show (304 : BitVec 12) = BitVec.ofNat 12 304 from rfl, bv64_add_off _ 304 (by omega) (by decide)]
    have hf91 : f3.getReg .x5 + signExtend12 312 = BitVec.ofNat 64 (sb + 32 * lamIdx j m + 312) := by
      rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans he2_5)), show (312 : BitVec 12) = BitVec.ofNat 12 312 from rfl, bv64_add_off _ 312 (by omega) (by decide)]
    have r_ldjm := (((GuardedRuns.step_ld (regions := regions) (by decide) pe2 dec_88 hf88 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
        (by rw [hsbb, show scratchBase p k + 32 * lamIdx j m + 288 = scratchBase p k + (288 + 32 * lamIdx j m) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pf1 dec_89 hf89 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
        (by rw [hsbb, show scratchBase p k + 32 * lamIdx j m + 296 = scratchBase p k + (296 + 32 * lamIdx j m) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pf2 dec_90 hf90 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
        (by rw [hsbb, show scratchBase p k + 32 * lamIdx j m + 304 = scratchBase p k + (304 + 32 * lamIdx j m) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pf3 dec_91 hf91 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
        (by rw [hsbb, show scratchBase p k + 32 * lamIdx j m + 312 = scratchBase p k + (312 + 32 * lamIdx j m) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))
    -- 92: jal ra, mul256
    let f5 := execInstrBr f4 (.JAL .x1 2256)
    have pf5 : f5.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
      have hf4pc : f4.pc = BitVec.ofNat 64 (4096 + 4 * 92) := pf4
      rw [pc_jal, hf4pc, show signExtend21 (2256 : BitVec 21) = BitVec.ofNat 64 2256 by decide, ← BitVec.ofNat_add]
    have hrf5 : f5.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 93) := by
      rw [gr_jal_eq (by decide)]; exact b_pc_adv f4 92 pf4
    obtain ⟨f6, r_mul, pf6, hmf6, hf6_u, hrf6⟩ := run_mul256 (regions := regions) f5 pf5
    have pf6' : f6.pc = BitVec.ofNat 64 (4096 + 4 * 93) := by rw [pf6, hrf5]; exact even_pc_mask (by omega) (by omega)
    have hmem_e2 : e2.mem = lst.mem := hme2.trans (hme1.trans mem_bge)
    have hmem_f6 : f6.mem = lst.mem :=
      hmf6.trans (mem_jal.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_e2)))))
    have hf5_a : toI256 (f5.getReg .x10) (f5.getReg .x11) (f5.getReg .x12) (f5.getReg .x13) = q := by
      have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → f5.getReg r = e1.getReg r := fun r hr => by
        have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
        have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
        have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
        have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
        have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
        exact (gr_jal_ne h1).trans ((gr_ld_ne h17).trans ((gr_ld_ne h16).trans ((gr_ld_ne h15).trans ((gr_ld_ne h14).trans
          (hre2 r (by rcases hr with rfl|rfl|rfl|rfl <;> decide))))))
      rw [hkeep .x10 (by simp), hkeep .x11 (by simp), hkeep .x12 (by simp), hkeep .x13 (by simp)]; exact he1_q
    have hf5_b : toI256 (f5.getReg .x14) (f5.getReg .x15) (f5.getReg .x16) (f5.getReg .x17) = bLam G j m := by
      have hv14 : f5.getReg .x14 = rdW lst (lamAddr sb j m 0) := by
        rw [(gr_jal_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_ld_ne (by decide)))),
          b_ld_val e2 .x14 .x5 288 (sb + 32 * lamIdx j m + 288) hf88 (by decide), rdW_mem_eq hmem_e2]
        exact congrArg (rdW lst) (by unfold lamAddr; omega)
      have hv15 : f5.getReg .x15 = rdW lst (lamAddr sb j m 0 + 8) := by
        rw [(gr_jal_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_ld_ne (by decide))),
          b_ld_val f1 .x15 .x5 296 (sb + 32 * lamIdx j m + 296) hf89 (by decide), rdW_mem_eq (mem_ld.trans hmem_e2)]
        exact congrArg (rdW lst) (by unfold lamAddr; omega)
      have hv16 : f5.getReg .x16 = rdW lst (lamAddr sb j m 0 + 16) := by
        rw [(gr_jal_ne (by decide)).trans (gr_ld_ne (by decide)),
          b_ld_val f2 .x16 .x5 304 (sb + 32 * lamIdx j m + 304) hf90 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans hmem_e2))]
        exact congrArg (rdW lst) (by unfold lamAddr; omega)
      have hv17 : f5.getReg .x17 = rdW lst (lamAddr sb j m 0 + 24) := by
        rw [gr_jal_ne (by decide),
          b_ld_val f3 .x17 .x5 312 (sb + 32 * lamIdx j m + 312) hf91 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_e2)))]
        exact congrArg (rdW lst) (by unfold lamAddr; omega)
      rw [hv14, hv15, hv16, hv17]
      have hlj := lL j m hmlt (by omega)
      rw [if_neg (by omega)] at hlj
      exact hlj
    have hf6_prod : toI256 (f6.getReg .x10) (f6.getReg .x11) (f6.getReg .x12) (f6.getReg .x13) = q * bLam G j m :=
      (toI256_mul_of_bounds hf6_u (by rw [hf5_a, hf5_b]; have := hmb.2.1; unfold HALF256; exact lt_of_lt_of_le this (by norm_num))).trans (by rw [hf5_a, hf5_b])
    -- Save helper for regs outside clobbers of `e0..f6`
    have hf6_reg : ∀ r : Reg, r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
        f6.getReg r = lst.getReg r := fun r hr => by
      have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hrf6 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
      exact (gr_jal_ne h1).trans ((gr_ld_ne h17).trans ((gr_ld_ne h16).trans ((gr_ld_ne h15).trans ((gr_ld_ne h14).trans
        ((hre2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hre1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
                 (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
                 (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
                 (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans gr_bge))))))
    -- 93..98: t5 := sb + 32 * lamIdx s_idx m
    obtain ⟨g0, r_p2, pg0, hmg0, hg0_30, hrg0⟩ :=
      run_lam_ptr (regions := regions) (s := f6) (idx := 93) (row := s_idx) (col := m) (sb := sb)
        (rd := .x30) (rrow := .x19) (rcol := .x22) (by decide) pf6' (by omega) (by omega)
        ((hf6_reg .x19 (by simp)).trans l19) ((hf6_reg .x22 (by simp)).trans l22) ((hf6_reg .x27 (by simp)).trans l27) (by decide)
        dec_93 dec_94 dec_95 dec_96 dec_97 dec_98
    -- 99..102: load LAM[s_idx][m] into t0,t1,t2,t3 (x5,x6,x7,x28)
    have hlsm : lamIdx s_idx m < 6 := hli_lt s_idx m (by omega) (by omega)
    let g1 := execInstrBr g0 (.LD .x5 .x30 288)
    let g2 := execInstrBr g1 (.LD .x6 .x30 296)
    let g3 := execInstrBr g2 (.LD .x7 .x30 304)
    let g4 := execInstrBr g3 (.LD .x28 .x30 312)
    have pg1 : g1.pc = _ := pc_ld.trans (b_pc_adv g0 99 pg0); have pg2 : g2.pc = _ := pc_ld.trans (b_pc_adv g1 100 pg1); have pg3 : g3.pc = _ := pc_ld.trans (b_pc_adv g2 101 pg2); have pg4 : g4.pc = _ := pc_ld.trans (b_pc_adv g3 102 pg3)
    have hg99 : g0.getReg .x30 + signExtend12 288 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx m + 288) := by
      rw [hg0_30, show (288 : BitVec 12) = BitVec.ofNat 12 288 from rfl, bv64_add_off _ 288 (by omega) (by decide)]
    have hg100 : g1.getReg .x30 + signExtend12 296 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx m + 296) := by
      rw [(gr_ld_ne (by decide)).trans hg0_30, show (296 : BitVec 12) = BitVec.ofNat 12 296 from rfl, bv64_add_off _ 296 (by omega) (by decide)]
    have hg101 : g2.getReg .x30 + signExtend12 304 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx m + 304) := by
      rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hg0_30), show (304 : BitVec 12) = BitVec.ofNat 12 304 from rfl, bv64_add_off _ 304 (by omega) (by decide)]
    have hg102 : g3.getReg .x30 + signExtend12 312 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx m + 312) := by
      rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hg0_30)), show (312 : BitVec 12) = BitVec.ofNat 12 312 from rfl, bv64_add_off _ 312 (by omega) (by decide)]
    have r_ldsm := (((GuardedRuns.step_ld (regions := regions) (by decide) pg0 dec_99 hg99 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
        (by rw [hsbb, show scratchBase p k + 32 * lamIdx s_idx m + 288 = scratchBase p k + (288 + 32 * lamIdx s_idx m) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pg1 dec_100 hg100 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
        (by rw [hsbb, show scratchBase p k + 32 * lamIdx s_idx m + 296 = scratchBase p k + (296 + 32 * lamIdx s_idx m) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pg2 dec_101 hg101 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
        (by rw [hsbb, show scratchBase p k + 32 * lamIdx s_idx m + 304 = scratchBase p k + (304 + 32 * lamIdx s_idx m) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
      (GuardedRuns.step_ld (regions := regions) (by decide) pg3 dec_102 hg102 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
        (by rw [hsbb, show scratchBase p k + 32 * lamIdx s_idx m + 312 = scratchBase p k + (312 + 32 * lamIdx s_idx m) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))
    have hmem_g0 : g0.mem = lst.mem := hmg0.trans hmem_f6
    have hg4_t : toI256 (g4.getReg .x5) (g4.getReg .x6) (g4.getReg .x7) (g4.getReg .x28) = bLam G s_idx m := by
      have hv5 : g4.getReg .x5 = rdW lst (lamAddr sb s_idx m 0) := by
        rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_ld_ne (by decide))),
          b_ld_val g0 .x5 .x30 288 (sb + 32 * lamIdx s_idx m + 288) hg99 (by decide), rdW_mem_eq hmem_g0]
        exact congrArg (rdW lst) (by unfold lamAddr; omega)
      have hv6 : g4.getReg .x6 = rdW lst (lamAddr sb s_idx m 0 + 8) := by
        rw [(gr_ld_ne (by decide)).trans (gr_ld_ne (by decide)),
          b_ld_val g1 .x6 .x30 296 (sb + 32 * lamIdx s_idx m + 296) hg100 (by decide), rdW_mem_eq (mem_ld.trans hmem_g0)]
        exact congrArg (rdW lst) (by unfold lamAddr; omega)
      have hv7 : g4.getReg .x7 = rdW lst (lamAddr sb s_idx m 0 + 16) := by
        rw [gr_ld_ne (by decide),
          b_ld_val g2 .x7 .x30 304 (sb + 32 * lamIdx s_idx m + 304) hg101 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans hmem_g0))]
        exact congrArg (rdW lst) (by unfold lamAddr; omega)
      have hv28 : g4.getReg .x28 = rdW lst (lamAddr sb s_idx m 0 + 24) := by
        rw [b_ld_val g3 .x28 .x30 312 (sb + 32 * lamIdx s_idx m + 312) hg102 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_g0)))]
        exact congrArg (rdW lst) (by unfold lamAddr; omega)
      rw [hv5, hv6, hv7, hv28]
      have hls := lL s_idx m (by omega) le_rfl
      rw [if_neg (by omega)] at hls
      exact hls
    have hg4_a : toI256 (g4.getReg .x10) (g4.getReg .x11) (g4.getReg .x12) (g4.getReg .x13) = q * bLam G j m := by
      have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → g4.getReg r = f6.getReg r := fun r hr => by
        have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
        have h6 : .x6 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
        have h7 : .x7 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
        have h28 : .x28 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
        exact (gr_ld_ne h28).trans ((gr_ld_ne h7).trans ((gr_ld_ne h6).trans ((gr_ld_ne h5).trans
          (hrg0 r (by rcases hr with rfl|rfl|rfl|rfl <;> decide)))))
      rw [hkeep .x10 (by simp), hkeep .x11 (by simp), hkeep .x12 (by simp), hkeep .x13 (by simp)]; exact hf6_prod
    -- 103..116: sub256
    have hsub_bd := abs_le.mp hmb.2.2.le
    have hlo_sub : -(HALF256 : Int) ≤ toI256 (g4.getReg .x5) (g4.getReg .x6) (g4.getReg .x7) (g4.getReg .x28) -
        toI256 (g4.getReg .x10) (g4.getReg .x11) (g4.getReg .x12) (g4.getReg .x13) := by
      rw [hg4_t, hg4_a]; change -(HALF256 : Int) ≤ bLam (gramMat B) s_idx m - q * bLam (gramMat B) j m
      have hcap : (2 : Int) ^ 134 ≤ HALF256 := by unfold HALF256; norm_num
      linarith
    have hhi_sub : toI256 (g4.getReg .x5) (g4.getReg .x6) (g4.getReg .x7) (g4.getReg .x28) -
        toI256 (g4.getReg .x10) (g4.getReg .x11) (g4.getReg .x12) (g4.getReg .x13) < HALF256 := by
      rw [hg4_t, hg4_a]; change bLam (gramMat B) s_idx m - q * bLam (gramMat B) j m < HALF256
      have hcap : (2 : Int) ^ 134 < HALF256 := by unfold HALF256; norm_num
      linarith
    obtain ⟨g5, r_sub, pg5, hmg5, hg5_diff, hrg5⟩ :=
      run_sub256_lam (regions := regions) (s := g4) (idx := 103) (by decide) pg4 hlo_sub hhi_sub
        dec_103 dec_104 dec_105 dec_106 dec_107 dec_108 dec_109 dec_110 dec_111 dec_112 dec_113 dec_114 dec_115 dec_116
    -- 117..120: store updated LAM[s_idx][m]
    have hg5_30 : g5.getReg .x30 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx m) :=
      (hrg5 .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hg0_30
    obtain ⟨g6, r_sd, pg6, hrg6, hmg6⟩ :=
      run_sd256 hsb hperm (idx := 117) (rs1 := .x30) (r0 := .x5) (r1 := .x6) (r2 := .x7) (r3 := .x28)
        (base := 288) (soff := 32 * lamIdx s_idx m) (by decide) pg5 hg5_30 rfl rfl rfl rfl
        (by unfold SCRATCH_BYTES; omega) (by omega) (by decide) (by decide) dec_117 dec_118 dec_119 dec_120
    -- 121..122: s6 := s6 + 1; jal zero, sr_lam_loop
    let g7 := execInstrBr g6 (.ADDI .x22 .x22 1)
    let g8 := execInstrBr g7 (.JAL .x0 2096972)
    have pg7 : g7.pc = _ := pc_addi.trans (b_pc_adv g6 121 pg6)
    have pg8 : g8.pc = BitVec.ofNat 64 (4096 + 4 * 77) := by
      have hg7pc : g7.pc = BitVec.ofNat 64 (4096 + 4 * 122) := pg7
      rw [pc_jal, hg7pc, show signExtend21 (2096972 : BitVec 21) = BitVec.ofInt 64 (-180) by decide]; decide
    have r_tail := (b_pure (regions := regions) g6 121 _ (by decide) pg6 dec_121).thenDo
      (b_pure (regions := regions) g7 122 _ (by decide) pg7 dec_122)
    have hmem_g8 : g8.mem = g6.mem := mem_jal.trans mem_addi
    have hmem_g4 : g4.mem = lst.mem :=
      mem_ld.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans (hmg0.trans hmem_f6))))
    have hg8_mem : ∀ a, a < 2 ^ 64 →
        (a < lamAddr sb s_idx m 0 ∨ lamAddr sb s_idx m 0 + 32 ≤ a) → rdW g8 a = rdW lst a := fun a ha ho => by
      have h := hmg6 a ha; unfold lamAddr at ho
      simp only [show a ≠ sb + 32 * lamIdx s_idx m + 288 by omega,
        show a ≠ sb + 32 * lamIdx s_idx m + 296 by omega,
        show a ≠ sb + 32 * lamIdx s_idx m + 304 by omega,
        show a ≠ sb + 32 * lamIdx s_idx m + 312 by omega, ite_false] at h
      rw [rdW_mem_eq hmem_g8 a, h, rdW_mem_eq (hmg5.trans hmem_g4) a]
    have hg8_lam_eq : readI256 g8 (lamAddr sb s_idx m 0) = bLam G' s_idx m := by
      have ha0 : lamAddr sb s_idx m 0 = sb + 32 * lamIdx s_idx m + 288 := by unfold lamAddr; omega
      have h0 := hmg6 (sb + 32 * lamIdx s_idx m + 288) (by omega)
      have h1 := hmg6 (sb + 32 * lamIdx s_idx m + 296) (by omega)
      have h2 := hmg6 (sb + 32 * lamIdx s_idx m + 304) (by omega)
      have h3 := hmg6 (sb + 32 * lamIdx s_idx m + 312) (by omega)
      have e0' : rdW g8 (lamAddr sb s_idx m 0) = g5.getReg .x5 := by
        rw [rdW_mem_eq hmem_g8, ha0, h0, if_pos rfl]
      have e1' : rdW g8 (lamAddr sb s_idx m 0 + 8) = g5.getReg .x6 := by
        rw [rdW_mem_eq hmem_g8, show lamAddr sb s_idx m 0 + 8 = sb + 32 * lamIdx s_idx m + 296 by omega, h1,
          if_neg (by omega), if_pos (by omega)]
      have e2' : rdW g8 (lamAddr sb s_idx m 0 + 16) = g5.getReg .x7 := by
        rw [rdW_mem_eq hmem_g8, show lamAddr sb s_idx m 0 + 16 = sb + 32 * lamIdx s_idx m + 304 by omega, h2,
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have e3' : rdW g8 (lamAddr sb s_idx m 0 + 24) = g5.getReg .x28 := by
        rw [rdW_mem_eq hmem_g8, show lamAddr sb s_idx m 0 + 24 = sb + 32 * lamIdx s_idx m + 312 by omega, h3,
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [readI256, e0', e1', e2', e3', hg5_diff, hg4_t, hg4_a]
      have hupd := rowUpdate_bLam_eq B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ hjs q m (by omega) hk.2
      simpa [B', G', G, hmlt] using hupd.symm
    have hg8_keep : ∀ rg : Reg, rg = .x19 ∨ rg = .x20 ∨ rg = .x21 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 →
        g8.getReg rg = lst.getReg rg := fun rg hrg => by
      have h0 : .x0 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h22 : .x22 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h5 : .x5 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h6 : .x6 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h7 : .x7 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h28 : .x28 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (gr_jal_ne h0).trans ((gr_addi_ne h22).trans ((hrg6 rg).trans
        ((hrg5 rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((gr_ld_ne h28).trans ((gr_ld_ne h7).trans ((gr_ld_ne h6).trans ((gr_ld_ne h5).trans
          ((hrg0 rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          (hf6_reg rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))))))))))
    have hg8_22 : g8.getReg .x22 = BitVec.ofNat 64 (m + 1) := by
      have hg4_22 : g4.getReg .x22 = BitVec.ofNat 64 m :=
        (gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans
          ((hrg0 .x22 (by decide)).trans ((hf6_reg .x22 (by simp)).trans l22)))))
      rw [gr_jal_ne (by decide), gr_addi_eq (by decide), hrg6 .x22,
        hrg5 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hg4_22, bv64_sext_1_l]
      exact (BitVec.ofNat_add m 1).symm
    have r_iter := (((((((((GuardedRunsLe.of_exact (b_pure (regions := regions) lst 77 _ (by decide) lpc dec_77)).thenDo
      (GuardedRunsLe.of_exact r_sx)).thenDo (GuardedRunsLe.of_exact r_p1)).thenDo
      (GuardedRunsLe.of_exact r_ldjm)).thenDo (GuardedRunsLe.of_exact (b_pure (regions := regions) f4 92 _ (by decide) pf4 dec_92))).thenDo
      (GuardedRunsLe.of_exact r_mul)).thenDo (GuardedRunsLe.of_exact r_p2)).thenDo
      (GuardedRunsLe.of_exact r_ldsm)).thenDo (GuardedRunsLe.of_exact r_sub)).thenDo
      ((GuardedRunsLe.of_exact r_sd).thenDo (GuardedRunsLe.of_exact r_tail))
    obtain ⟨lst', r_rest, plst', h19l, h20l, h21l, h27l, hBl, hDl, hLl, hregl⟩ :=
      ihm (m + 1) g8 (by omega) (by omega) pg8
        ((hg8_keep .x19 (by simp)).trans l19) ((hg8_keep .x20 (by simp)).trans l20)
        ((hg8_keep .x21 (by simp)).trans l21) hg8_22 ((hg8_keep .x27 (by simp)).trans l27)
        (lB.of_eq fun a h1 h2 =>
          hg8_mem a (by have hk_sq : k * k ≤ 16 := Nat.mul_le_mul hk.2 hk.2; unfold BBase DIMENSION_INPUT_BASE at *; omega) (Or.inl (by unfold lamAddr; omega)))
        (lD.of_eq hk.2 fun a h1 h2 => hg8_mem a (by omega) (Or.inl (by unfold lamAddr; omega)))
        (fun i' m' hm' hi' => by
          by_cases heq : i' = s_idx ∧ m' = m
          · rw [heq.1, heq.2, if_pos ⟨rfl, by omega⟩]; exact hg8_lam_eq
          · have hne : lamIdx i' m' ≠ lamIdx s_idx m := hli_ne i' m' s_idx m hm' (by omega) (by omega) (by omega) heq
            have hli' : lamIdx i' m' < 6 := hli_lt i' m' hm' (by omega)
            have hg8_l : ∀ a, sb + 288 ≤ a → a < sb + 480 → (a < lamAddr sb s_idx m 0 ∨ lamAddr sb s_idx m 0 + 32 ≤ a) → rdW g8 a = rdW lst a :=
              fun a h1 h2 ho => hg8_mem a (by omega) ho
            have hread := readI256_eq_of_words
              (hg8_l (lamAddr sb i' m' 0) (by unfold lamAddr; omega) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
              (hg8_l (lamAddr sb i' m' 0 + 8) (by unfold lamAddr; omega) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
              (hg8_l (lamAddr sb i' m' 0 + 16) (by unfold lamAddr; omega) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
              (hg8_l (lamAddr sb i' m' 0 + 24) (by unfold lamAddr; omega) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
            rw [hread, lL i' m' hm' hi']
            have hiff : (i' = s_idx ∧ m' < m) ↔ (i' = s_idx ∧ m' < m + 1) := by omega
            simp [hiff])
        (fun rg hrg => (hg8_keep rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl <;> simp)).trans (lreg rg hrg))
    exact ⟨lst', (r_iter.thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
      plst', h19l, h20l, h21l, h27l, hBl, hDl, hLl, hregl⟩

private theorem sr_lam_done {regions : MemoryRegions} {p k sb s_idx j : Nat} {B : Fin k → Fin k → Int}
    (st m0 : State) (hk : 2 ≤ k ∧ k ≤ 4) (hjs : j < s_idx) (hsk : s_idx < k)
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (q : Int) (hq_bd : |q| < 2 ^ 58) (hDj1_pos : 0 < bD (gramMat B) (j + 1)) (hDj1_le : bD (gramMat B) (j + 1) ≤ 2 ^ 108)
    (hlam_sub_bd : |bLam (gramMat B) s_idx j - q * bD (gramMat B) (j + 1)| < 2 ^ 168)
    (pm0 : m0.pc = BitVec.ofNat 64 (4096 + 4 * 123))
    (hm0_19 : m0.getReg .x19 = BitVec.ofNat 64 s_idx)
    (hm0_20 : m0.getReg .x20 = BitVec.ofNat 64 j)
    (hm0_21 : m0.getReg .x21 = BitVec.ofInt 64 q)
    (hm0_27 : m0.getReg .x27 = BitVec.ofNat 64 sb)
    (h19 : st.getReg .x19 = BitVec.ofNat 64 s_idx)
    (hm0_D : HasD m0 sb k (gramMat B))
    (hm0_L : ∀ i' m', m' < i' → i' ≤ s_idx →
      readI256 m0 (lamAddr sb i' m' 0) =
        if i' = s_idx ∧ m' < j then bLam (gramMat (rowUpdate B ⟨s_idx, hsk⟩ ⟨j, by omega⟩ q)) s_idx m' else bLam (gramMat B) i' m')
    (hm0_reg : ∀ rg : Reg, rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → m0.getReg rg = st.getReg rg) :
    let hjk : j < k := by omega
    let G := gramMat B
    let B' := rowUpdate B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ q
    let G' := gramMat B'
    ∃ q8 : State,
      GuardedRunsLe regions image m0 q8 93 115 ∧
      q8.pc = BitVec.ofNat 64 (4096 + 4 * 36) ∧
      (∀ a, a < 2 ^ 64 → (a < lamAddr sb s_idx j 0 ∨ lamAddr sb s_idx j 0 + 32 ≤ a) → rdW q8 a = rdW m0 a) ∧
      readI256 q8 (lamAddr sb s_idx j 0) = bLam G' s_idx j ∧
      (∀ rg : Reg, rg = .x19 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 → q8.getReg rg = st.getReg rg) ∧
      q8.getReg .x20 = BitVec.ofInt 64 ((j : Int) - 1) := by
  intro hjk G B' G'
  have hsbl : sb + SCRATCH_BYTES < 2 ^ 64 := hsb.hi
  have hsbl' : sb + 640 < 2 ^ 64 := by unfold SCRATCH_BYTES at hsbl; omega
  have hsba := hsb.align
  have hsbb := hsb.sb_eq
  have hq_bv : (BitVec.ofInt 64 q).toInt = q := by
    rw [BitVec.toInt_ofInt]
    have hqb := abs_le.mp hq_bd.le
    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by norm_num
    rw [h264]; unfold Int.bmod
    simp only [show ((18446744073709551616 : Nat) + 1) / 2 = 9223372036854775808 by decide]
    split <;> omega
  have hli : lamIdx s_idx j < 6 := lamIdx_lt_6 s_idx j hjs (by omega)
  -- `sr_lam_done` (`123..162`): `LAM[s_idx][j] -= q * D[j+1]`
  obtain ⟨n1, r_sx2, pn1, hmn1, hn1_a, hrn1⟩ :=
    run_sext64_a (regions := regions) (s := m0) (idx := 123) (rs := .x21) (by decide) pm0 (by decide)
      dec_123 dec_124 dec_125 dec_126
  have hn1_q : toI256 (n1.getReg .x10) (n1.getReg .x11) (n1.getReg .x12) (n1.getReg .x13) = q := by
    rw [hn1_a, hm0_21, hq_bv]
  let n2 := execInstrBr n1 (.ADDI .x5 .x20 1)
  let n3 := execInstrBr n2 (.SLLI .x5 .x5 5)
  let n4 := execInstrBr n3 (.ADD .x5 .x27 .x5)
  let n5 := execInstrBr n4 (.LD .x14 .x5 128)
  let n6 := execInstrBr n5 (.LD .x15 .x5 136)
  let n7 := execInstrBr n6 (.LD .x16 .x5 144)
  let n8 := execInstrBr n7 (.LD .x17 .x5 152)
  have pn2 : n2.pc = _ := pc_addi.trans (b_pc_adv n1 127 pn1); have pn3 : n3.pc = _ := pc_slli.trans (b_pc_adv n2 128 pn2); have pn4 : n4.pc = _ := pc_add.trans (b_pc_adv n3 129 pn3)
  have pn5 : n5.pc = _ := pc_ld.trans (b_pc_adv n4 130 pn4); have pn6 : n6.pc = _ := pc_ld.trans (b_pc_adv n5 131 pn5); have pn7 : n7.pc = _ := pc_ld.trans (b_pc_adv n6 132 pn6); have pn8 : n8.pc = _ := pc_ld.trans (b_pc_adv n7 133 pn7)
  have hn4_5 : n4.getReg .x5 = BitVec.ofNat 64 (sb + 32 * (j + 1)) := by
    have h20n : n1.getReg .x20 = BitVec.ofNat 64 j := (hrn1 .x20 (by decide) (by decide) (by decide) (by decide)).trans hm0_20
    have h27n : n1.getReg .x27 = BitVec.ofNat 64 sb := (hrn1 .x27 (by decide) (by decide) (by decide) (by decide)).trans hm0_27
    have hn2_5 : n2.getReg .x5 = BitVec.ofNat 64 (j + 1) := by
      rw [gr_addi_eq (by decide), h20n, bv64_sext_1_l]; exact (BitVec.ofNat_add j 1).symm
    have hn3_5 : n3.getReg .x5 = BitVec.ofNat 64 ((j + 1) * 32) := by
      rw [gr_slli_eq (by decide), hn2_5]; change BitVec.ofNat 64 (j + 1) <<< 5 = _
      rw [bv64_slli (j + 1) 5 (by decide)]; rfl
    rw [gr_add_eq (by decide), (gr_slli_ne (by decide)).trans ((gr_addi_ne (by decide)).trans h27n), hn3_5, bv64_add_nat]
    congr 1; omega
  have hn130 : n4.getReg .x5 + signExtend12 128 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 128) := by
    rw [hn4_5, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_off _ 128 (by omega) (by decide)]
  have hn131 : n5.getReg .x5 + signExtend12 136 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 136) := by
    rw [(gr_ld_ne (by decide)).trans hn4_5, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_off _ 136 (by omega) (by decide)]
  have hn132 : n6.getReg .x5 + signExtend12 144 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 144) := by
    rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hn4_5), show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_off _ 144 (by omega) (by decide)]
  have hn133 : n7.getReg .x5 + signExtend12 152 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 152) := by
    rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hn4_5)), show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_off _ 152 (by omega) (by decide)]
  have r_ldD2 := ((((((b_pure (regions := regions) n1 127 _ (by decide) pn1 dec_127).thenDo
    (b_pure (regions := regions) n2 128 _ (by decide) pn2 dec_128)).thenDo
    (b_pure (regions := regions) n3 129 _ (by decide) pn3 dec_129)).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pn4 dec_130 hn130 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 128 = scratchBase p k + (128 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pn5 dec_131 hn131 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 136 = scratchBase p k + (136 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pn6 dec_132 hn132 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 144 = scratchBase p k + (144 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pn7 dec_133 hn133 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 152 = scratchBase p k + (152 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))
  -- 134: jal ra, mul256
  let n9 := execInstrBr n8 (.JAL .x1 2088)
  have pn9 : n9.pc = BitVec.ofNat 64 (4096 + 4 * 656) := by
    have hn8pc : n8.pc = BitVec.ofNat 64 (4096 + 4 * 134) := pn8
    rw [pc_jal, hn8pc, show signExtend21 (2088 : BitVec 21) = BitVec.ofNat 64 2088 by decide, ← BitVec.ofNat_add]
  have hrn9 : n9.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 135) := by
    rw [gr_jal_eq (by decide)]; exact b_pc_adv n8 134 pn8
  obtain ⟨n10, r_mul2, pn10, hmn10, hn10_u, hrn10⟩ := run_mul256 (regions := regions) n9 pn9
  have pn10' : n10.pc = BitVec.ofNat 64 (4096 + 4 * 135) := by rw [pn10, hrn9]; exact even_pc_mask (by omega) (by omega)
  have hmem_n4 : n4.mem = m0.mem := mem_add.trans (mem_slli.trans (mem_addi.trans hmn1))
  have hmem_n10 : n10.mem = m0.mem :=
    hmn10.trans (mem_jal.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_n4)))))
  have hn9_a : toI256 (n9.getReg .x10) (n9.getReg .x11) (n9.getReg .x12) (n9.getReg .x13) = q := by
    have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → n9.getReg r = n1.getReg r := fun r hr => by
      have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (gr_jal_ne h1).trans ((gr_ld_ne h17).trans ((gr_ld_ne h16).trans ((gr_ld_ne h15).trans ((gr_ld_ne h14).trans
        ((gr_add_ne h5).trans ((gr_slli_ne h5).trans (gr_addi_ne h5)))))))
    rw [hkeep .x10 (by simp), hkeep .x11 (by simp), hkeep .x12 (by simp), hkeep .x13 (by simp)]; exact hn1_q
  have hn9_b : toI256 (n9.getReg .x14) (n9.getReg .x15) (n9.getReg .x16) (n9.getReg .x17) = bD G (j + 1) := by
    have hv14 : n9.getReg .x14 = rdW m0 (dAddr sb (j + 1) 0) := by
      rw [(gr_jal_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_ld_ne (by decide)))),
        b_ld_val n4 .x14 .x5 128 (sb + 32 * (j + 1) + 128) hn130 (by decide), rdW_mem_eq hmem_n4]
      exact congrArg (rdW m0) (by unfold dAddr; omega)
    have hv15 : n9.getReg .x15 = rdW m0 (dAddr sb (j + 1) 0 + 8) := by
      rw [(gr_jal_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_ld_ne (by decide))),
        b_ld_val n5 .x15 .x5 136 (sb + 32 * (j + 1) + 136) hn131 (by decide), rdW_mem_eq (mem_ld.trans hmem_n4)]
      exact congrArg (rdW m0) (by unfold dAddr; omega)
    have hv16 : n9.getReg .x16 = rdW m0 (dAddr sb (j + 1) 0 + 16) := by
      rw [(gr_jal_ne (by decide)).trans (gr_ld_ne (by decide)),
        b_ld_val n6 .x16 .x5 144 (sb + 32 * (j + 1) + 144) hn132 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans hmem_n4))]
      exact congrArg (rdW m0) (by unfold dAddr; omega)
    have hv17 : n9.getReg .x17 = rdW m0 (dAddr sb (j + 1) 0 + 24) := by
      rw [gr_jal_ne (by decide),
        b_ld_val n7 .x17 .x5 152 (sb + 32 * (j + 1) + 152) hn133 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_n4)))]
      exact congrArg (rdW m0) (by unfold dAddr; omega)
    rw [hv14, hv15, hv16, hv17]; exact hm0_D (j + 1) (by omega)
  have hqD_bd : |q * bD G (j + 1)| < 2 ^ 166 := by
    rw [abs_mul, abs_of_pos hDj1_pos]
    calc |q| * bD G (j + 1) < 2 ^ 58 * 2 ^ 108 := by nlinarith
      _ = 2 ^ 166 := by norm_num
  have hn10_prod : toI256 (n10.getReg .x10) (n10.getReg .x11) (n10.getReg .x12) (n10.getReg .x13) = q * bD G (j + 1) :=
    (toI256_mul_of_bounds hn10_u (by rw [hn9_a, hn9_b]; unfold HALF256; exact lt_of_lt_of_le hqD_bd (by norm_num))).trans (by rw [hn9_a, hn9_b])
  have hn10_reg : ∀ r : Reg, r = .x19 ∨ r = .x20 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
      n10.getReg r = m0.getReg r := fun r hr => by
    have h1 : .x1 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h14 : .x14 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h15 : .x15 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h16 : .x16 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h17 : .x17 ≠ r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hrn10 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    exact (gr_jal_ne h1).trans ((gr_ld_ne h17).trans ((gr_ld_ne h16).trans ((gr_ld_ne h15).trans ((gr_ld_ne h14).trans
      ((gr_add_ne h5).trans ((gr_slli_ne h5).trans ((gr_addi_ne h5).trans
      (hrn1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)))))))))
  -- 135..140: t5 := sb + 32 * lamIdx s_idx j
  obtain ⟨q0, r_p3, pq0, hmq0, hq0_30, hrq0⟩ :=
    run_lam_ptr (regions := regions) (s := n10) (idx := 135) (row := s_idx) (col := j) (sb := sb)
      (rd := .x30) (rrow := .x19) (rcol := .x20) (by decide) pn10' (by omega) hjs
      ((hn10_reg .x19 (by simp)).trans hm0_19) ((hn10_reg .x20 (by simp)).trans hm0_20) ((hn10_reg .x27 (by simp)).trans hm0_27) (by decide)
      dec_135 dec_136 dec_137 dec_138 dec_139 dec_140
  -- 141..144: load LAM[s_idx][j] into t0,t1,t2,t3
  let q1 := execInstrBr q0 (.LD .x5 .x30 288)
  let q2 := execInstrBr q1 (.LD .x6 .x30 296)
  let q3 := execInstrBr q2 (.LD .x7 .x30 304)
  let q4 := execInstrBr q3 (.LD .x28 .x30 312)
  have pq1 : q1.pc = _ := pc_ld.trans (b_pc_adv q0 141 pq0); have pq2 : q2.pc = _ := pc_ld.trans (b_pc_adv q1 142 pq1); have pq3 : q3.pc = _ := pc_ld.trans (b_pc_adv q2 143 pq2); have pq4 : q4.pc = _ := pc_ld.trans (b_pc_adv q3 144 pq3)
  have hq141 : q0.getReg .x30 + signExtend12 288 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx j + 288) := by
    rw [hq0_30, show (288 : BitVec 12) = BitVec.ofNat 12 288 from rfl, bv64_add_off _ 288 (by omega) (by decide)]
  have hq142 : q1.getReg .x30 + signExtend12 296 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx j + 296) := by
    rw [(gr_ld_ne (by decide)).trans hq0_30, show (296 : BitVec 12) = BitVec.ofNat 12 296 from rfl, bv64_add_off _ 296 (by omega) (by decide)]
  have hq143 : q2.getReg .x30 + signExtend12 304 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx j + 304) := by
    rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hq0_30), show (304 : BitVec 12) = BitVec.ofNat 12 304 from rfl, bv64_add_off _ 304 (by omega) (by decide)]
  have hq144 : q3.getReg .x30 + signExtend12 312 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx j + 312) := by
    rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans hq0_30)), show (312 : BitVec 12) = BitVec.ofNat 12 312 from rfl, bv64_add_off _ 312 (by omega) (by decide)]
  have r_ldsj := (((GuardedRuns.step_ld (regions := regions) (by decide) pq0 dec_141 hq141 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * lamIdx s_idx j + 288 = scratchBase p k + (288 + 32 * lamIdx s_idx j) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pq1 dec_142 hq142 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * lamIdx s_idx j + 296 = scratchBase p k + (296 + 32 * lamIdx s_idx j) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pq2 dec_143 hq143 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * lamIdx s_idx j + 304 = scratchBase p k + (304 + 32 * lamIdx s_idx j) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) pq3 dec_144 hq144 (by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega) (by omega)
      (by rw [hsbb, show scratchBase p k + 32 * lamIdx s_idx j + 312 = scratchBase p k + (312 + 32 * lamIdx s_idx j) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))
  have hmem_q0 : q0.mem = m0.mem := hmq0.trans hmem_n10
  have hq4_t : toI256 (q4.getReg .x5) (q4.getReg .x6) (q4.getReg .x7) (q4.getReg .x28) = bLam G s_idx j := by
    have hv5 : q4.getReg .x5 = rdW m0 (lamAddr sb s_idx j 0) := by
      rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_ld_ne (by decide))),
        b_ld_val q0 .x5 .x30 288 (sb + 32 * lamIdx s_idx j + 288) hq141 (by decide), rdW_mem_eq hmem_q0]
      exact congrArg (rdW m0) (by unfold lamAddr; omega)
    have hv6 : q4.getReg .x6 = rdW m0 (lamAddr sb s_idx j 0 + 8) := by
      rw [(gr_ld_ne (by decide)).trans (gr_ld_ne (by decide)),
        b_ld_val q1 .x6 .x30 296 (sb + 32 * lamIdx s_idx j + 296) hq142 (by decide), rdW_mem_eq (mem_ld.trans hmem_q0)]
      exact congrArg (rdW m0) (by unfold lamAddr; omega)
    have hv7 : q4.getReg .x7 = rdW m0 (lamAddr sb s_idx j 0 + 16) := by
      rw [gr_ld_ne (by decide),
        b_ld_val q2 .x7 .x30 304 (sb + 32 * lamIdx s_idx j + 304) hq143 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans hmem_q0))]
      exact congrArg (rdW m0) (by unfold lamAddr; omega)
    have hv28 : q4.getReg .x28 = rdW m0 (lamAddr sb s_idx j 0 + 24) := by
      rw [b_ld_val q3 .x28 .x30 312 (sb + 32 * lamIdx s_idx j + 312) hq144 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_q0)))]
      exact congrArg (rdW m0) (by unfold lamAddr; omega)
    rw [hv5, hv6, hv7, hv28]
    have hls := hm0_L s_idx j hjs le_rfl
    rw [if_neg (by omega)] at hls
    exact hls
  have hq4_a : toI256 (q4.getReg .x10) (q4.getReg .x11) (q4.getReg .x12) (q4.getReg .x13) = q * bD G (j + 1) := by
    have hkeep : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 → q4.getReg r = n10.getReg r := fun r hr => by
      have h5 : .x5 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h6 : .x6 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h7 : .x7 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      have h28 : .x28 ≠ r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (gr_ld_ne h28).trans ((gr_ld_ne h7).trans ((gr_ld_ne h6).trans ((gr_ld_ne h5).trans
        (hrq0 r (by rcases hr with rfl|rfl|rfl|rfl <;> decide)))))
    rw [hkeep .x10 (by simp), hkeep .x11 (by simp), hkeep .x12 (by simp), hkeep .x13 (by simp)]; exact hn10_prod
  -- 145..158: sub256
  have hsub_bd2 := abs_le.mp hlam_sub_bd.le
  have hlo_sub2 : -(HALF256 : Int) ≤ toI256 (q4.getReg .x5) (q4.getReg .x6) (q4.getReg .x7) (q4.getReg .x28) -
      toI256 (q4.getReg .x10) (q4.getReg .x11) (q4.getReg .x12) (q4.getReg .x13) := by
    rw [hq4_t, hq4_a]; change -(HALF256 : Int) ≤ bLam (gramMat B) s_idx j - q * bD (gramMat B) (j + 1)
    have hcap : (2 : Int) ^ 168 < HALF256 := by unfold HALF256; norm_num
    linarith
  have hhi_sub2 : toI256 (q4.getReg .x5) (q4.getReg .x6) (q4.getReg .x7) (q4.getReg .x28) -
      toI256 (q4.getReg .x10) (q4.getReg .x11) (q4.getReg .x12) (q4.getReg .x13) < HALF256 := by
    rw [hq4_t, hq4_a]; change bLam (gramMat B) s_idx j - q * bD (gramMat B) (j + 1) < HALF256
    have hcap : (2 : Int) ^ 168 < HALF256 := by unfold HALF256; norm_num
    linarith
  obtain ⟨q5, r_sub2, pq5, hmq5, hq5_diff, hrq5⟩ :=
    run_sub256_lam (regions := regions) (s := q4) (idx := 145) (by decide) pq4 hlo_sub2 hhi_sub2
      dec_145 dec_146 dec_147 dec_148 dec_149 dec_150 dec_151 dec_152 dec_153 dec_154 dec_155 dec_156 dec_157 dec_158
  -- 159..162: store updated LAM[s_idx][j]
  have hq5_30 : q5.getReg .x30 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx j) :=
    (hrq5 .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hq0_30
  obtain ⟨q6, r_sd2, pq6, hrq6, hmq6⟩ :=
    run_sd256 hsb hperm (idx := 159) (rs1 := .x30) (r0 := .x5) (r1 := .x6) (r2 := .x7) (r3 := .x28)
      (base := 288) (soff := 32 * lamIdx s_idx j) (by decide) pq5 hq5_30 rfl rfl rfl rfl
      (by unfold SCRATCH_BYTES; omega) (by omega) (by decide) (by decide) dec_159 dec_160 dec_161 dec_162
  -- 163..164: s4 := s4 - 1; jal zero, sr_loop
  let q7 := execInstrBr q6 (.ADDI .x20 .x20 4095)
  let q8 := execInstrBr q7 (.JAL .x0 2096640)
  have pq7 : q7.pc = _ := pc_addi.trans (b_pc_adv q6 163 pq6)
  have pq8 : q8.pc = BitVec.ofNat 64 (4096 + 4 * 36) := by
    have hq7pc : q7.pc = BitVec.ofNat 64 (4096 + 4 * 164) := pq7
    rw [pc_jal, hq7pc, show signExtend21 (2096640 : BitVec 21) = BitVec.ofInt 64 (-512) by decide]; decide
  have r_nextj := (b_pure (regions := regions) q6 163 _ (by decide) pq6 dec_163).thenDo
    (b_pure (regions := regions) q7 164 _ (by decide) pq7 dec_164)
  have hmem_q8 : q8.mem = q6.mem := mem_jal.trans mem_addi
  have hmem_q4 : q4.mem = m0.mem :=
    mem_ld.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans (hmq0.trans hmem_n10))))
  have hq8_mem : ∀ a, a < 2 ^ 64 →
      (a < lamAddr sb s_idx j 0 ∨ lamAddr sb s_idx j 0 + 32 ≤ a) → rdW q8 a = rdW m0 a := fun a ha ho => by
    have h := hmq6 a ha; unfold lamAddr at ho
    simp only [show a ≠ sb + 32 * lamIdx s_idx j + 288 by omega,
      show a ≠ sb + 32 * lamIdx s_idx j + 296 by omega,
      show a ≠ sb + 32 * lamIdx s_idx j + 304 by omega,
      show a ≠ sb + 32 * lamIdx s_idx j + 312 by omega, ite_false] at h
    rw [rdW_mem_eq hmem_q8 a, h, rdW_mem_eq (hmq5.trans hmem_q4) a]
  have hq8_lam_j : readI256 q8 (lamAddr sb s_idx j 0) = bLam G' s_idx j := by
    have ha0 : lamAddr sb s_idx j 0 = sb + 32 * lamIdx s_idx j + 288 := by unfold lamAddr; omega
    have h0 := hmq6 (sb + 32 * lamIdx s_idx j + 288) (by omega)
    have h1 := hmq6 (sb + 32 * lamIdx s_idx j + 296) (by omega)
    have h2 := hmq6 (sb + 32 * lamIdx s_idx j + 304) (by omega)
    have h3 := hmq6 (sb + 32 * lamIdx s_idx j + 312) (by omega)
    have e0' : rdW q8 (lamAddr sb s_idx j 0) = q5.getReg .x5 := by
      rw [rdW_mem_eq hmem_q8, ha0, h0, if_pos rfl]
    have e1' : rdW q8 (lamAddr sb s_idx j 0 + 8) = q5.getReg .x6 := by
      rw [rdW_mem_eq hmem_q8, show lamAddr sb s_idx j 0 + 8 = sb + 32 * lamIdx s_idx j + 296 by omega, h1,
        if_neg (by omega), if_pos (by omega)]
    have e2' : rdW q8 (lamAddr sb s_idx j 0 + 16) = q5.getReg .x7 := by
      rw [rdW_mem_eq hmem_q8, show lamAddr sb s_idx j 0 + 16 = sb + 32 * lamIdx s_idx j + 304 by omega, h2,
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have e3' : rdW q8 (lamAddr sb s_idx j 0 + 24) = q5.getReg .x28 := by
      rw [rdW_mem_eq hmem_q8, show lamAddr sb s_idx j 0 + 24 = sb + 32 * lamIdx s_idx j + 312 by omega, h3,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [readI256, e0', e1', e2', e3', hq5_diff, hq4_t, hq4_a]
    have hupd := rowUpdate_bLam_eq B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ hjs q j le_rfl hk.2
    simpa [B', G', G] using hupd.symm
  have hq8_keep : ∀ rg : Reg, rg = .x19 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 →
      q8.getReg rg = st.getReg rg := fun rg hrg => by
    have h0 : .x0 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h20 : .x20 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h5 : .x5 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h6 : .x6 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h7 : .x7 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h28 : .x28 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have : q8.getReg rg = m0.getReg rg :=
      (gr_jal_ne h0).trans ((gr_addi_ne h20).trans ((hrq6 rg).trans
        ((hrq5 rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((gr_ld_ne h28).trans ((gr_ld_ne h7).trans ((gr_ld_ne h6).trans ((gr_ld_ne h5).trans
          ((hrq0 rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          (hn10_reg rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp))))))))))
    rw [this]
    rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hm0_19.trans h19.symm
    · exact hm0_reg .x23 (by simp)
    · exact hm0_reg .x24 (by simp)
    · exact hm0_reg .x25 (by simp)
    · exact hm0_reg .x26 (by simp)
    · exact hm0_reg .x27 (by simp)
  have hq8_20 : q8.getReg .x20 = BitVec.ofInt 64 ((j : Int) - 1) := by
    have hq4_20 : q4.getReg .x20 = BitVec.ofNat 64 j :=
      (gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans
        ((hrq0 .x20 (by decide)).trans ((hn10_reg .x20 (by simp)).trans hm0_20)))))
    rw [gr_jal_ne (by decide), gr_addi_eq (by decide), hrq6 .x20,
      hrq5 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hq4_20, bv64_sext_4095_l]
    exact (show ∀ x : Nat, x < 4 → BitVec.ofNat 64 x + BitVec.ofInt 64 (-1) = BitVec.ofInt 64 ((x : Int) - 1) from
      fun x hx => by interval_cases x <;> decide) j (by omega)
  have r_sd_all := (((((((GuardedRunsLe.of_exact r_sx2).thenDo (GuardedRunsLe.of_exact r_ldD2)).thenDo
    (GuardedRunsLe.of_exact (b_pure (regions := regions) n8 134 _ (by decide) pn8 dec_134))).thenDo
    (GuardedRunsLe.of_exact r_mul2)).thenDo (GuardedRunsLe.of_exact r_p3)).thenDo
    (GuardedRunsLe.of_exact r_ldsj)).thenDo (GuardedRunsLe.of_exact r_sub2)).thenDo
    ((GuardedRunsLe.of_exact r_sd2).thenDo (GuardedRunsLe.of_exact r_nextj))
  exact ⟨q8, r_sd_all.mono (by omega) (by simp only [instructionCycles]; omega), pq8, hq8_mem, hq8_lam_j, hq8_keep, hq8_20⟩

theorem run_sr_loop {regions : MemoryRegions} {p k sb s_idx : Nat} {B0 : Fin k → Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4)
    (hs1 : 1 ≤ s_idx) (hsk : s_idx < k) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 36))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 s_idx)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (s_idx - 1))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hB0 : HasB s k B0) (hD0 : HasD s sb k (gramMat B0)) (hL0 : HasLam s sb k (gramMat B0))
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hgs0 : ∀ l < k, gsNorm (gramMat B0) l ≤ (2 ^ 36 : ℚ))
    (hdiag0 : gramMat B0 ⟨s_idx, hsk⟩ ⟨s_idx, hsk⟩ ≤ 2 ^ 37)
    (hred0 : ∀ i m : Nat, m < i → i < s_idx → |2 * bLam (gramMat B0) i m| ≤ bD (gramMat B0) (m + 1))
    (hlov0 : ∀ u : Nat, 1 ≤ u → u < s_idx →
      3 * bD (gramMat B0) u ^ 2 ≤ 4 * (bD (gramMat B0) (u + 1) * bD (gramMat B0) (u - 1) + bLam (gramMat B0) u (u - 1) ^ 2))
    (hdiag_lt : ∀ i : Fin k, i.val ≠ s_idx → gramMat B0 i i ≤ 2 ^ 37) :
    ∃ (B : Fin k → Fin k → Int) (s' : State),
      GuardedRunsLe regions image s s' 42500 42500 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 165) ∧
      s'.getReg .x19 = BitVec.ofNat 64 s_idx ∧
      s'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
      s'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      s'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
      s'.getReg .x26 = BitVec.ofNat 64 k ∧
      s'.getReg .x27 = BitVec.ofNat 64 sb ∧
      HasB s' k B ∧ HasD s' sb k (gramMat B) ∧ HasLamUpTo s' sb s_idx (gramMat B) ∧
      SameRowLat B0 B ∧ (Matrix.of B).det ^ 2 = (Matrix.of B0).det ^ 2 ∧
      lllPot B = lllPot B0 ∧
      (∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ)) ∧
      (∀ i : Fin k, gramMat B i i ≤ 2 ^ 37) ∧
      (∀ i m : Nat, m < i → i ≤ s_idx → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1)) ∧
      (∀ u : Nat, 1 ≤ u → u < s_idx →
        3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2)) := by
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
  -- Downward induction on `rem = j + 1` (`j` runs `s_idx - 1 .. 0`, then exits at `s4 = -1`).
  have hloop : ∀ (rem : Nat) (B : Fin k → Fin k → Int) (st : State),
      rem ≤ s_idx →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 36) →
      st.getReg .x19 = BitVec.ofNat 64 s_idx →
      st.getReg .x20 = BitVec.ofInt 64 ((rem : Int) - 1) →
      st.getReg .x23 = BitVec.ofNat 64 (8 * k) → st.getReg .x24 = BitVec.ofNat 64 BBase →
      st.getReg .x25 = BitVec.ofNat 64 (outBase p k) → st.getReg .x26 = BitVec.ofNat 64 k →
      st.getReg .x27 = BitVec.ofNat 64 sb →
      HasB st k B → HasD st sb k (gramMat B) → HasLamUpTo st sb s_idx (gramMat B) →
      SameRowLat B0 B → (Matrix.of B).det ^ 2 = (Matrix.of B0).det ^ 2 →
      lllPot B = lllPot B0 →
      (∀ l < k, gsNorm (gramMat B) l ≤ (2 ^ 36 : ℚ)) →
      (∀ i : Fin k, i.val ≠ s_idx → gramMat B i i ≤ 2 ^ 37) →
      gramMat B ⟨s_idx, hsk⟩ ⟨s_idx, hsk⟩ ≤ 2 ^ (37 + 5 * (s_idx - rem)) →
      (∀ i m : Nat, m < i → i < s_idx → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1)) →
      (∀ m : Nat, rem ≤ m → m < s_idx → |2 * bLam (gramMat B) s_idx m| ≤ bD (gramMat B) (m + 1)) →
      (∀ u : Nat, 1 ≤ u → u < s_idx →
        3 * bD (gramMat B) u ^ 2 ≤ 4 * (bD (gramMat B) (u + 1) * bD (gramMat B) (u - 1) + bLam (gramMat B) u (u - 1) ^ 2)) →
      ∃ (B' : Fin k → Fin k → Int) (st' : State),
        GuardedRunsLe regions image st st' (rem * 14100 + 1) (rem * 14100 + 1) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 165) ∧
        st'.getReg .x19 = BitVec.ofNat 64 s_idx ∧
        st'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧ st'.getReg .x24 = BitVec.ofNat 64 BBase ∧
        st'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧ st'.getReg .x26 = BitVec.ofNat 64 k ∧
        st'.getReg .x27 = BitVec.ofNat 64 sb ∧
        HasB st' k B' ∧ HasD st' sb k (gramMat B') ∧ HasLamUpTo st' sb s_idx (gramMat B') ∧
        SameRowLat B0 B' ∧ (Matrix.of B').det ^ 2 = (Matrix.of B0).det ^ 2 ∧
        lllPot B' = lllPot B0 ∧
        (∀ l < k, gsNorm (gramMat B') l ≤ (2 ^ 36 : ℚ)) ∧
        (∀ i : Fin k, gramMat B' i i ≤ 2 ^ 37) ∧
        (∀ i m : Nat, m < i → i ≤ s_idx → |2 * bLam (gramMat B') i m| ≤ bD (gramMat B') (m + 1)) ∧
        (∀ u : Nat, 1 ≤ u → u < s_idx →
          3 * bD (gramMat B') u ^ 2 ≤ 4 * (bD (gramMat B') (u + 1) * bD (gramMat B') (u - 1) + bLam (gramMat B') u (u - 1) ^ 2)) := by
    intro rem
    induction rem with
    | zero =>
      intro B st _ hpc' h19 h20 h23 h24 h25 h26 h27 hB' hD' hL' hlat hdet_eq hpot hgs hdl _ hred_lt hred_s hlov
      let st1 := execInstrBr st (.BLT .x20 .x0 516)
      have hslt : (st.getReg .x20).slt (st.getReg .x0) = true := by
        rw [h20, show st.getReg .x0 = 0#64 by simp [MachineState.getReg]]; decide
      have hp1 : st1.pc = BitVec.ofNat 64 (4096 + 4 * 165) := by
        dsimp [st1, execInstrBr]; rw [hslt, hpc', show signExtend13 (516#13) = BitVec.ofNat 64 516 by decide, ← BitVec.ofNat_add, if_pos rfl]; rfl
      have hdetB : (Matrix.of B).det ≠ 0 := fun hz => by rw [hz] at hdet_eq; norm_num at hdet_eq; exact hdet0 (sq_eq_zero_iff.mp hdet_eq.symm)
      have hdiag_all : ∀ i : Fin k, gramMat B i i ≤ 2 ^ 37 := fun i => by
        by_cases heq : i.val = s_idx
        · have : i = ⟨s_idx, hsk⟩ := Fin.ext heq; subst this
          exact sr_done_diag_le_2p37 B hdetB hk hsk hgs (fun m hm => hred_s m (by omega) hm)
        · exact hdl i heq
      have hred_all : ∀ i m : Nat, m < i → i ≤ s_idx → |2 * bLam (gramMat B) i m| ≤ bD (gramMat B) (m + 1) := by
        intro i m hmi his; by_cases heq : i = s_idx
        · subst heq; exact hred_s m (by omega) hmi
        · exact hred_lt i m hmi (by omega)
      have hst1_B : HasB st1 k B := hB'.of_eq fun a _ _ => rdW_mem_eq mem_blt a
      have hst1_D : HasD st1 sb k (gramMat B) := hD'.of_eq hk.2 fun a _ _ => rdW_mem_eq mem_blt a
      have hst1_L : HasLamUpTo st1 sb s_idx (gramMat B) := hL'.of_eq hsk hk.2 fun a _ _ => rdW_mem_eq mem_blt a
      exact ⟨B, st1, (GuardedRunsLe.of_exact (b_pure (regions := regions) st 36 _ (by decide) hpc' dec_36)).mono
        (by omega) (by simp [instructionCycles]), hp1,
        gr_blt.trans h19, gr_blt.trans h23, gr_blt.trans h24, gr_blt.trans h25, gr_blt.trans h26, gr_blt.trans h27,
        hst1_B, hst1_D, hst1_L,
        hlat, hdet_eq, hpot, hgs, hdiag_all, hred_all, hlov⟩
    | succ j ih =>
      intro B st hrem hpc' h19 h20 h23 h24 h25 h26 h27 hB' hD' hL' hlat hdet_eq hpot hgs hdl hGs hred_lt hred_s hlov
      let G := gramMat B
      have hjs : j < s_idx := by omega
      have hjk : j < k := by omega
      have hdetB : (Matrix.of B).det ≠ 0 := fun hz => by rw [hz] at hdet_eq; norm_num at hdet_eq; exact hdet0 (sq_eq_zero_iff.mp hdet_eq.symm)
      have h20_n : st.getReg .x20 = BitVec.ofNat 64 j := by
        rw [h20]; apply BitVec.eq_of_toNat_eq; simp
      have hGs' : G ⟨s_idx, hsk⟩ ⟨s_idx, hsk⟩ ≤ 2 ^ (37 + 5 * (s_idx - 1 - j)) := by
        simpa [show s_idx - (j + 1) = s_idx - 1 - j by omega] using hGs
      have hbd := sr_step_bounds B hdetB hk hjs hsk hgs hred_lt hlov hGs'
      obtain ⟨hlam_bd, hDj1_pos, hDj1_le, hq_bd, hBs_bd, hBj_bd, hqBj_bd, hm_bds, hlam_sub_bd, hG'_le⟩ := hbd
      set q := roundSym (bLam G s_idx j) (bD G (j + 1))
      -- 36: BLT s4 x0 516 (not taken)
      let a0 := execInstrBr st (.BLT .x20 .x0 516)
      have hslt : (st.getReg .x20).slt (st.getReg .x0) = false := by
        rw [h20_n, show st.getReg .x0 = 0#64 by simp [MachineState.getReg]]
        have hj4 : j < 4 := by omega
        interval_cases j <;> decide
      have pa0 : a0.pc = BitVec.ofNat 64 (4096 + 4 * 37) := by
        dsimp [a0, execInstrBr]; rw [hslt]; simp only [Bool.false_eq_true, ↓reduceIte]; exact b_pc_adv st 36 hpc'
      -- 37..42: t0 := sb + 32 * lamIdx s_idx j
      let a1 := execInstrBr a0 (.ADDI .x5 .x19 4095)
      let a2 := execInstrBr a1 (.MUL .x5 .x19 .x5)
      let a3 := execInstrBr a2 (.SRLI .x5 .x5 1)
      let a4 := execInstrBr a3 (.ADD .x5 .x5 .x20)
      let a5 := execInstrBr a4 (.SLLI .x5 .x5 5)
      let a6 := execInstrBr a5 (.ADD .x5 .x27 .x5)
      have pa1 : a1.pc = _ := pc_addi.trans (b_pc_adv a0 37 pa0); have pa2 : a2.pc = _ := pc_mul.trans (b_pc_adv a1 38 pa1); have pa3 : a3.pc = _ := pc_srli.trans (b_pc_adv a2 39 pa2)
      have pa4 : a4.pc = _ := pc_add.trans (b_pc_adv a3 40 pa3); have pa5 : a5.pc = _ := pc_slli.trans (b_pc_adv a4 41 pa4); have pa6 : a6.pc = _ := pc_add.trans (b_pc_adv a5 42 pa5)
      have ha0_19 : a0.getReg .x19 = BitVec.ofNat 64 s_idx := gr_blt.trans h19
      have ha0_20 : a0.getReg .x20 = BitVec.ofNat 64 j := gr_blt.trans h20_n
      have ha0_27 : a0.getReg .x27 = BitVec.ofNat 64 sb := gr_blt.trans h27
      have ha6_5 : a6.getReg .x5 = BitVec.ofNat 64 (sb + 32 * lamIdx s_idx j) := by
        have h1 : a1.getReg .x5 = BitVec.ofNat 64 s_idx + signExtend12 4095 := by rw [gr_addi_eq (by decide), ha0_19]
        have h2 : a2.getReg .x5 = BitVec.ofNat 64 s_idx * (BitVec.ofNat 64 s_idx + signExtend12 4095) := by
          rw [gr_mul_eq (by decide), gr_addi_ne (by decide), ha0_19, h1]
        have h3 : a3.getReg .x5 = (BitVec.ofNat 64 s_idx * (BitVec.ofNat 64 s_idx + signExtend12 4095)) >>> 1 := by
          rw [gr_srli_eq (by decide), h2, show (1 : BitVec 6).toNat = 1 by decide]
        have h4 : a4.getReg .x5 = (BitVec.ofNat 64 s_idx * (BitVec.ofNat 64 s_idx + signExtend12 4095)) >>> 1 + BitVec.ofNat 64 j := by
          rw [gr_add_eq (by decide), h3, (gr_srli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ha0_20))]
        have h5 : a5.getReg .x5 = ((BitVec.ofNat 64 s_idx * (BitVec.ofNat 64 s_idx + signExtend12 4095)) >>> 1 + BitVec.ofNat 64 j) <<< 5 := by
          rw [gr_slli_eq (by decide), h4, show (5 : BitVec 6).toNat = 5 by decide]
        have h5_27 : a5.getReg .x27 = BitVec.ofNat 64 sb :=
          (gr_slli_ne (by decide)).trans ((gr_add_ne (by decide)).trans ((gr_srli_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ha0_27))))
        rw [gr_add_eq (by decide), h5_27, h5, bv64_lam_off s_idx j hjs (by omega), bv64_add_nat]
      have ha6_mem : a6.mem = st.mem :=
        mem_add.trans (mem_slli.trans (mem_add.trans (mem_srli.trans (mem_mul.trans (mem_addi.trans mem_blt)))))
      have ha6_keep : ∀ r : Reg, r ≠ .x5 → a6.getReg r = st.getReg r := fun r hr =>
        (gr_add_ne (Ne.symm hr)).trans ((gr_slli_ne (Ne.symm hr)).trans ((gr_add_ne (Ne.symm hr)).trans
          ((gr_srli_ne (Ne.symm hr)).trans ((gr_mul_ne (Ne.symm hr)).trans ((gr_addi_ne (Ne.symm hr)).trans gr_blt)))))
      have hli_lt : lamIdx s_idx j < 6 := by
        have hs4 : s_idx < 4 := by omega
        have hj4 : j < 4 := by omega
        unfold lamIdx; interval_cases s_idx <;> interval_cases j <;> decide
      -- 43..46: load LAM[s_idx][j] into a0..a3
      obtain ⟨a7, rld1, pa7, hm7, ha7_10, ha7_11, ha7_12, ha7_13, hr7⟩ :=
        run_ld256_a hsb hperm (idx := 43) (rs1 := .x5) (base := 288) (soff := 32 * lamIdx s_idx j)
          (by decide) pa6 ha6_5 (by unfold SCRATCH_BYTES; omega) (by omega) (by decide)
          rfl rfl rfl rfl (by unfold SCRATCH_BYTES; omega) (by decide) (by decide)
          dec_43 dec_44 dec_45 dec_46
      -- 47..53: load D[j+1] into a4..a7
      let b1 := execInstrBr a7 (.ADDI .x6 .x20 1)
      let b2 := execInstrBr b1 (.SLLI .x6 .x6 5)
      let b3 := execInstrBr b2 (.ADD .x6 .x27 .x6)
      let b4 := execInstrBr b3 (.LD .x14 .x6 128)
      let b5 := execInstrBr b4 (.LD .x15 .x6 136)
      let b6 := execInstrBr b5 (.LD .x16 .x6 144)
      let b7 := execInstrBr b6 (.LD .x17 .x6 152)
      have pb1 : b1.pc = _ := pc_addi.trans (b_pc_adv a7 47 pa7); have pb2 : b2.pc = _ := pc_slli.trans (b_pc_adv b1 48 pb1); have pb3 : b3.pc = _ := pc_add.trans (b_pc_adv b2 49 pb2)
      have pb4 : b4.pc = _ := pc_ld.trans (b_pc_adv b3 50 pb3); have pb5 : b5.pc = _ := pc_ld.trans (b_pc_adv b4 51 pb4); have pb6 : b6.pc = _ := pc_ld.trans (b_pc_adv b5 52 pb5)
      have pb7 : b7.pc = _ := pc_ld.trans (b_pc_adv b6 53 pb6)
      have ha7_19 : a7.getReg .x19 = BitVec.ofNat 64 s_idx :=
        (hr7 .x19 (by decide) (by decide) (by decide) (by decide)).trans ((ha6_keep .x19 (by decide)).trans h19)
      have ha7_20 : a7.getReg .x20 = BitVec.ofNat 64 j :=
        (hr7 .x20 (by decide) (by decide) (by decide) (by decide)).trans ((ha6_keep .x20 (by decide)).trans h20_n)
      have ha7_27 : a7.getReg .x27 = BitVec.ofNat 64 sb :=
        (hr7 .x27 (by decide) (by decide) (by decide) (by decide)).trans ((ha6_keep .x27 (by decide)).trans h27)
      have hb3_6 : b3.getReg .x6 = BitVec.ofNat 64 (sb + 32 * (j + 1)) := by
        have h1 : b1.getReg .x6 = BitVec.ofNat 64 (j + 1) := by
          rw [gr_addi_eq (by decide), ha7_20, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide]
          exact (BitVec.ofNat_add j 1).symm
        have h2 : b2.getReg .x6 = BitVec.ofNat 64 ((j + 1) * 32) := by
          rw [gr_slli_eq (by decide), h1, show (5 : BitVec 6).toNat = 5 by decide, bv64_slli (j + 1) 5 (by decide)]; rfl
        rw [gr_add_eq (by decide), (gr_slli_ne (by decide)).trans ((gr_addi_ne (by decide)).trans ha7_27), h2, bv64_add_nat]
        congr 1; omega
      have hsb_d1 : ∀ off, off ∈ [128, 136, 144, 152] → sb + 32 * (j + 1) + off + 8 ≤ MEMORY_BYTES := fun off ho => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl <;> (unfold MEMORY_BYTES; omega)
      have hsb_d1_mod : ∀ off, off ∈ [128, 136, 144, 152] → (sb + 32 * (j + 1) + off) % 8 = 0 := fun off ho => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl <;> omega
      have hb4_6 : b4.getReg .x6 = BitVec.ofNat 64 (sb + 32 * (j + 1)) := (gr_ld_ne (by decide)).trans hb3_6
      have hb5_6 : b5.getReg .x6 = BitVec.ofNat 64 (sb + 32 * (j + 1)) := (gr_ld_ne (by decide)).trans hb4_6
      have hb6_6 : b6.getReg .x6 = BitVec.ofNat 64 (sb + 32 * (j + 1)) := (gr_ld_ne (by decide)).trans hb5_6
      have ha50 : b3.getReg .x6 + signExtend12 128 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 128) := by
        rw [hb3_6, show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl, bv64_add_off _ 128 (by omega) (by decide)]
      have ha51 : b4.getReg .x6 + signExtend12 136 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 136) := by
        rw [hb4_6, show (136 : BitVec 12) = BitVec.ofNat 12 136 from rfl, bv64_add_off _ 136 (by omega) (by decide)]
      have ha52 : b5.getReg .x6 + signExtend12 144 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 144) := by
        rw [hb5_6, show (144 : BitVec 12) = BitVec.ofNat 12 144 from rfl, bv64_add_off _ 144 (by omega) (by decide)]
      have ha53 : b6.getReg .x6 + signExtend12 152 = BitVec.ofNat 64 (sb + 32 * (j + 1) + 152) := by
        rw [hb6_6, show (152 : BitVec 12) = BitVec.ofNat 12 152 from rfl, bv64_add_off _ 152 (by omega) (by decide)]
      have r_ldD := ((((((b_pure (regions := regions) a7 47 _ (by decide) pa7 dec_47).thenDo
        (b_pure (regions := regions) b1 48 _ (by decide) pb1 dec_48)).thenDo
        (b_pure (regions := regions) b2 49 _ (by decide) pb2 dec_49)).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pb3 dec_50 ha50 (hsb_d1 128 (by simp)) (hsb_d1_mod 128 (by simp))
          (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 128 = scratchBase p k + (128 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pb4 dec_51 ha51 (hsb_d1 136 (by simp)) (hsb_d1_mod 136 (by simp))
          (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 136 = scratchBase p k + (136 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pb5 dec_52 ha52 (hsb_d1 144 (by simp)) (hsb_d1_mod 144 (by simp))
          (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 144 = scratchBase p k + (144 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pb6 dec_53 ha53 (hsb_d1 152 (by simp)) (hsb_d1_mod 152 (by simp))
          (by rw [hsbb, show scratchBase p k + 32 * (j + 1) + 152 = scratchBase p k + (152 + 32 * (j + 1)) by omega]; exact hperm.scr_r _ (by unfold SCRATCH_BYTES; omega) (by omega)))
      -- 54..58: save s3, s4; call round_div_s256; restore s3, s4
      have hb7_keep : ∀ r : Reg, r ≠ .x6 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → b7.getReg r = a7.getReg r :=
        fun r h6 h14 h15 h16 h17 =>
          (gr_ld_ne (Ne.symm h17)).trans ((gr_ld_ne (Ne.symm h16)).trans ((gr_ld_ne (Ne.symm h15)).trans
            ((gr_ld_ne (Ne.symm h14)).trans ((gr_add_ne (Ne.symm h6)).trans ((gr_slli_ne (Ne.symm h6)).trans (gr_addi_ne (Ne.symm h6)))))))
      have hb7_27 : b7.getReg .x27 = BitVec.ofNat 64 sb := (hb7_keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha7_27
      have hb7_19 : b7.getReg .x19 = BitVec.ofNat 64 s_idx := (hb7_keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha7_19
      have hb7_20 : b7.getReg .x20 = BitVec.ofNat 64 j := (hb7_keep .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha7_20
      let b8 := execInstrBr b7 (.SD .x27 .x19 616)
      let b9 := execInstrBr b8 (.SD .x27 .x20 624)
      let b10 := execInstrBr b9 (.JAL .x1 2944)
      have pb8 : b8.pc = _ := pc_sd.trans (b_pc_adv b7 54 pb7); have pb9 : b9.pc = _ := pc_sd.trans (b_pc_adv b8 55 pb8)
      have ha54 : b7.getReg .x27 + signExtend12 616 = BitVec.ofNat 64 (sb + 616) := by
        rw [hb7_27, show (616 : BitVec 12) = BitVec.ofNat 12 616 from rfl, bv64_add_off sb 616 (by omega) (by decide)]
      have ha55 : b8.getReg .x27 + signExtend12 624 = BitVec.ofNat 64 (sb + 624) := by
        rw [gr_sd.trans hb7_27, show (624 : BitVec 12) = BitVec.ofNat 12 624 from rfl, bv64_add_off sb 624 (by omega) (by decide)]
      have pb10 : b10.pc = BitVec.ofNat 64 (4096 + 4 * 792) := by
        have hb9pc : b9.pc = BitVec.ofNat 64 (4096 + 4 * 56) := pb9
        rw [pc_jal, hb9pc, show signExtend21 (2944 : BitVec 21) = BitVec.ofNat 64 2944 by decide, ← BitVec.ofNat_add]
      have hrb10 : b10.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 57) := by
        rw [gr_jal_eq (by decide)]; exact b_pc_adv b9 56 pb9
      have hb10_lam : toI256 (b10.getReg .x10) (b10.getReg .x11) (b10.getReg .x12) (b10.getReg .x13) = bLam G s_idx j := by
        have hkeep : ∀ r : Reg, r ≠ .x1 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → b10.getReg r = a7.getReg r :=
          fun r h1 h6 h14 h15 h16 h17 =>
            (gr_jal_ne (Ne.symm h1)).trans (gr_sd.trans (gr_sd.trans (hb7_keep r h6 h14 h15 h16 h17)))
        rw [hkeep .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hkeep .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hkeep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hkeep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            ha7_10, ha7_11, ha7_12, ha7_13]
        have hread := readI256_eq_of_words
          (rdW_mem_eq ha6_mem (lamAddr sb s_idx j 0))
          (rdW_mem_eq ha6_mem (lamAddr sb s_idx j 0 + 8))
          (rdW_mem_eq ha6_mem (lamAddr sb s_idx j 0 + 16))
          (rdW_mem_eq ha6_mem (lamAddr sb s_idx j 0 + 24))
        have h0 : sb + 32 * lamIdx s_idx j + 288 = lamAddr sb s_idx j 0 := by unfold lamAddr; omega
        rw [h0]
        exact hread.trans (hL' s_idx j hjs le_rfl)
      have hmem_b3 : b3.mem = st.mem := (mem_add.trans (mem_slli.trans mem_addi)).trans (hm7.trans ha6_mem)
      have hb10_D : toI256 (b10.getReg .x14) (b10.getReg .x15) (b10.getReg .x16) (b10.getReg .x17) = bD G (j + 1) := by
        have h14 : b10.getReg .x14 = rdW st (dAddr sb (j + 1) 0) := by
          rw [gr_jal_ne (by decide), gr_sd, gr_sd, gr_ld_ne (by decide), gr_ld_ne (by decide), gr_ld_ne (by decide),
            b_ld_val b3 .x14 .x6 128 (sb + 32 * (j + 1) + 128) ha50 (by decide), rdW_mem_eq hmem_b3]
          exact congrArg (rdW st) (by unfold dAddr; omega)
        have h15 : b10.getReg .x15 = rdW st (dAddr sb (j + 1) 0 + 8) := by
          rw [gr_jal_ne (by decide), gr_sd, gr_sd, gr_ld_ne (by decide), gr_ld_ne (by decide),
            b_ld_val b4 .x15 .x6 136 (sb + 32 * (j + 1) + 136) ha51 (by decide), rdW_mem_eq (mem_ld.trans hmem_b3)]
          exact congrArg (rdW st) (by unfold dAddr; omega)
        have h16 : b10.getReg .x16 = rdW st (dAddr sb (j + 1) 0 + 16) := by
          rw [gr_jal_ne (by decide), gr_sd, gr_sd, gr_ld_ne (by decide),
            b_ld_val b5 .x16 .x6 144 (sb + 32 * (j + 1) + 144) ha52 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans hmem_b3))]
          exact congrArg (rdW st) (by unfold dAddr; omega)
        have h17 : b10.getReg .x17 = rdW st (dAddr sb (j + 1) 0 + 24) := by
          rw [gr_jal_ne (by decide), gr_sd, gr_sd,
            b_ld_val b6 .x17 .x6 152 (sb + 32 * (j + 1) + 152) ha53 (by decide), rdW_mem_eq (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_b3)))]
          exact congrArg (rdW st) (by unfold dAddr; omega)
        rw [h14, h15, h16, h17]
        exact hD' (j + 1) (by omega)
      obtain ⟨c0, r_div, pc0, hm_c0, hc0_q, hr_c0⟩ :=
        run_round_div_s256 (regions := regions) b10 pb10
          (by rw [hb10_D]; exact hDj1_pos)
          (by rw [hb10_lam]; have h := abs_lt.mp hlam_bd; change -((2 : Int) ^ 112) < bLam G s_idx j ∧ bLam G s_idx j < 2 ^ 112 at h; unfold HALF256; omega)
          (by rw [hb10_lam]; have h := abs_lt.mp hlam_bd; change -((2 : Int) ^ 112) < bLam G s_idx j ∧ bLam G s_idx j < 2 ^ 112 at h; unfold HALF256; omega)
      have pc0' : c0.pc = BitVec.ofNat 64 (4096 + 4 * 57) := by rw [pc0, hrb10]; exact even_pc_mask (by omega) (by omega)
      have hc0_27 : c0.getReg .x27 = BitVec.ofNat 64 sb := by
        rw [hr_c0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact (gr_jal_ne (by decide)).trans (gr_sd.trans (gr_sd.trans hb7_27))
      let c1 := execInstrBr c0 (.LD .x19 .x27 616)
      let c2 := execInstrBr c1 (.LD .x20 .x27 624)
      have pc1 : c1.pc = _ := pc_ld.trans (b_pc_adv c0 57 pc0'); have pc2 : c2.pc = _ := pc_ld.trans (b_pc_adv c1 58 pc1)
      have hsb616_hi : sb + 616 + 8 ≤ MEMORY_BYTES := by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega
      have hsb624_hi : sb + 624 + 8 ≤ MEMORY_BYTES := by unfold SCRATCH_BYTES MEMORY_BYTES at *; omega
      have r_call := (((GuardedRuns.step_sd (regions := regions) (by decide) pb7 dec_54 ha54 hsb616_hi (by omega)
          (by rw [hsbb]; exact hperm.scr_w 616 (by unfold SCRATCH_BYTES; omega) (by decide))).thenDo
        (GuardedRuns.step_sd (regions := regions) (by decide) pb8 dec_55 ha55 hsb624_hi (by omega)
          (by rw [hsbb]; exact hperm.scr_w 624 (by unfold SCRATCH_BYTES; omega) (by decide)))).thenDo
        (b_pure (regions := regions) b9 56 _ (by decide) pb9 dec_56))
      have ha57 : c0.getReg .x27 + signExtend12 616 = BitVec.ofNat 64 (sb + 616) := by
        rw [hc0_27, show (616 : BitVec 12) = BitVec.ofNat 12 616 from rfl, bv64_add_off sb 616 (by omega) (by decide)]
      have ha58 : c1.getReg .x27 + signExtend12 624 = BitVec.ofNat 64 (sb + 624) := by
        rw [(gr_ld_ne (by decide)).trans hc0_27, show (624 : BitVec 12) = BitVec.ofNat 12 624 from rfl, bv64_add_off sb 624 (by omega) (by decide)]
      have r_rst := (GuardedRuns.step_ld (regions := regions) (by decide) pc0' dec_57 ha57 hsb616_hi (by omega)
          (by rw [hsbb]; exact hperm.scr_r 616 (by unfold SCRATCH_BYTES; omega) (by decide))).thenDo
        (GuardedRuns.step_ld (regions := regions) (by decide) pc1 dec_58 ha58 hsb624_hi (by omega)
          (by rw [hsbb]; exact hperm.scr_r 624 (by unfold SCRATCH_BYTES; omega) (by decide)))
      have hc2_q : c2.getReg .x10 = BitVec.ofInt 64 q := by
        have hq_e : toI256 (c0.getReg .x10) (c0.getReg .x11) (c0.getReg .x12) (c0.getReg .x13) = q := by
          simpa only [hb10_lam, hb10_D, roundSym, q] using hc0_q
        have hmod := toI256_mod_eq (c0.getReg .x10) (c0.getReg .x11) (c0.getReg .x12) (c0.getReg .x13)
        rw [hq_e] at hmod
        have h64 : ((c0.getReg .x10).toNat : Int) % (2 ^ 64 : Int) = q % (2 ^ 64 : Int) := by
          have hdvd : (2 ^ 64 : Int) ∣ (B256 : Int) := by unfold B256; decide
          have hm := congrArg (· % (2 ^ 64 : Int)) hmod
          rw [Int.emod_emod_of_dvd _ hdvd, Int.emod_emod_of_dvd _ hdvd] at hm
          have hhi_mod : ((toU256 (c0.getReg .x10) (c0.getReg .x11) (c0.getReg .x12) (c0.getReg .x13) : Int)) % (2 ^ 64 : Int) =
              ((c0.getReg .x10).toNat : Int) % (2 ^ 64 : Int) := by
            unfold toU256 B64; push_cast
            exact Int.add_mul_emod_self_left _ _ _
          rw [hhi_mod] at hm; exact hm
        have h10 : c2.getReg .x10 = c0.getReg .x10 := (gr_ld_ne (by decide)).trans (gr_ld_ne (by decide))
        rw [h10]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
        have := (c0.getReg .x10).isLt; change (c0.getReg .x10).toNat = (q % (2 ^ 64 : Int)).toNat; omega
      have hmem_b7 : b7.mem = st.mem := (mem_ld.trans (mem_ld.trans (mem_ld.trans (mem_ld.trans hmem_b3))))
      have hc2_mem : ∀ a, a < 2 ^ 64 → a ≠ sb + 616 → a ≠ sb + 624 → rdW c2 a = rdW st a := fun a ha h1 h2 => by
        rw [rdW_mem_eq (mem_ld.trans (mem_ld.trans (hm_c0.trans mem_jal))),
          rdW_exec_sd b8 .x27 .x20 624 (sb + 624) a ha55 (by omega) ha, if_neg h2,
          rdW_exec_sd b7 .x27 .x19 616 (sb + 616) a ha54 (by omega) ha, if_neg h1,
          rdW_mem_eq hmem_b7]
      have hc2_19 : c2.getReg .x19 = BitVec.ofNat 64 s_idx := by
        rw [gr_ld_ne (by decide), b_ld_val c0 .x19 .x27 616 (sb + 616) ha57 (by decide),
          rdW_mem_eq (hm_c0.trans mem_jal),
          rdW_exec_sd b8 .x27 .x20 624 (sb + 624) (sb + 616) ha55 (by omega) (by omega), if_neg (by omega),
          rdW_exec_sd b7 .x27 .x19 616 (sb + 616) (sb + 616) ha54 (by omega) (by omega), if_pos rfl, hb7_19]
      have hc2_20 : c2.getReg .x20 = BitVec.ofNat 64 j := by
        rw [b_ld_val c1 .x20 .x27 624 (sb + 624) ha58 (by decide),
          rdW_mem_eq (mem_ld.trans (hm_c0.trans mem_jal)),
          rdW_exec_sd b8 .x27 .x20 624 (sb + 624) (sb + 624) ha55 (by omega) (by omega), if_pos rfl, gr_sd.trans hb7_20]
      have hc2_keep : ∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → c2.getReg r = st.getReg r := by
        intro r hr
        have h1 : c2.getReg r = c0.getReg r :=
          (gr_ld_ne (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            (gr_ld_ne (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide))
        rw [h1, hr_c0 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)]
        have h2 : b10.getReg r = a7.getReg r :=
          (gr_jal_ne (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)).trans (gr_sd.trans (gr_sd.trans
            (hb7_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide))))
        rw [h2, hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
          (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)]
        exact ha6_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
      have r_to59 := (((((GuardedRunsLe.of_exact (by
        have := ((((((b_pure (regions := regions) st 36 _ (by decide) hpc' dec_36).thenDo
          (b_pure (regions := regions) a0 37 _ (by decide) pa0 dec_37)).thenDo
          (b_pure (regions := regions) a1 38 _ (by decide) pa1 dec_38)).thenDo
          (b_pure (regions := regions) a2 39 _ (by decide) pa2 dec_39)).thenDo
          (b_pure (regions := regions) a3 40 _ (by decide) pa3 dec_40)).thenDo
          (b_pure (regions := regions) a4 41 _ (by decide) pa4 dec_41)).thenDo
          (b_pure (regions := regions) a5 42 _ (by decide) pa5 dec_42)
        exact this)).thenDo (GuardedRunsLe.of_exact rld1)).thenDo (GuardedRunsLe.of_exact r_ldD)).thenDo
        (GuardedRunsLe.of_exact r_call)).thenDo r_div).thenDo (GuardedRunsLe.of_exact r_rst)
      -- 59: `BEQ a0 x0 416`
      by_cases hqz : q = 0
      · let c3 := execInstrBr c2 (.BEQ .x10 .x0 416)
        have hbeq : c2.getReg .x10 = c2.getReg .x0 := by
          rw [hc2_q, hqz, show c2.getReg .x0 = 0#64 by simp [MachineState.getReg]]; rfl
        have pc3 : c3.pc = BitVec.ofNat 64 (4096 + 4 * 163) := by
          dsimp [c3, execInstrBr]
          rw [ite_eq_left (by simp [hbeq]), pc2, show signExtend13 (416#13) = BitVec.ofNat 64 416 by decide, ← BitVec.ofNat_add]
          simp only [MachineState.setPC]
        let c4 := execInstrBr c3 (.ADDI .x20 .x20 4095)
        let c5 := execInstrBr c4 (.JAL .x0 2096640)
        have pc4 : c4.pc = _ := pc_addi.trans (b_pc_adv c3 163 pc3)
        have pc5 : c5.pc = BitVec.ofNat 64 (4096 + 4 * 36) := by
          have hc4pc : c4.pc = BitVec.ofNat 64 (4096 + 4 * 164) := pc4
          rw [pc_jal, hc4pc, show signExtend21 (2096640 : BitVec 21) = BitVec.ofInt 64 (-512) by decide]; decide
        have r_sk := ((b_pure (regions := regions) c2 59 _ (by decide) pc2 dec_59).thenDo
          (b_pure (regions := regions) c3 163 _ (by decide) pc3 dec_163)).thenDo
          (b_pure (regions := regions) c4 164 _ (by decide) pc4 dec_164)
        have hc5_20 : c5.getReg .x20 = BitVec.ofInt 64 ((j : Int) - 1) := by
          have hj4 : j < 4 := by omega
          rw [gr_jal_ne (by decide), gr_addi_eq (by decide), gr_beq, hc2_20, bv64_sext_4095_l]
          interval_cases j <;> decide
        have hred_sj : |2 * bLam G s_idx j| ≤ bD G (j + 1) := by
          have := roundSym_spec (bLam G s_idx j) (bD G (j + 1)) hDj1_pos
          simpa [q, hqz] using this
        have hred_s' : ∀ m : Nat, j ≤ m → m < s_idx → |2 * bLam G s_idx m| ≤ bD G (m + 1) := fun m hjm hms => by
          by_cases heq : m = j; · subst heq; exact hred_sj
          · exact hred_s m (by omega) hms
        have hc5_mem : c5.mem = c2.mem := mem_jal.trans (mem_addi.trans mem_beq)
        obtain ⟨B', st', r_rest, pst', h19', h23', h24', h25', h26', h27', hBf, hDf, hLf, hlatf, hdetf, hpotf, hgsf, hdlf, hredf, hlovf⟩ :=
          ih B c5 (by omega) pc5
            ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_beq.trans hc2_19)))
            hc5_20
            ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_beq.trans ((hc2_keep .x23 (by simp)).trans h23))))
            ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_beq.trans ((hc2_keep .x24 (by simp)).trans h24))))
            ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_beq.trans ((hc2_keep .x25 (by simp)).trans h25))))
            ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_beq.trans ((hc2_keep .x26 (by simp)).trans h26))))
            ((gr_jal_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_beq.trans ((hc2_keep .x27 (by simp)).trans h27))))
            (hB'.of_eq fun a h1 h2 => by rw [rdW_mem_eq hc5_mem]; exact hc2_mem a (by omega) (by omega) (by omega))
            (hD'.of_eq hk.2 fun a h1 h2 => by rw [rdW_mem_eq hc5_mem]; exact hc2_mem a (by omega) (by omega) (by omega))
            (hL'.of_eq hsk hk.2 fun a h1 h2 => by rw [rdW_mem_eq hc5_mem]; exact hc2_mem a (by omega) (by omega) (by omega))
            hlat hdet_eq hpot hgs hdl (hGs'.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
            hred_lt hred_s' hlov
        exact ⟨B', st', ((r_to59.thenDo (GuardedRunsLe.of_exact r_sk)).thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
          pst', h19', h23', h24', h25', h26', h27', hBf, hDf, hLf, hlatf, hdetf, hpotf, hgsf, hdlf, hredf, hlovf⟩
      · -- `q ≠ 0`: execute `59..75` (`sr_b_loop`), `76..122` (`sr_lam_loop`), `123..162` (`sr_lam_done`), `163..164` (`sr_next_j`)
        let B' := rowUpdate B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ q
        let G' := gramMat B'
        have hli_lt : ∀ a b : Nat, b < a → a < 4 → lamIdx a b < 6 := lamIdx_lt_6
        have hli_ne : ∀ a b c d : Nat, b < a → a < 4 → d < c → c < 4 → ¬(a = c ∧ b = d) → lamIdx a b ≠ lamIdx c d := lamIdx_inj
        have hq_bv : (BitVec.ofInt 64 q).toInt = q := by
          rw [BitVec.toInt_ofInt]
          have hqb := abs_le.mp hq_bd.le
          have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by norm_num
          rw [h264]
          unfold Int.bmod
          simp only [show ((18446744073709551616 : Nat) + 1) / 2 = 9223372036854775808 by decide]
          split <;> omega
        have hq_ne_bv : c2.getReg .x10 ≠ c2.getReg .x0 := by
          rw [hc2_q, show c2.getReg .x0 = 0#64 by simp [MachineState.getReg]]; intro hz
          have := congrArg BitVec.toInt hz
          rw [hq_bv, show (0#64).toInt = 0 from rfl] at this
          exact hqz this
        let c3 := execInstrBr c2 (.BEQ .x10 .x0 416)
        have pc3 : c3.pc = BitVec.ofNat 64 (4096 + 4 * 60) := by
          dsimp [c3, execInstrBr]; rw [if_neg (by simp [hq_ne_bv])]; exact b_pc_adv c2 59 pc2
        let c4 := execInstrBr c3 (.ADDI .x21 .x10 0)
        let c5 := execInstrBr c4 (.MUL .x5 .x19 .x23)
        let c6 := execInstrBr c5 (.ADD .x5 .x24 .x5)
        let c7 := execInstrBr c6 (.MUL .x6 .x20 .x23)
        let c8 := execInstrBr c7 (.ADD .x6 .x24 .x6)
        let c9 := execInstrBr c8 (.ADDI .x7 .x0 0)
        have pc4 : c4.pc = _ := pc_addi.trans (b_pc_adv c3 60 pc3); have pc5 : c5.pc = _ := pc_mul.trans (b_pc_adv c4 61 pc4); have pc6 : c6.pc = _ := pc_add.trans (b_pc_adv c5 62 pc5)
        have pc7 : c7.pc = _ := pc_mul.trans (b_pc_adv c6 63 pc6); have pc8 : c8.pc = _ := pc_add.trans (b_pc_adv c7 64 pc7); have pc9 : c9.pc = _ := pc_addi.trans (b_pc_adv c8 65 pc8)
        have r_bpre := ((((((b_pure (regions := regions) c2 59 _ (by decide) pc2 dec_59).thenDo
          (b_pure (regions := regions) c3 60 _ (by decide) pc3 dec_60)).thenDo
          (b_pure (regions := regions) c4 61 _ (by decide) pc4 dec_61)).thenDo
          (b_pure (regions := regions) c5 62 _ (by decide) pc5 dec_62)).thenDo
          (b_pure (regions := regions) c6 63 _ (by decide) pc6 dec_63)).thenDo
          (b_pure (regions := regions) c7 64 _ (by decide) pc7 dec_64)).thenDo
          (b_pure (regions := regions) c8 65 _ (by decide) pc8 dec_65)
        have hc9_21 : c9.getReg .x21 = BitVec.ofInt 64 q := by
          rw [gr_addi_ne (by decide), gr_add_ne (by decide), gr_mul_ne (by decide), gr_add_ne (by decide),
            gr_mul_ne (by decide), gr_addi_eq (by decide), gr_beq, hc2_q,
            show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
        have hc9_5 : c9.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx 0) := by
          have h5 : c5.getReg .x5 = BitVec.ofNat 64 (s_idx * (8 * k)) := by
            rw [gr_mul_eq (by decide), gr_addi_ne (by decide), gr_beq, hc2_19,
              gr_addi_ne (by decide), gr_beq, hc2_keep .x23 (by simp), h23, bv64_mul_nat]
          have h6 : c6.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx 0) := by
            rw [gr_add_eq (by decide), gr_mul_ne (by decide), gr_addi_ne (by decide), gr_beq, hc2_keep .x24 (by simp), h24,
              h5, bv64_add_nat]
            exact congrArg (BitVec.ofNat 64) (by unfold bAddr; ring)
          rw [gr_addi_ne (by decide), gr_add_ne (by decide), gr_mul_ne (by decide), h6]
        have hc9_6 : c9.getReg .x6 = BitVec.ofNat 64 (bAddr k j 0) := by
          have h7 : c7.getReg .x6 = BitVec.ofNat 64 (j * (8 * k)) := by
            rw [gr_mul_eq (by decide), gr_add_ne (by decide), gr_mul_ne (by decide), gr_addi_ne (by decide), gr_beq, hc2_20,
              gr_add_ne (by decide), gr_mul_ne (by decide), gr_addi_ne (by decide), gr_beq, hc2_keep .x23 (by simp), h23,
              bv64_mul_nat]
          have h8 : c8.getReg .x6 = BitVec.ofNat 64 (bAddr k j 0) := by
            rw [gr_add_eq (by decide), gr_mul_ne (by decide), gr_add_ne (by decide), gr_mul_ne (by decide), gr_addi_ne (by decide), gr_beq,
              hc2_keep .x24 (by simp), h24, h7, bv64_add_nat]
            exact congrArg (BitVec.ofNat 64) (by unfold bAddr; ring)
          rw [gr_addi_ne (by decide), h8]
        have hc9_mem_eq : c9.mem = c2.mem :=
          mem_addi.trans (mem_add.trans (mem_mul.trans (mem_add.trans (mem_mul.trans (mem_addi.trans mem_beq)))))
        have hc9_mem : ∀ a, a < 2 ^ 64 → a ≠ sb + 616 → a ≠ sb + 624 → rdW c9 a = rdW st a := fun a ha h1 h2 =>
          (rdW_mem_eq hc9_mem_eq a).trans (hc2_mem a ha h1 h2)
        have hc9_keep : ∀ r : Reg, r = .x19 ∨ r = .x20 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
            c9.getReg r = st.getReg r := fun r hr => by
          have hne : r ≠ .x21 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have h1 : c9.getReg r = c2.getReg r :=
            (gr_addi_ne hne.2.2.2.symm).trans ((gr_add_ne hne.2.2.1.symm).trans ((gr_mul_ne hne.2.2.1.symm).trans
              ((gr_add_ne hne.2.1.symm).trans ((gr_mul_ne hne.2.1.symm).trans ((gr_addi_ne hne.1.symm).trans gr_beq)))))
          rw [h1]
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact hc2_19.trans h19.symm
          · exact hc2_20.trans h20_n.symm
          · exact hc2_keep .x23 (by simp)
          · exact hc2_keep .x24 (by simp)
          · exact hc2_keep .x25 (by simp)
          · exact hc2_keep .x26 (by simp)
          · exact hc2_keep .x27 (by simp)
        -- `sr_b_loop` (`66..75`): updates row `s_idx` of `B` to `B'`, leaving all other rows and scratch untouched
        have hbloop : ∀ (rem r : Nat) (bst : State),
            k - r = rem → r ≤ k →
            bst.pc = BitVec.ofNat 64 (4096 + 4 * 66) →
            bst.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx r) →
            bst.getReg .x6 = BitVec.ofNat 64 (bAddr k j r) →
            bst.getReg .x7 = BitVec.ofNat 64 r →
            bst.getReg .x21 = BitVec.ofInt 64 q →
            bst.getReg .x26 = BitVec.ofNat 64 k →
            (∀ a, a < 2 ^ 64 → (a < BBase ∨ BBase + 8 * (k * k) ≤ a) → rdW bst a = rdW c9 a) →
            (∀ row col : Fin k, (rdW bst (bAddr k row.val col.val)).toInt =
              if row.val = s_idx ∧ col.val < r then B' row col else B row col) →
            (∀ rg : Reg, rg = .x19 ∨ rg = .x20 ∨ rg = .x21 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 →
              bst.getReg rg = c9.getReg rg) →
            ∃ bst', GuardedRunsLe regions image bst bst' (rem * 10 + 1) (rem * 11 + 1) ∧
              bst'.pc = BitVec.ofNat 64 (4096 + 4 * 76) ∧
              HasB bst' k B' ∧
              (∀ a, a < 2 ^ 64 → (a < BBase ∨ BBase + 8 * (k * k) ≤ a) → rdW bst' a = rdW c9 a) ∧
              (∀ rg : Reg, rg = .x19 ∨ rg = .x20 ∨ rg = .x21 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 →
                bst'.getReg rg = c9.getReg rg) := by
          intro rem
          induction rem with
          | zero =>
            intro r bst hrem hrk bpc b5 b6 b7 b21 b26 bmem bB breg
            have hr_eq : r = k := by omega
            subst hr_eq
            let bst1 := execInstrBr bst (.BGE .x7 .x26 40)
            have hge : ¬((bst.getReg .x7).toInt < (bst.getReg .x26).toInt) := by
              rw [b7, b26]; simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
            have bp1 : bst1.pc = BitVec.ofNat 64 (4096 + 4 * 76) := by
              dsimp [bst1, execInstrBr]
              rw [ite_eq_left (by simp only [BitVec.slt, decide_eq_true_eq]; exact hge), bpc,
                show signExtend13 (40#13) = BitVec.ofNat 64 40 by decide, ← BitVec.ofNat_add]
              simp only [MachineState.setPC]
            refine ⟨bst1, (GuardedRunsLe.of_exact (b_pure (regions := regions) bst 66 _ (by decide) bpc dec_66)).mono
              (by omega) (by simp [instructionCycles]), bp1,
              fun row col => by
                rw [rdW_mem_eq mem_bge, bB row col]
                by_cases hrow : row.val = s_idx
                · simp [hrow, col.isLt]
                · have hne : row ≠ ⟨s_idx, hsk⟩ := fun h => hrow (congrArg Fin.val h)
                  simp [hrow, B', rowUpdate, hne],
              fun a ha ho => (rdW_mem_eq mem_bge a).trans (bmem a ha ho),
              fun rg hrg => gr_bge.trans (breg rg hrg)⟩
          | succ mr ihr =>
            intro r bst hrem hrk bpc b5 b6 b7 b21 b26 bmem bB breg
            have hrlt : r < k := by omega
            let u0 := execInstrBr bst (.BGE .x7 .x26 40)
            have hslt : (bst.getReg .x7).slt (bst.getReg .x26) = true := by
              rw [b7, b26]; simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
              have hk4 : k ≤ 4 := hk.2; omega
            have pu0 : u0.pc = BitVec.ofNat 64 (4096 + 4 * 67) := by
              dsimp [u0, execInstrBr]; rw [hslt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact b_pc_adv bst 66 bpc
            let u1 := execInstrBr u0 (.LD .x28 .x5 0)
            let u2 := execInstrBr u1 (.LD .x29 .x6 0)
            let u3 := execInstrBr u2 (.MUL .x29 .x21 .x29)
            let u4 := execInstrBr u3 (.SUB .x28 .x28 .x29)
            let u5 := execInstrBr u4 (.SD .x5 .x28 0)
            let u6 := execInstrBr u5 (.ADDI .x5 .x5 8)
            let u7 := execInstrBr u6 (.ADDI .x6 .x6 8)
            let u8 := execInstrBr u7 (.ADDI .x7 .x7 1)
            let u9 := execInstrBr u8 (.JAL .x0 2097116)
            have pu1 : u1.pc = _ := pc_ld.trans (b_pc_adv u0 67 pu0); have pu2 : u2.pc = _ := pc_ld.trans (b_pc_adv u1 68 pu1); have pu3 : u3.pc = _ := pc_mul.trans (b_pc_adv u2 69 pu2)
            have pu4 : u4.pc = _ := pc_sub.trans (b_pc_adv u3 70 pu3); have pu5 : u5.pc = _ := pc_sd.trans (b_pc_adv u4 71 pu4); have pu6 : u6.pc = _ := pc_addi.trans (b_pc_adv u5 72 pu5)
            have pu7 : u7.pc = _ := pc_addi.trans (b_pc_adv u6 73 pu6); have pu8 : u8.pc = _ := pc_addi.trans (b_pc_adv u7 74 pu7)
            have hs_idx : k * s_idx + r < k * k := by
              have h1 : k * s_idx + r < k * (s_idx + 1) := by rw [Nat.mul_succ]; omega
              exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k (by omega))
            have hj_idx : k * j + r < k * k := by
              have h1 : k * j + r < k * (j + 1) := by rw [Nat.mul_succ]; omega
              exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k (by omega))
            have has_a : u0.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (bAddr k s_idx r) := by
              rw [gr_bge, b5, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
            have haj_a : u1.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (bAddr k j r) := by
              rw [(gr_ld_ne (by decide)).trans gr_bge, b6, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
            have hu4_5 : u4.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx r) :=
              (gr_sub_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_bge.trans b5))))
            have has_a' : u4.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (bAddr k s_idx r) := by
              rw [hu4_5, show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
            have r_bit := (((((((((b_pure (regions := regions) bst 66 _ (by decide) bpc dec_66).thenDo
              (GuardedRuns.step_ld (regions := regions) (by decide) pu0 dec_67 has_a (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_r s_idx hsk r hrlt))).thenDo
              (GuardedRuns.step_ld (regions := regions) (by decide) pu1 dec_68 haj_a (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_r j hjk r hrlt))).thenDo
              (b_pure (regions := regions) u2 69 _ (by decide) pu2 dec_69)).thenDo
              (b_pure (regions := regions) u3 70 _ (by decide) pu3 dec_70)).thenDo
              (GuardedRuns.step_sd (regions := regions) (by decide) pu4 dec_71 has_a' (by unfold bAddr; omega) (by unfold bAddr; omega) (hperm.b_w s_idx hsk r hrlt))).thenDo
              (b_pure (regions := regions) u5 72 _ (by decide) pu5 dec_72)).thenDo
              (b_pure (regions := regions) u6 73 _ (by decide) pu6 dec_73)).thenDo
              (b_pure (regions := regions) u7 74 _ (by decide) pu7 dec_74)).thenDo
              (b_pure (regions := regions) u8 75 _ (by decide) pu8 dec_75)
            have pu9 : u9.pc = BitVec.ofNat 64 (4096 + 4 * 66) := by
              have hu8pc : u8.pc = BitVec.ofNat 64 (4096 + 4 * 75) := pu8
              rw [pc_jal, hu8pc, show signExtend21 (2097116 : BitVec 21) = BitVec.ofInt 64 (-36) by decide]; decide
            have hu4_28 : (u4.getReg .x28).toInt = B' ⟨s_idx, hsk⟩ ⟨r, hrlt⟩ := by
              have h28 : (u1.getReg .x28).toInt = B ⟨s_idx, hsk⟩ ⟨r, hrlt⟩ := by
                rw [b_ld_val u0 .x28 .x5 0 (bAddr k s_idx r) has_a (by decide), rdW_mem_eq mem_bge, bB ⟨s_idx, hsk⟩ ⟨r, hrlt⟩]
                simp [hrlt]
              have h29 : (u2.getReg .x29).toInt = B ⟨j, hjk⟩ ⟨r, hrlt⟩ := by
                rw [b_ld_val u1 .x29 .x6 0 (bAddr k j r) haj_a (by decide), rdW_mem_eq (mem_ld.trans mem_bge), bB ⟨j, hjk⟩ ⟨r, hrlt⟩]
                simp [show j ≠ s_idx by omega]
              have h21_i : (u2.getReg .x21).toInt = q := by
                rw [(gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans gr_bge), b21, hq_bv]
              have hm : (u3.getReg .x29).toInt = q * B ⟨j, hjk⟩ ⟨r, hrlt⟩ := by
                rw [gr_mul_eq (by decide)]
                have hqb := abs_le.mp (hqBj_bd ⟨r, hrlt⟩).le
                rw [bv64_mul_toInt_exact (by rw [h21_i, h29]; omega) (by rw [h21_i, h29]; omega), h21_i, h29]
              have h28' : (u3.getReg .x28).toInt = B ⟨s_idx, hsk⟩ ⟨r, hrlt⟩ :=
                (congrArg BitVec.toInt ((gr_mul_ne (by decide)).trans (gr_ld_ne (by decide)))).trans h28
              have hsub : (u3.getReg .x28 - u3.getReg .x29).toInt = B ⟨s_idx, hsk⟩ ⟨r, hrlt⟩ - q * B ⟨j, hjk⟩ ⟨r, hrlt⟩ := by
                have h1 := BitVec.toInt_eq_toNat_cond (u3.getReg .x28)
                have h2 := BitVec.toInt_eq_toNat_cond (u3.getReg .x29)
                have h3 := BitVec.toInt_eq_toNat_cond (u3.getReg .x28 - u3.getReg .x29)
                rw [BitVec.toNat_sub] at h3
                have := abs_le.mp (hBs_bd ⟨r, hrlt⟩).le
                have := abs_le.mp (hqBj_bd ⟨r, hrlt⟩).le
                have hlt1 := (u3.getReg .x28).isLt
                have hlt2 := (u3.getReg .x29).isLt
                rw [h28'] at h1; rw [hm] at h2
                split_ifs at h1 h2 h3 <;> omega
              rw [gr_sub_eq (by decide), hsub]; simp [B', rowUpdate]
            have hm_u9_u5 : u9.mem = u5.mem := mem_jal.trans (mem_addi.trans (mem_addi.trans mem_addi))
            have hm_u4_bst : u4.mem = bst.mem := mem_sub.trans (mem_mul.trans (mem_ld.trans (mem_ld.trans mem_bge)))
            have hu9_mem : ∀ a, a < 2 ^ 64 → rdW u9 a = if a = bAddr k s_idx r then u4.getReg .x28 else rdW bst a := fun a ha => by
              rw [rdW_mem_eq hm_u9_u5 a,
                rdW_exec_sd u4 .x5 .x28 0 (bAddr k s_idx r) a has_a' (by unfold bAddr; omega) ha,
                rdW_mem_eq hm_u4_bst a]
            have hu5_5 : u5.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx r) := gr_sd.trans hu4_5
            have hu6_6 : u6.getReg .x6 = BitVec.ofNat 64 (bAddr k j r) :=
              (gr_addi_ne (by decide)).trans (gr_sd.trans ((gr_sub_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_bge.trans b6))))))
            have hu7_7 : u7.getReg .x7 = BitVec.ofNat 64 r :=
              (gr_addi_ne (by decide)).trans ((gr_addi_ne (by decide)).trans (gr_sd.trans ((gr_sub_ne (by decide)).trans ((gr_mul_ne (by decide)).trans ((gr_ld_ne (by decide)).trans ((gr_ld_ne (by decide)).trans (gr_bge.trans b7)))))))
            have hu9_5 : u9.getReg .x5 = BitVec.ofNat 64 (bAddr k s_idx (r + 1)) := by
              rw [gr_jal_ne (by decide), gr_addi_ne (by decide), gr_addi_ne (by decide), gr_addi_eq (by decide), hu5_5,
                show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add_nat]
              unfold bAddr; congr 1
            have hu9_6 : u9.getReg .x6 = BitVec.ofNat 64 (bAddr k j (r + 1)) := by
              rw [gr_jal_ne (by decide), gr_addi_ne (by decide), gr_addi_eq (by decide), hu6_6,
                show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add_nat]
              unfold bAddr; congr 1
            have hu9_7 : u9.getReg .x7 = BitVec.ofNat 64 (r + 1) := by
              rw [gr_jal_ne (by decide), gr_addi_eq (by decide), hu7_7, bv64_sext_1_l]
              exact (BitVec.ofNat_add r 1).symm
            have hu9_reg : ∀ rg : Reg, rg = .x19 ∨ rg = .x20 ∨ rg = .x21 ∨ rg = .x23 ∨ rg = .x24 ∨ rg = .x25 ∨ rg = .x26 ∨ rg = .x27 →
                u9.getReg rg = c9.getReg rg := fun rg hrg => by
              have h5 : .x5 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have h6 : .x6 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have h7 : .x7 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have h28 : .x28 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have h29 : .x29 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have h0 : .x0 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              have h : u9.getReg rg = bst.getReg rg :=
                (gr_jal_ne h0).trans ((gr_addi_ne h7).trans ((gr_addi_ne h6).trans ((gr_addi_ne h5).trans
                  (gr_sd.trans ((gr_sub_ne h28).trans ((gr_mul_ne h29).trans ((gr_ld_ne h29).trans ((gr_ld_ne h28).trans gr_bge))))))))
              exact h.trans (breg rg hrg)
            obtain ⟨bst', r_rest, pbst', hBf, hmemf, hregf⟩ :=
              ihr (r + 1) u9 (by omega) (by omega) pu9 hu9_5 hu9_6 hu9_7
                (hu9_reg .x21 (by simp) |>.trans (by rw [← breg .x21 (by simp)]; exact b21))
                (hu9_reg .x26 (by simp) |>.trans (by rw [← breg .x26 (by simp)]; exact b26))
                (fun a ha ho => by rw [hu9_mem a ha, if_neg (by unfold bAddr; omega)]; exact bmem a ha ho)
                (fun row col => by
                  have hidx_rc : k * row.val + col.val < k * k := by
                    have h1 : k * row.val + col.val < k * (row.val + 1) := by rw [Nat.mul_succ]; have := col.isLt; omega
                    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k (Nat.succ_le_of_lt row.isLt))
                  rw [hu9_mem (bAddr k row.val col.val) (by unfold bAddr; omega)]
                  by_cases heq : row.val = s_idx ∧ col.val = r
                  · have ha_eq : bAddr k row.val col.val = bAddr k s_idx r := by rw [heq.1, heq.2]
                    rw [if_pos ha_eq, hu4_28, if_pos ⟨heq.1, by omega⟩]
                    have hr' : row = ⟨s_idx, hsk⟩ := Fin.ext heq.1; have hc' : col = ⟨r, hrlt⟩ := Fin.ext heq.2
                    rw [hr', hc']
                  · have hne : bAddr k row.val col.val ≠ bAddr k s_idx r := by
                      unfold bAddr; intro h; have : k * row.val + col.val = k * s_idx + r := by omega
                      by_cases hc : row.val = s_idx
                      · subst hc; omega
                      · rcases Nat.lt_or_gt_of_ne hc with hlt | hgt
                        · have : k * (row.val + 1) ≤ k * s_idx := Nat.mul_le_mul_left k hlt; rw [Nat.mul_succ] at this; have := col.isLt; omega
                        · have : k * (s_idx + 1) ≤ k * row.val := Nat.mul_le_mul_left k hgt; rw [Nat.mul_succ] at this; omega
                    rw [if_neg hne, bB row col]
                    have hiff : (row.val = s_idx ∧ col.val < r) ↔ (row.val = s_idx ∧ col.val < r + 1) := by omega
                    by_cases hcond : row.val = s_idx ∧ col.val < r
                    · rw [if_pos hcond, if_pos (hiff.mp hcond)]
                    · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h))])
                hu9_reg
            exact ⟨bst', ((GuardedRunsLe.of_exact r_bit).thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
              pbst', hBf, hmemf, hregf⟩
        obtain ⟨d0, r_bloop, pd0, hd0_B, hd0_mem, hd0_reg⟩ :=
          hbloop k 0 c9 (by omega) (by omega) pc9 hc9_5 hc9_6
            (by rw [gr_addi_eq (by decide), show c8.getReg .x0 = 0#64 by simp [MachineState.getReg],
              show signExtend12 (0 : BitVec 12) = 0#64 by decide]; decide)
            hc9_21 (hc9_keep .x26 (by simp) |>.trans h26) (fun _ _ _ => rfl)
            (fun row col => by
              have hidx_rc : k * row.val + col.val < k * k := by
                have h1 : k * row.val + col.val < k * (row.val + 1) := by rw [Nat.mul_succ]; have := col.isLt; omega
                exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k (Nat.succ_le_of_lt row.isLt))
              have h1 := hc9_mem (bAddr k row.val col.val) (by unfold bAddr; omega) (by unfold bAddr; omega) (by unfold bAddr; omega)
              simp only [Nat.not_lt_zero, and_false, ite_false]; rw [h1]; exact hB' row col)
            (fun _ _ => rfl)
        -- 76: `s6 := 0`
        let d1 := execInstrBr d0 (.ADDI .x22 .x0 0)
        have pd1 : d1.pc = _ := pc_addi.trans (b_pc_adv d0 76 pd0)
        have r76 := b_pure (regions := regions) d0 76 _ (by decide) pd0 dec_76
        -- `sr_lam_loop` (`77..122`): for `m = 0..j-1`, `LAM[s_idx][m] -= q * LAM[j][m]`
        have hD_d1 : HasD d1 sb k G :=
          hD'.of_eq hk.2 fun a h1 h2 => (rdW_mem_eq mem_addi a).trans ((hd0_mem a (by omega) (Or.inr (by omega))).trans (hc9_mem a (by omega) (by omega) (by omega)))
        have hB_d1 : HasB d1 k B' := hd0_B.of_eq fun a _ _ => rdW_mem_eq mem_addi a
        have hlam_inv0 : ∀ i' m', m' < i' → i' ≤ s_idx →
            readI256 d1 (lamAddr sb i' m' 0) =
              if i' = s_idx ∧ m' < 0 then bLam G' s_idx m' else bLam G i' m' := fun i' m' hm' hi' => by
          have hi4 : i' < 4 := by omega
          have hm4 : m' < 4 := by omega
          have hli : lamIdx i' m' < 6 := by unfold lamIdx; interval_cases i' <;> interval_cases m' <;> decide
          have hd1_lam : ∀ a, sb + 288 ≤ a → a < sb + 480 → rdW d1 a = rdW st a := fun a h1 h2 =>
            (rdW_mem_eq mem_addi a).trans ((hd0_mem a (by omega) (Or.inr (by omega))).trans (hc9_mem a (by omega) (by omega) (by omega)))
          have hread := readI256_eq_of_words
            (hd1_lam (lamAddr sb i' m' 0) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
            (hd1_lam (lamAddr sb i' m' 0 + 8) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
            (hd1_lam (lamAddr sb i' m' 0 + 16) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
            (hd1_lam (lamAddr sb i' m' 0 + 24) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
          simp only [show ¬(i' = s_idx ∧ m' < 0) by omega, ite_false]
          exact hread.trans (hL' i' m' hm' hi')
        obtain ⟨m0, r_lloop, pm0, hm0_19, hm0_20, hm0_21, hm0_27, hm0_B, hm0_D, hm0_L, hm0_reg⟩ :=
          sr_lam_loop st hk hjs hsk hsb hperm q hq_bd hB_lo hm_bds j 0 d1 (by omega) (by omega) pd1
            ((gr_addi_ne (by decide)).trans (hd0_reg .x19 (by simp) |>.trans (hc9_keep .x19 (by simp) |>.trans h19)))
            ((gr_addi_ne (by decide)).trans (hd0_reg .x20 (by simp) |>.trans (hc9_keep .x20 (by simp) |>.trans h20_n)))
            ((gr_addi_ne (by decide)).trans (hd0_reg .x21 (by simp) |>.trans hc9_21))
            (by rw [gr_addi_eq (by decide), show d0.getReg .x0 = 0#64 by simp [MachineState.getReg],
              show signExtend12 (0 : BitVec 12) = 0#64 by decide]; decide)
            ((gr_addi_ne (by decide)).trans (hd0_reg .x27 (by simp) |>.trans (hc9_keep .x27 (by simp) |>.trans h27)))
            hB_d1 hD_d1 hlam_inv0
            (fun rg hrg =>
              have h22 : .x22 ≠ rg := by rcases hrg with rfl|rfl|rfl|rfl|rfl <;> decide
              (gr_addi_ne h22).trans ((hd0_reg rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl <;> simp)).trans (hc9_keep rg (by rcases hrg with rfl|rfl|rfl|rfl|rfl <;> simp))))
        obtain ⟨q8, r_sd_all, pq8, hq8_mem, hq8_lam_j, hq8_keep, hq8_20⟩ :=
          sr_lam_done st m0 hk hjs hsk hsb hperm q hq_bd hDj1_pos hDj1_le hlam_sub_bd pm0
            hm0_19 hm0_20 hm0_21 hm0_27 h19 hm0_D hm0_L hm0_reg
        have hD_eq : ∀ m ≤ k, bD G' m = bD G m := fun m hm => rowUpdate_bD B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ hjs q hm hk.2
        have hL_q8 : HasLamUpTo q8 sb s_idx G' := fun i' m' hm' hi' => by
          by_cases heq : i' = s_idx ∧ m' = j
          · rw [heq.1, heq.2]; exact hq8_lam_j
          · have hne : lamIdx i' m' ≠ lamIdx s_idx j := lamIdx_inj i' m' s_idx j hm' (by omega) hjs (by omega) heq
            have hli : lamIdx i' m' < 6 := lamIdx_lt_6 i' m' hm' (by omega)
            have hread := readI256_eq_of_words
              (hq8_mem (lamAddr sb i' m' 0) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
              (hq8_mem (lamAddr sb i' m' 0 + 8) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
              (hq8_mem (lamAddr sb i' m' 0 + 16) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
              (hq8_mem (lamAddr sb i' m' 0 + 24) (by unfold lamAddr; omega) (by unfold lamAddr; omega))
            rw [hread, hm0_L i' m' hm' hi']
            by_cases his : i' = s_idx
            · rw [his]
              by_cases hmj : m' < j
              · rw [if_pos ⟨rfl, hmj⟩]
              · have hgt : j < m' := by omega
                rw [if_neg (by omega)]; exact (rowUpdate_bLam_gt B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ q hgt (his ▸ hm') hk.2).symm
            · rw [if_neg (by omega)]; exact (rowUpdate_bLam_lt B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ q hm' (Nat.lt_of_le_of_ne hi' his) hk.2).symm
        have hD_q8 : HasD q8 sb k G' := fun m hm => by
          rw [hD_eq m hm, readI256_eq_of_words
            (hq8_mem _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr lamAddr; omega)))
            (hq8_mem _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr lamAddr; omega)))
            (hq8_mem _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr lamAddr; omega)))
            (hq8_mem _ (by unfold dAddr; omega) (Or.inl (by unfold dAddr lamAddr; omega)))]
          exact hm0_D m hm
        have hB_q8 : HasB q8 k B' :=
          hm0_B.of_eq fun a h1 h2 => hq8_mem a (by omega) (Or.inl (by unfold lamAddr; omega))
        have hgs_q8 : ∀ l < k, gsNorm G' l ≤ (2 ^ 36 : ℚ) := fun l hl => by
          change (bD G' (l + 1) : ℚ) / (bD G' l : ℚ) ≤ (2 ^ 36 : ℚ)
          rw [hD_eq (l + 1) (by omega), hD_eq l (by omega)]; exact hgs l hl
        have hdl_q8 : ∀ i : Fin k, i.val ≠ s_idx → G' i i ≤ 2 ^ 37 := fun i hi => by
          have hne : i ≠ ⟨s_idx, hsk⟩ := fun h => hi (congrArg Fin.val h)
          have : G' i i = G i i := by simp only [G', G, gramMat, Matrix.of_apply, vdot, B', rowUpdate, hne, ite_false]
          rw [this]; exact hdl i hi
        have hred_lt' : ∀ i m : Nat, m < i → i < s_idx → |2 * bLam G' i m| ≤ bD G' (m + 1) := fun i m hmi hi => by
          rw [rowUpdate_bLam_lt B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ q hmi hi hk.2, hD_eq (m + 1) (by omega)]
          exact hred_lt i m hmi hi
        have hred_s' : ∀ m : Nat, j ≤ m → m < s_idx → |2 * bLam G' s_idx m| ≤ bD G' (m + 1) := fun m hjm hms => by
          rw [hD_eq (m + 1) (by omega)]
          by_cases heq : m = j
          · rw [heq]
            have hupd := rowUpdate_bLam_eq B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ hjs q j le_rfl hk.2
            have hsp := roundSym_spec (bLam G s_idx j) (bD G (j + 1)) hDj1_pos
            simpa [B', G', G, q] using (show |2 * bLam (gramMat (rowUpdate B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ q)) s_idx j| ≤ bD G (j + 1) by
              rw [hupd, if_neg (lt_irrefl _)]; exact hsp)
          · rw [rowUpdate_bLam_gt B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ q (Nat.lt_of_le_of_ne hjm (Ne.symm heq)) hms hk.2]
            exact hred_s m (by omega) hms
        have hlov' : ∀ u : Nat, 1 ≤ u → u < s_idx →
            3 * bD G' u ^ 2 ≤ 4 * (bD G' (u + 1) * bD G' (u - 1) + bLam G' u (u - 1) ^ 2) := fun u hu1 hus => by
          rw [hD_eq u (by omega), hD_eq (u + 1) (by omega), hD_eq (u - 1) (by omega),
            rowUpdate_bLam_lt B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ q (by omega) hus hk.2]
          exact hlov u hu1 hus
        have hlat' : SameRowLat B0 B' :=
          hlat.trans (sameRowLat_rowUpdate B (by intro h; have := congrArg Fin.val h; dsimp at this; omega) q)
        have hdet' : (Matrix.of B').det ^ 2 = (Matrix.of B0).det ^ 2 :=
          (det_rowUpdate B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ hjs q ⟨by omega, hk.2⟩).trans hdet_eq
        have hpot' : lllPot B' = lllPot B0 := (lllPot_rowUpdate B ⟨s_idx, hsk⟩ ⟨j, hjk⟩ hjs q hk.2).trans hpot
        have r_body := (((r_to59.thenDo (GuardedRunsLe.of_exact r_bpre)).thenDo r_bloop).thenDo
          ((GuardedRunsLe.of_exact r76).thenDo r_lloop)).thenDo r_sd_all
        obtain ⟨Bf, stf, r_rest, pstf, h19f, h23f, h24f, h25f, h26f, h27f, hBf, hDf, hLf, hlatf, hdetf, hpotf, hgsf, hdlf, hredf, hlovf⟩ :=
          ih B' q8 (by omega) pq8 ((hq8_keep .x19 (by simp)).trans h19) hq8_20
            ((hq8_keep .x23 (by simp)).trans h23) ((hq8_keep .x24 (by simp)).trans h24)
            ((hq8_keep .x25 (by simp)).trans h25) ((hq8_keep .x26 (by simp)).trans h26)
            ((hq8_keep .x27 (by simp)).trans h27)
            hB_q8 hD_q8 hL_q8 hlat' hdet' hpot' hgs_q8 hdl_q8 hG'_le hred_lt' hred_s' hlov'
        exact ⟨Bf, stf, (r_body.thenDo r_rest).mono (by omega) (by simp only [instructionCycles]; omega),
          pstf, h19f, h23f, h24f, h25f, h26f, h27f, hBf, hDf, hLf, hlatf, hdetf, hpotf, hgsf, hdlf, hredf, hlovf⟩
  obtain ⟨B, s', r, ps', h19', h23', h24', h25', h26', h27', hB', hD', hL', hlat', hdet', hpot', hgs', hdiag', hred', hlov'⟩ :=
    hloop s_idx B0 s le_rfl hpc hs3
      (by rw [hs4]; exact (show ∀ x : Nat, 1 ≤ x → x < 4 → BitVec.ofNat 64 (x - 1) = BitVec.ofInt 64 ((x : Int) - 1) from
        fun x h1 h4 => by interval_cases x <;> decide) s_idx hs1 (by omega))
      hs7 hs8 hs9 hs10 hs11 hB0 hD0 (fun i' m' hm' hi' => hL0 i' m' hm' (by omega) (Or.inl (by omega)))
      (SameRowLat.refl B0) rfl rfl hgs0 hdiag_lt
      (by simpa using hdiag0) hred0 (fun _ hm _ => by omega) hlov0
  exact ⟨B, s', r.mono (by omega) (by omega), ps', h19', h23', h24', h25', h26', h27',
    hB', hD', hL', hlat', hdet', hpot', hgs', hdiag', hred', hlov'⟩

/- Complete `sr_done` (`idx = 165..280`, ≤ 1,000 steps/cycles):
checks the exact integer Lovász condition `4 * (D[s+1]*D[s-1] + LAM[s][s-1]^2) ≥ 3 * D[s]^2`.
If it fails, swaps rows `s-1` and `s`, decrements `s` (clamped at `1`), and drops `lllPot` by `≤ 3/4`.
If it holds, advances `s := s + 1` and extends both size-reduction and Lovász invariants to `s`. -/

end HermiteSVP.Dim4
