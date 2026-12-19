import Submission.Dim4EnumDriverBase

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem getReg_exec_ld_ne_k4 (s : State) (rd rs1 : Reg) (off : BitVec 12) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.LD rd rs1 off)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_addi_ne_k4 (s : State) (rd rs1 : Reg) (imm : BitVec 12) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem mem_exec_addi_k4 (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_addi_k4 (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem pc_exec_sd_k4 (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).pc = s.pc + 4 := rfl
private theorem getReg_exec_sd_k4 (s : State) (rs1 rs2 : Reg) (off : BitVec 12) (r : Reg) :
    (execInstrBr s (.SD rs1 rs2 off)).getReg r = s.getReg r := rfl
private theorem mem_exec_ld_k4 (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_ld_k4 (s : State) (rd rs1 : Reg) (off : BitVec 12) :
    (execInstrBr s (.LD rd rs1 off)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_bge_k4 (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BGE rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_bge_k4 (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BGE rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem mem_exec_blt_k4 (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BLT rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_blt_k4 (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLT rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_x0_k4 (s : State) : s.getReg .x0 = 0#64 := rfl
private theorem rdW_of_mem_eq_k4 {s s' : State} (h : s'.mem = s.mem) (a : Nat) :
    rdW s' a = rdW s a := by simp only [rdW, MachineState.getMem, h]
private theorem bv64_toInt_ofInt_k4 (z : Int) (hlo : -2 ^ 63 ≤ z) (hhi : z < 2 ^ 63) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]; omega
private theorem pc_bge_344_330 :
    BitVec.ofNat 64 (4096 + 4 * 344) + signExtend13 (8136 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 330) := by decide
private theorem pc_blt_347_324 :
    BitVec.ofNat 64 (4096 + 4 * 347) + signExtend13 (8100 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 324) := by decide

private theorem k4_mid_iter {regions : MemoryRegions} {p sb v3 : Nat}
    {B : Fin 4 → Fin 4 → Int} {bx0 : Fin 4 → Int} {c2 w2 : Int}
    (mst : State) (mbx mx : Fin 4 → Int)
    (hsb : SbOk p 4 sb) (hB_lo : BBase + 128 ≤ sb) (hperm : DimPerms p 4 regions)
    (hv3 : v3 < 3) (hc2_bd : |c2| ≤ 1) (hw2_bd : |w2| ≤ 3)
    (hdet : (Matrix.of B).det ≠ 0) (hGbd : ∀ i j : Fin 4, |gramMat B i j| ≤ 2 ^ 37)
    (hDpos : ∀ m ≤ 4, 0 < bD (gramMat B) m) (hDbd : ∀ m, m ≤ 3 → m ≤ 4 → bD (gramMat B) m ≤ 2 ^ 108)
    (hred : ∀ i j : Nat, j < i → i < 4 → |2 * bLam (gramMat B) i j| ≤ bD (gramMat B) (j + 1))
    (mpc : mst.pc = BitVec.ofNat 64 (4096 + 4 * 330))
    (m20 : mst.getReg .x20 = BitVec.ofInt 64 w2)
    (m616 : rdW mst (sb + 616) = BitVec.ofInt 64 (c2 + 2))
    (m19 : mst.getReg .x19 = BitVec.ofNat 64 v3)
    (m26 : mst.getReg .x26 = BitVec.ofNat 64 4) (m27 : mst.getReg .x27 = BitVec.ofNat 64 sb)
    (m18 : mst.getReg .x18 = BitVec.ofInt 64 (qform (gramMat B) mbx))
    (mB : HasB mst 4 B) (mG : HasG mst sb 4 (gramMat B)) (mD : HasD mst sb 4 (gramMat B))
    (mL : HasLam mst sb 4 (gramMat B)) (mX : HasX mst sb 4 mx) (mBX : HasBestX mst sb 4 mbx)
    (mx3 : mx 3 = (v3 : Int))
    (mne : mbx ≠ 0) (mbd : ∀ j, |mbx j| ≤ 5) (mle : qform (gramMat B) mbx ≤ qform (gramMat B) bx0)
    (hbx0_le : qform (gramMat B) bx0 ≤ gramMat B 0 0) :
    let G := gramMat B
    ∃ (mbx' mx' : Fin 4 → Int) (b7 b8 : State),
      b8 = execInstrBr b7 (.BGE .x5 .x20 8136) ∧
      GuardedRunsLe regions image mst b7 51107 51107 ∧
      b7.pc = BitVec.ofNat 64 (4096 + 4 * 344) ∧
      GuardedRuns regions image b7 b8 1 1 ∧
      b7.getReg .x20 = BitVec.ofInt 64 (w2 + 1) ∧
      b7.getReg .x5 = BitVec.ofInt 64 (c2 + 2) ∧
      b7.getReg .x19 = BitVec.ofNat 64 v3 ∧
      b7.getReg .x18 = BitVec.ofInt 64 (qform G mbx') ∧
      rdW b7 (sb + 616) = BitVec.ofInt 64 (c2 + 2) ∧
      HasB b7 4 B ∧ HasG b7 sb 4 G ∧ HasD b7 sb 4 G ∧ HasLam b7 sb 4 G ∧
      HasX b7 sb 4 mx' ∧ HasBestX b7 sb 4 mbx' ∧
      mx' 3 = (v3 : Int) ∧ mbx' ≠ 0 ∧ (∀ j, |mbx' j| ≤ 5) ∧ qform G mbx' ≤ qform G mbx ∧
      (∀ y : Fin 4 → Int, y ≠ 0 → y 3 = (v3 : Int) → y 2 = w2 →
        |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 →
        y 0 = c0Of G y → qform G mbx' ≤ qform G y) ∧
      (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → b7.getReg r = mst.getReg r) := by
  intro G
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align; have hsbb := hsb.sb_eq
  have hw2_5 : |w2| ≤ 5 := by have := abs_le.mp hw2_bd; rw [abs_le]; constructor <;> omega
  obtain ⟨r330, q1, hq1, mX1, mm1⟩ :=
    step_store_x (regions := regions) (j := 2) hsb hperm (by decide) (by decide) rfl (by decide) mpc m27
      m20 hw2_5 mX dec_330
  let b1 := execInstrBr mst (.SD .x27 .x20 496)
  have hq1' : ∀ r : Reg, b1.getReg r = mst.getReg r := hq1
  have mm1' : ∀ a, a < 2 ^ 64 → a ≠ xAddr sb 2 → rdW b1 a = rdW mst a := mm1
  let mx2 := Function.update mx ⟨2, by decide⟩ w2
  have hc1_eq : roundSym (-(∑ t ∈ Finset.univ.filter (fun t : Fin 4 => 1 < t.val), bLam G t.val 1 * mx2 t)) (bD G 2) =
      roundSym (-(bLam G 2 1 * w2 + bLam G 3 1 * (v3 : Int))) (bD G 2) := by
    have hf : Finset.univ.filter (fun t : Fin 4 => (1 : Nat) < t.val) = {2, 3} := by decide
    rw [hf, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]; simp [mx2, mx3]
  set c1 := roundSym (-(bLam G 2 1 * w2 + bLam G 3 1 * (v3 : Int))) (bD G 2)
  have hc1_bd : |c1| ≤ 3 := by
    apply roundSym_abs_le_of_strict (hDpos 2 (by decide)) (by decide)
    have htri := abs_add_le (bLam G 2 1 * w2) (bLam G 3 1 * (v3 : Int))
    rw [abs_mul, abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ v3)] at htri
    have hr21 : 2 * |bLam G 2 1| ≤ bD G 2 := by simpa [abs_mul] using hred 2 1 (by decide) (by decide)
    have hr31 : 2 * |bLam G 3 1| ≤ bD G 2 := by simpa [abs_mul] using hred 3 1 (by decide) (by decide)
    have hm21 : (2 * |bLam G 2 1|) * |w2| ≤ bD G 2 * 3 :=
      mul_le_mul hr21 hw2_bd (abs_nonneg w2) (by linarith [hDpos 2 (by decide)])
    have hm31 : (2 * |bLam G 3 1|) * (v3 : Int) ≤ bD G 2 * 2 :=
      mul_le_mul hr31 (by omega) (by omega) (by linarith [hDpos 2 (by decide)])
    linarith [hDpos 2 (by decide)]
  obtain ⟨b2, rec1, q2, hb10, hq2, mm2⟩ :=
    call_enum_center (regions := regions) (j := 1) (idx := 331) b1 (by decide) (by decide) hsb hperm (by decide) q1 rfl (by decide)
      ((hq1' .x26).trans m26) ((hq1' .x27).trans m27)
      (mD.of_eq (by decide) fun a h1 h2 => mm1' a (by omega) (by unfold xAddr; omega))
      (mL.of_eq (by decide) fun a h1 h2 => mm1' a (by omega) (by unfold xAddr; omega))
      mX1 (hDpos 2 (by decide)) (hDbd 2 (by decide) (by decide)) (fun t ht htk => hred t 1 ht htk)
      (fun t ht => by fin_cases t <;> first | (dsimp at ht; omega) | exact hw2_5 | (simp [mx2, mx3]; omega))
      dec_331 dec_332
  rw [hc1_eq] at hb10
  let b3 := execInstrBr b2 (.ADDI .x21 .x10 4095)
  let b4 := execInstrBr b3 (.ADDI .x22 .x10 1)
  have q3 : b3.pc = BitVec.ofNat 64 (4096 + 4 * 334) := (pc_exec_addi_k4 ..).trans (b_pc_adv b2 333 q2)
  have q4 : b4.pc = BitVec.ofNat 64 (4096 + 4 * 335) := (pc_exec_addi_k4 ..).trans (b_pc_adv b3 334 q3)
  have r_set := (b_pure (regions := regions) b2 333 _ (by decide) q2 dec_333).thenDo
    (b_pure (regions := regions) b3 334 _ (by decide) q3 dec_334)
  have hb4_21 : b4.getReg .x21 = BitVec.ofInt 64 (c1 - 1) := by
    rw [getReg_exec_addi_ne_k4 _ _ _ _ (by decide), show b3.getReg .x21 = b2.getReg .x10 + signExtend12 4095 from gr_pc_eq (by decide),
      hb10, bv64_sext_4095', ← BitVec.ofInt_add]
    congr 1
  have hb4_22 : b4.getReg .x22 = BitVec.ofInt 64 (c1 + 1) := by
    have hb3_10 : b3.getReg .x10 = BitVec.ofInt 64 c1 := by rw [getReg_exec_addi_ne_k4 _ _ _ _ (by decide), hb10]
    rw [show b4.getReg .x22 = b3.getReg .x10 + signExtend12 1 from gr_pc_eq (by decide),
      hb3_10, bv64_sext_1', show (1#64 : Limb) = BitVec.ofInt 64 1 by decide, ← BitVec.ofInt_add]
  have hnum_hi : ∀ w1 : Int, |w1 - c1| ≤ 1 →
      2 * |∑ t ∈ Finset.univ.filter (fun t : Fin 4 => 0 < t.val),
            bLam G t.val 0 * Function.update mx2 ⟨1, by decide⟩ w1 t| < 11 * bD G 1 := by
    intro w1 hw1
    have hf : Finset.univ.filter (fun t : Fin 4 => (0 : Nat) < t.val) = {1, 2, 3} := by decide
    rw [hf, Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    simp only [show (1 : Fin 4) = ⟨1, by decide⟩ from rfl, Function.update_self,
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ ⟨1, by decide⟩),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ ⟨1, by decide⟩),
      show mx2 2 = w2 from by simp [mx2], show mx2 3 = (v3 : Int) from by simp [mx2, mx3]]
    have hr10 : 2 * |bLam G 1 0| ≤ bD G 1 := by simpa [abs_mul] using hred 1 0 (by decide) (by decide)
    have hr20 : 2 * |bLam G 2 0| ≤ bD G 1 := by simpa [abs_mul] using hred 2 0 (by decide) (by decide)
    have hr30 : 2 * |bLam G 3 0| ≤ bD G 1 := by simpa [abs_mul] using hred 3 0 (by decide) (by decide)
    have ht1 := abs_add_le (bLam G 1 0 * w1) (bLam G 2 0 * w2 + bLam G 3 0 * (v3 : Int))
    have ht2 := abs_add_le (bLam G 2 0 * w2) (bLam G 3 0 * (v3 : Int))
    rw [abs_mul] at ht1; rw [abs_mul, abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ v3)] at ht2
    have hw1' : |w1| ≤ 4 := by have := abs_le.mp hw1; have := abs_le.mp hc1_bd; rw [abs_le]; constructor <;> omega
    have hm10 : (2 * |bLam G 1 0|) * |w1| ≤ bD G 1 * 4 :=
      mul_le_mul hr10 hw1' (abs_nonneg w1) (by linarith [hDpos 1 (by decide)])
    have hm20 : (2 * |bLam G 2 0|) * |w2| ≤ bD G 1 * 3 :=
      mul_le_mul hr20 hw2_bd (abs_nonneg w2) (by linarith [hDpos 1 (by decide)])
    have hm30 : (2 * |bLam G 3 0|) * (v3 : Int) ≤ bD G 1 * 2 :=
      mul_le_mul hr30 (by omega) (by omega) (by linarith [hDpos 1 (by decide)])
    change 2 * |bLam G 1 0 * w1 + (bLam G 2 0 * w2 + bLam G 3 0 * (v3 : Int))| < 11 * bD G 1
    linarith [hDpos 1 (by decide)]
  have hmm_b4 : ∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW b4 a = rdW mst a := fun a ha ho => by
    rw [rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), mm2 a ha (by omega), mm1' a ha (by unfold xAddr; omega)]
  have hqr_b4 : ∀ r : Reg, r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
      b4.getReg r = mst.getReg r := fun r hr => by
    rw [getReg_exec_addi_ne_k4 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
      getReg_exec_addi_ne_k4 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
      hq2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp), hq1' r]
  obtain ⟨mbx', mx', b5, rin, q5, mB5, mG5, mD5, mL5, mX5, mBX5, mt5, mne5, mbd5, mle5, m18_5, mcov5, hqr5, hmm5⟩ :=
    run_x1_inner_loop (regions := regions) (idx := 335) b4 (by decide) hsb hB_lo hperm (by decide) q4
      (by decide) (by decide) dec_335 dec_336 dec_337 dec_338 dec_339 dec_340 dec_341
      hc1_bd hb4_21 hb4_22
      ((hqr_b4 .x26 (by simp)).trans m26) ((hqr_b4 .x27 (by simp)).trans m27)
      ((hqr_b4 .x18 (by simp)).trans m18)
      (mB.of_eq (fun a h1 h2 => hmm_b4 a (by omega) (Or.inl (by omega))))
      (mG.of_eq (by decide) (fun a h1 h2 => hmm_b4 a (by omega) (Or.inl (by omega))))
      (mD.of_eq (by decide) (fun a h1 h2 => hmm_b4 a (by omega) (Or.inl (by omega))))
      (mL.of_eq (by decide) (fun a h1 h2 => hmm_b4 a (by omega) (Or.inl (by omega))))
      (mX1.of_eq (by decide) (fun a h1 h2 => by rw [rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), mm2 a (by omega) (Or.inl (by omega))]; rfl))
      (mBX.of_eq (by decide) (fun a h1 h2 => by rw [rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), mm2 a (by omega) (Or.inl (by omega)), mm1' a (by omega) (by unfold xAddr; omega)]))
      hdet hGbd hDpos hDbd hred mne mbd (mle.trans hbx0_le)
      (fun t ht => by fin_cases t <;> first | (dsimp at ht; omega) | exact hw2_bd | (simp [mx2, mx3]; omega))
      hnum_hi
  let b6 := execInstrBr b5 (.ADDI .x20 .x20 1)
  let b7 := execInstrBr b6 (.LD .x5 .x27 616)
  let b8 := execInstrBr b7 (.BGE .x5 .x20 8136)
  have q6 : b6.pc = BitVec.ofNat 64 (4096 + 4 * 343) := (pc_exec_addi_k4 ..).trans (b_pc_adv b5 342 q5)
  have q7 : b7.pc = BitVec.ofNat 64 (4096 + 4 * 344) := (pc_exec_ld_k4 ..).trans (b_pc_adv b6 343 q6)
  have hb6_27 : b6.getReg .x27 = BitVec.ofNat 64 sb := by
    rw [getReg_exec_addi_ne_k4 _ _ _ _ (by decide), hqr5 .x27 (by simp), hqr_b4 .x27 (by simp), m27]
  have hb616 : b6.getReg .x27 + signExtend12 616 = BitVec.ofNat 64 (sb + 616) := by
    rw [hb6_27]; exact bv64_add_off sb 616 (by omega) (by decide)
  have r_tl := (b_pure (regions := regions) b5 342 _ (by decide) q5 dec_342).thenDo
    (GuardedRuns.step_ld (regions := regions) (by decide) q6 dec_343 hb616
      (by unfold MEMORY_BYTES; omega) (by omega)
      (by rw [hsbb]; exact hperm.scr_r 616 (by unfold SCRATCH_BYTES; omega) (by decide)))
  have r344 := b_pure (regions := regions) b7 344 _ (by decide) q7 dec_344
  have hb7_20 : b7.getReg .x20 = BitVec.ofInt 64 (w2 + 1) := by
    have h20_5 : b5.getReg .x20 = BitVec.ofInt 64 w2 := by
      rw [hqr5 .x20 (by simp), hqr_b4 .x20 (by simp), m20]
    rw [getReg_exec_ld_ne_k4 _ _ _ _ (by decide),
      show b6.getReg .x20 = b5.getReg .x20 + signExtend12 1 from gr_pc_eq (by decide),
      h20_5, bv64_sext_1', show (1#64 : Limb) = BitVec.ofInt 64 1 by decide, ← BitVec.ofInt_add]
  have hb7_616 : rdW b7 (sb + 616) = BitVec.ofInt 64 (c2 + 2) := by
    rw [rdW_of_mem_eq_k4 (mem_exec_ld_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..),
      hmm5 _ (by omega) (Or.inr (Or.inl rfl)), hmm_b4 _ (by omega) (Or.inr (Or.inl rfl)), m616]
  have hb7_5 : b7.getReg .x5 = BitVec.ofInt 64 (c2 + 2) := by
    rw [b_ld_val b6 .x5 .x27 616 (sb + 616) hb616 (by decide),
      rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..),
      hmm5 _ (by omega) (Or.inr (Or.inl rfl)), hmm_b4 _ (by omega) (Or.inr (Or.inl rfl)), m616]
  have hm7 : ∀ a, rdW b7 a = rdW b5 a := fun a => by
    rw [rdW_of_mem_eq_k4 (mem_exec_ld_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..)]
  have ht := ((((GuardedRunsLe.of_exact r330).thenDo rec1).thenDo (GuardedRunsLe.of_exact r_set)).thenDo rin).thenDo (GuardedRunsLe.of_exact r_tl)
  refine ⟨mbx', mx', b7, b8, rfl, ht.mono (by omega) (by simp only [instructionCycles]; omega), q7,
    by simpa only [instructionCycles] using r344,
    hb7_20, hb7_5,
    by rw [getReg_exec_ld_ne_k4 _ _ _ _ (by decide), getReg_exec_addi_ne_k4 _ _ _ _ (by decide), hqr5 .x19 (by simp), hqr_b4 .x19 (by simp), m19],
    by rw [getReg_exec_ld_ne_k4 _ _ _ _ (by decide), getReg_exec_addi_ne_k4 _ _ _ _ (by decide), m18_5],
    hb7_616,
    mB5.of_eq (fun a _ _ => hm7 a), mG5.of_eq (by decide) (fun a _ _ => hm7 a),
    mD5.of_eq (by decide) (fun a _ _ => hm7 a), mL5.of_eq (by decide) (fun a _ _ => hm7 a),
    mX5.of_eq (by decide) (fun a _ _ => hm7 a), mBX5.of_eq (by decide) (fun a _ _ => hm7 a),
    by rw [mt5 3 (by decide)]; simp [mx2, mx3],
    mne5, mbd5, mle5,
    fun y hy hy3 hy2 hy1 hyc => mcov5 y hy
      (fun t ht => by
        fin_cases t
        · dsimp at ht; omega
        · dsimp at ht; omega
        · simp [mx2, hy2]
        · simp [mx2]; rw [hy3, mx3])
      (by change |y 1 - c1| ≤ 1; simp only [c1]; rw [← hy2, ← hy3]; exact hy1) hyc,
    fun r hr => by
      rw [getReg_exec_ld_ne_k4 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide),
        getReg_exec_addi_ne_k4 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide),
        hqr5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp),
        hqr_b4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp)]⟩

theorem run_enum_k4 {regions : MemoryRegions} {p sb : Nat}
    {B : Fin 4 → Fin 4 → Int} {bx0 x0 : Fin 4 → Int}
    (s : State) (hsb : SbOk p 4 sb) (hB_lo : BBase + 128 ≤ sb) (hperm : DimPerms p 4 regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 323))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 4) (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hs2 : s.getReg .x18 = BitVec.ofInt 64 (qform (gramMat B) bx0))
    (hB : HasB s 4 B) (hG : HasG s sb 4 (gramMat B)) (hD : HasD s sb 4 (gramMat B))
    (hLam : HasLam s sb 4 (gramMat B)) (hX : HasX s sb 4 x0) (hBX : HasBestX s sb 4 bx0)
    (hdet : (Matrix.of B).det ≠ 0) (hGbd : ∀ i j : Fin 4, |gramMat B i j| ≤ 2 ^ 37)
    (hDpos : ∀ m ≤ 4, 0 < bD (gramMat B) m) (hDbd : ∀ m, m ≤ 3 → m ≤ 4 → bD (gramMat B) m ≤ 2 ^ 108)
    (hred : ∀ i j : Nat, j < i → i < 4 → |2 * bLam (gramMat B) i j| ≤ bD (gramMat B) (j + 1))
    (hbx0_ne : bx0 ≠ 0) (hbx0_bd : ∀ j, |bx0 j| ≤ 5) (hbx0_le : qform (gramMat B) bx0 ≤ gramMat B 0 0) :
    let G := gramMat B
    ∃ (bx : Fin 4 → Int) (s' : State),
      GuardedRunsLe regions image s s' 810000 810000 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 348) ∧
      HasB s' 4 B ∧ HasBestX s' sb 4 bx ∧ bx ≠ 0 ∧ (∀ j, |bx j| ≤ 5) ∧
      qform G bx ≤ qform G bx0 ∧
      (∀ y : Fin 4 → Int, y ≠ 0 → 0 ≤ y 3 → y 3 ≤ 2 →
        |y 2 - roundSym (-(bLam G 3 2 * y 3)) (bD G 3)| ≤ 2 →
        |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 →
        y 0 = c0Of G y → qform G bx ≤ qform G y) ∧
      (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s'.getReg r = s.getReg r) := by
  intro G
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align; have hsbb := hsb.sb_eq
  let s1 := execInstrBr s (.ADDI .x19 .x0 0)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 324) := (pc_exec_addi_k4 ..).trans (b_pc_adv s 323 hpc)
  have r323 := b_pure (regions := regions) s 323 _ (by decide) hpc dec_323
  -- Outer loop on `v3 ∈ {0, 1, 2}` (`rem = 3 - v3`)
  have houter : ∀ (rem v3 : Nat) (st : State) (bx x : Fin 4 → Int),
      3 - v3 = rem → v3 < 3 →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 324) →
      st.getReg .x19 = BitVec.ofNat 64 v3 →
      st.getReg .x26 = BitVec.ofNat 64 4 → st.getReg .x27 = BitVec.ofNat 64 sb →
      st.getReg .x18 = BitVec.ofInt 64 (qform G bx) →
      HasB st 4 B → HasG st sb 4 G → HasD st sb 4 G → HasLam st sb 4 G →
      HasX st sb 4 x → HasBestX st sb 4 bx →
      bx ≠ 0 → (∀ j, |bx j| ≤ 5) → qform G bx ≤ qform G bx0 →
      (∀ y : Fin 4 → Int, y ≠ 0 → 0 ≤ y 3 → y 3 < (v3 : Int) →
        |y 2 - roundSym (-(bLam G 3 2 * y 3)) (bD G 3)| ≤ 2 →
        |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 →
        y 0 = c0Of G y → qform G bx ≤ qform G y) →
      (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → st.getReg r = s.getReg r) →
      ∃ (bx' : Fin 4 → Int) (st' : State),
        GuardedRunsLe regions image st st' (rem * 268500) (rem * 268500) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 348) ∧
        HasB st' 4 B ∧ HasBestX st' sb 4 bx' ∧ bx' ≠ 0 ∧ (∀ j, |bx' j| ≤ 5) ∧
        qform G bx' ≤ qform G bx0 ∧
        (∀ y : Fin 4 → Int, y ≠ 0 → 0 ≤ y 3 → y 3 ≤ 2 →
          |y 2 - roundSym (-(bLam G 3 2 * y 3)) (bD G 3)| ≤ 2 →
          |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 →
          y 0 = c0Of G y → qform G bx' ≤ qform G y) ∧
        (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → st'.getReg r = s.getReg r) := by
    intro rem
    induction rem with
    | zero => intro v3 _ _ _ hrem hv3 _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
    | succ m ih =>
      intro v3 st bx x hrem hv3 hpc' h19 h26 h27 h18 hB' hG' hD' hL' hX' hBX' hne hbd hle hcov hreg
      have hv3_lt : v3 < 3 := by omega
      have h19_i : st.getReg .x19 = BitVec.ofInt 64 (v3 : Int) := by
        rw [h19]; apply BitVec.eq_of_toNat_eq; simp
      have hv3_bd : |(v3 : Int)| ≤ 5 := by rw [abs_of_nonneg (by omega)]; omega
      obtain ⟨r324, pa1, hr1, hX1, hm1⟩ :=
        step_store_x (regions := regions) (j := 3) hsb hperm (by decide) (by decide) rfl (by decide) hpc' h27 h19_i hv3_bd hX' dec_324
      let a1 := execInstrBr st (.SD .x27 .x19 504)
      have hr1' : ∀ r : Reg, a1.getReg r = st.getReg r := hr1
      have hm1' : ∀ a, a < 2 ^ 64 → a ≠ xAddr sb 3 → rdW a1 a = rdW st a := hm1
      let x3 := Function.update x ⟨3, by decide⟩ (v3 : Int)
      have hc2_eq : roundSym (-(∑ t ∈ Finset.univ.filter (fun t : Fin 4 => 2 < t.val), bLam G t.val 2 * x3 t)) (bD G 3) =
          roundSym (-(bLam G 3 2 * (v3 : Int))) (bD G 3) := by
        have hf : Finset.univ.filter (fun t : Fin 4 => (2 : Nat) < t.val) = {3} := by decide
        rw [hf, Finset.sum_singleton]; simp [x3]
      set c2 := roundSym (-(bLam G 3 2 * (v3 : Int))) (bD G 3)
      have hc2_bd : |c2| ≤ 1 := by
        apply roundSym_abs_le_of_strict (hDpos 3 (by decide)) (by decide)
        rw [abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ v3)]
        have hr32 : 2 * |bLam G 3 2| ≤ bD G 3 := by simpa [abs_mul] using hred 3 2 (by decide) (by decide)
        have hm32 : (2 * |bLam G 3 2|) * (v3 : Int) ≤ bD G 3 * 2 :=
          mul_le_mul hr32 (by omega) (by omega) (by linarith [hDpos 3 (by decide)])
        linarith [hDpos 3 (by decide)]
      obtain ⟨a2, rec2, pa2, ha10, hr2, hm2⟩ :=
        call_enum_center (regions := regions) (j := 2) (idx := 325) a1 (by decide) (by decide) hsb hperm (by decide) pa1 rfl (by decide)
          ((hr1' .x26).trans h26) ((hr1' .x27).trans h27)
          (hD'.of_eq (by decide) fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          (hL'.of_eq (by decide) fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          hX1 (hDpos 3 (by decide)) (hDbd 3 (by decide) (by decide)) (fun t ht htk => hred t 2 ht htk)
          (fun t ht => by fin_cases t <;> first | (dsimp at ht; omega) | (simp [x3]; omega))
          dec_325 dec_326
      rw [hc2_eq] at ha10
      -- 327..329: `s4 := c2 - 2; t0 := c2 + 2; sd t0, 616(s11)`
      let a3 := execInstrBr a2 (.ADDI .x20 .x10 4094)
      let a4 := execInstrBr a3 (.ADDI .x5 .x10 2)
      let a5 := execInstrBr a4 (.SD .x27 .x5 616)
      have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * 328) := (pc_exec_addi_k4 ..).trans (b_pc_adv a2 327 pa2)
      have pa4 : a4.pc = BitVec.ofNat 64 (4096 + 4 * 329) := (pc_exec_addi_k4 ..).trans (b_pc_adv a3 328 pa3)
      have pa5 : a5.pc = BitVec.ofNat 64 (4096 + 4 * 330) := (pc_exec_sd_k4 ..).trans (b_pc_adv a4 329 pa4)
      have ha4_27 : a4.getReg .x27 = BitVec.ofNat 64 sb := by
        rw [getReg_exec_addi_ne_k4 _ _ _ _ (by decide), getReg_exec_addi_ne_k4 _ _ _ _ (by decide), hr2 .x27 (by simp), hr1' .x27, h27]
      have ha616 : a4.getReg .x27 + signExtend12 616 = BitVec.ofNat 64 (sb + 616) := by
        rw [ha4_27]; exact bv64_add_off sb 616 (by omega) (by decide)
      have r_sv := ((b_pure (regions := regions) a2 327 _ (by decide) pa2 dec_327).thenDo
        (b_pure (regions := regions) a3 328 _ (by decide) pa3 dec_328)).thenDo
        (GuardedRuns.step_sd (regions := regions) (by decide) pa4 dec_329 ha616
          (by unfold MEMORY_BYTES; omega) (by omega)
          (by rw [hsbb]; exact hperm.scr_w 616 (by unfold SCRATCH_BYTES; omega) (by decide)))
      have ha5_20 : a5.getReg .x20 = BitVec.ofInt 64 (c2 - 2) := by
        rw [getReg_exec_sd_k4, getReg_exec_addi_ne_k4 _ _ _ _ (by decide),
          show a3.getReg .x20 = a2.getReg .x10 + signExtend12 4094 from gr_pc_eq (by decide),
          ha10, bv64_sext_4094', ← BitVec.ofInt_add]
        congr 1
      have ha5_616 : rdW a5 (sb + 616) = BitVec.ofInt 64 (c2 + 2) := by
        rw [rdW_exec_sd a4 .x27 .x5 616 (sb + 616) (sb + 616) ha616 (by omega) (by omega), ite_eq_left rfl]
        have ha3_10 : a3.getReg .x10 = BitVec.ofInt 64 c2 := by rw [getReg_exec_addi_ne_k4 _ _ _ _ (by decide), ha10]
        rw [show a4.getReg .x5 = a3.getReg .x10 + signExtend12 2 from gr_pc_eq (by decide),
          ha3_10, bv64_sext_2', show (2#64 : Limb) = BitVec.ofInt 64 2 by decide, ← BitVec.ofInt_add]
      have hm_a5 : ∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → a ≠ sb + 616 → rdW a5 a = rdW st a := fun a ha ho hne616 => by
        rw [rdW_exec_sd a4 .x27 .x5 616 (sb + 616) a ha616 (by omega) ha, ite_eq_right hne616,
          rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), hm2 a ha (by omega), hm1' a ha (by unfold xAddr; omega)]
      have hreg_a5 : ∀ r : Reg, r = .x18 ∨ r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
          a5.getReg r = st.getReg r := fun r hr => by
        rw [getReg_exec_sd_k4,
          getReg_exec_addi_ne_k4 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          getReg_exec_addi_ne_k4 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp), hr1' r]
      -- Middle loop on `v2 ∈ [c2 - 2, c2 + 2]` (`rem2 = 4..0`, 5 iters at `idx = 330..344`)
      have hmid : ∀ (rem2 : Nat) (mst : State) (mbx mx : Fin 4 → Int),
          rem2 ≤ 4 →
          mst.pc = BitVec.ofNat 64 (4096 + 4 * 330) →
          mst.getReg .x20 = BitVec.ofInt 64 (c2 + 2 - (rem2 : Int)) →
          rdW mst (sb + 616) = BitVec.ofInt 64 (c2 + 2) →
          mst.getReg .x19 = BitVec.ofNat 64 v3 →
          mst.getReg .x26 = BitVec.ofNat 64 4 → mst.getReg .x27 = BitVec.ofNat 64 sb →
          mst.getReg .x18 = BitVec.ofInt 64 (qform G mbx) →
          HasB mst 4 B → HasG mst sb 4 G → HasD mst sb 4 G → HasLam mst sb 4 G →
          HasX mst sb 4 mx → HasBestX mst sb 4 mbx →
          mx 3 = (v3 : Int) →
          mbx ≠ 0 → (∀ j, |mbx j| ≤ 5) → qform G mbx ≤ qform G bx0 →
          (∀ y : Fin 4 → Int, y ≠ 0 → y 3 = (v3 : Int) → c2 - 2 ≤ y 2 → y 2 < c2 + 2 - (rem2 : Int) →
            |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 →
            y 0 = c0Of G y → qform G mbx ≤ qform G y) →
          (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → mst.getReg r = s.getReg r) →
          ∃ (mbx' mx' : Fin 4 → Int) (mst' : State),
            GuardedRunsLe regions image mst mst' ((rem2 + 1) * 51108) ((rem2 + 1) * 51108) ∧
            mst'.pc = BitVec.ofNat 64 (4096 + 4 * 345) ∧
            HasB mst' 4 B ∧ HasG mst' sb 4 G ∧ HasD mst' sb 4 G ∧ HasLam mst' sb 4 G ∧
            HasX mst' sb 4 mx' ∧ HasBestX mst' sb 4 mbx' ∧
            mst'.getReg .x19 = BitVec.ofNat 64 v3 ∧
            mst'.getReg .x18 = BitVec.ofInt 64 (qform G mbx') ∧
            mbx' ≠ 0 ∧ (∀ j, |mbx' j| ≤ 5) ∧ qform G mbx' ≤ qform G mbx ∧
            (∀ y : Fin 4 → Int, y ≠ 0 → y 3 = (v3 : Int) → |y 2 - c2| ≤ 2 →
              |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 →
              y 0 = c0Of G y → qform G mbx' ≤ qform G y) ∧
            (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → mst'.getReg r = s.getReg r) := by
        intro rem2
        induction rem2 with
        | zero =>
          intro mst mbx mx _ mpc m20 m616 m19 m26 m27 m18 mB mG mD mL mX mBX mx3 mne mbd mle mcov mreg
          have hw2_bd : |c2 + 2| ≤ 3 := by have := abs_le.mp hc2_bd; rw [abs_le]; constructor <;> omega
          have h20' : mst.getReg .x20 = BitVec.ofInt 64 (c2 + 2) := by simpa using m20
          obtain ⟨mbx', mx', b7, b8, hb8, hrun, q7, r344, hb7_20, hb7_5, hb7_19, hb7_18, hb7_616,
            mB7, mG7, mD7, mL7, mX7, mBX7, mx'3, mne', mbd', mle', mcov_w, hr7⟩ :=
            k4_mid_iter (regions := regions) mst mbx mx hsb hB_lo hperm hv3_lt hc2_bd hw2_bd
              hdet hGbd hDpos hDbd hred mpc h20' m616 m19 m26 m27 m18 mB mG mD mL mX mBX mx3 mne mbd mle hbx0_le
          have hslt : (b7.getReg .x5).slt (b7.getReg .x20) = true := by
            simp only [BitVec.slt, hb7_5, hb7_20, decide_eq_true_eq]
            rw [bv64_toInt_ofInt_k4 _ (by have := abs_le.mp hc2_bd; omega) (by have := abs_le.mp hc2_bd; omega),
              bv64_toInt_ofInt_k4 _ (by have := abs_le.mp hc2_bd; omega) (by have := abs_le.mp hc2_bd; omega)]
            omega
          have q8 : b8.pc = BitVec.ofNat 64 (4096 + 4 * 345) := by
            rw [hb8]; dsimp only [execInstrBr, MachineState.setPC]; rw [ite_eq_right (not_not.mpr hslt)]
            exact b_pc_adv b7 344 q7
          have hm8 : ∀ a, rdW b8 a = rdW b7 a := fun a => by rw [hb8]; exact rdW_of_mem_eq_k4 (mem_exec_bge_k4 ..) a
          have hcov' : ∀ y : Fin 4 → Int, y ≠ 0 → y 3 = (v3 : Int) → |y 2 - c2| ≤ 2 →
              |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 →
              y 0 = c0Of G y → qform G mbx' ≤ qform G y := by
            intro y hy hy3 hy2 hy1 hyc
            have h2b := abs_le.mp hy2
            by_cases hlt : y 2 < c2 + 2
            · exact mle'.trans (mcov y hy hy3 (by omega) (by simpa using hlt) hy1 hyc)
            · exact mcov_w y hy hy3 (by omega) hy1 hyc
          have htot : GuardedRunsLe regions image mst b8 51108 51108 :=
            (hrun.thenDo (GuardedRunsLe.of_exact r344)).mono (by omega) (by omega)
          exact ⟨mbx', mx', b8, htot, q8,
            mB7.of_eq (fun a _ _ => hm8 a), mG7.of_eq (by decide) (fun a _ _ => hm8 a),
            mD7.of_eq (by decide) (fun a _ _ => hm8 a), mL7.of_eq (by decide) (fun a _ _ => hm8 a),
            mX7.of_eq (by decide) (fun a _ _ => hm8 a), mBX7.of_eq (by decide) (fun a _ _ => hm8 a),
            by rw [hb8, getReg_exec_bge_k4, hb7_19],
            by rw [hb8, getReg_exec_bge_k4, hb7_18],
            mne', mbd', mle', hcov',
            fun r hr => by rw [hb8, getReg_exec_bge_k4, hr7 r hr]; exact mreg r hr⟩
        | succ r2 ih2 =>
          intro mst mbx mx hrem2 mpc m20 m616 m19 m26 m27 m18 mB mG mD mL mX mBX mx3 mne mbd mle mcov mreg
          set w2 : Int := c2 + 2 - ((r2 + 1 : Nat) : Int)
          have hw2_bd : |w2| ≤ 3 := by have := abs_le.mp hc2_bd; rw [abs_le]; constructor <;> omega
          obtain ⟨mbx', mx', b7, b8, hb8, hrun, q7, r344, hb7_20, hb7_5, hb7_19, hb7_18, hb7_616,
            mB7, mG7, mD7, mL7, mX7, mBX7, mx'3, mne', mbd', mle', mcov_w, hr7⟩ :=
            k4_mid_iter (regions := regions) mst mbx mx hsb hB_lo hperm hv3_lt hc2_bd hw2_bd
              hdet hGbd hDpos hDbd hred mpc m20 m616 m19 m26 m27 m18 mB mG mD mL mX mBX mx3 mne mbd mle hbx0_le
          have hw2_step : w2 + 1 = c2 + 2 - (r2 : Int) := by omega
          have hge : ¬((b7.getReg .x5).slt (b7.getReg .x20) = true) := by
            simp only [BitVec.slt, hb7_5, hb7_20, decide_eq_true_eq]
            rw [bv64_toInt_ofInt_k4 _ (by have := abs_le.mp hc2_bd; omega) (by have := abs_le.mp hc2_bd; omega),
              bv64_toInt_ofInt_k4 _ (by have := abs_le.mp hc2_bd; omega) (by have := abs_le.mp hc2_bd; omega)]
            omega
          have q8 : b8.pc = BitVec.ofNat 64 (4096 + 4 * 330) := by
            rw [hb8]; dsimp only [execInstrBr, MachineState.setPC]; rw [ite_eq_left hge, q7]; exact pc_bge_344_330
          have hm8 : ∀ a, rdW b8 a = rdW b7 a := fun a => by rw [hb8]; exact rdW_of_mem_eq_k4 (mem_exec_bge_k4 ..) a
          have hb8_r : ∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → b8.getReg r = s.getReg r := fun r hr => by
            rw [hb8, getReg_exec_bge_k4, hr7 r hr]; exact mreg r hr
          have hcov' : ∀ y : Fin 4 → Int, y ≠ 0 → y 3 = (v3 : Int) → c2 - 2 ≤ y 2 → y 2 < c2 + 2 - (r2 : Int) →
              |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 →
              y 0 = c0Of G y → qform G mbx' ≤ qform G y := by
            intro y hy hy3 hyl hyu hy1 hyc
            by_cases hlt : y 2 < w2
            · exact mle'.trans (mcov y hy hy3 hyl hlt hy1 hyc)
            · exact mcov_w y hy hy3 (by omega) hy1 hyc
          obtain ⟨mbx'', mx'', mst', r_rest, pmst', mBf, mGf, mDf, mLf, mXf, mBXf, m19f, m18f, mnef, mbdf, mlef, mcovf, hregf⟩ :=
            ih2 b8 mbx' mx' (by omega) q8
              (by rw [hb8, getReg_exec_bge_k4, hb7_20, hw2_step])
              (by rw [hm8, hb7_616])
              (by rw [hb8, getReg_exec_bge_k4, hb7_19])
              ((hb8_r .x26 (by simp)).trans hs10) ((hb8_r .x27 (by simp)).trans hs11)
              (by rw [hb8, getReg_exec_bge_k4, hb7_18])
              (mB7.of_eq (fun a _ _ => hm8 a)) (mG7.of_eq (by decide) (fun a _ _ => hm8 a))
              (mD7.of_eq (by decide) (fun a _ _ => hm8 a)) (mL7.of_eq (by decide) (fun a _ _ => hm8 a))
              (mX7.of_eq (by decide) (fun a _ _ => hm8 a)) (mBX7.of_eq (by decide) (fun a _ _ => hm8 a))
              mx'3 mne' mbd' (mle'.trans mle) hcov' hb8_r
          have htot : GuardedRunsLe regions image mst b8 51108 51108 :=
            (hrun.thenDo (GuardedRunsLe.of_exact r344)).mono (by omega) (by omega)
          exact ⟨mbx'', mx'', mst', (htot.thenDo r_rest).mono (by omega) (by omega),
            pmst', mBf, mGf, mDf, mLf, mXf, mBXf, m19f, m18f, mnef, mbdf, mlef.trans mle', mcovf, hregf⟩
      obtain ⟨bx', x', a6, rmid, pa6, hB6, hG6, hD6, hL6, hX6, hBX6, h19_6, h18_6, hne6, hbd6, hle6, hcov6, hr6⟩ :=
        hmid 4 a5 bx x3 (by omega) pa5 (by rw [show c2 + 2 - ((4 : Nat) : Int) = c2 - 2 by push_cast; ring]; exact ha5_20) ha5_616
          ((hreg_a5 .x19 (by simp)).trans ((hr1' .x19).trans h19))
          ((hreg_a5 .x26 (by simp)).trans ((hr1' .x26).trans h26))
          ((hreg_a5 .x27 (by simp)).trans ((hr1' .x27).trans h27))
          ((hreg_a5 .x18 (by simp)).trans ((hr1' .x18).trans h18))
          (hB'.of_eq (fun a h1 h2 => hm_a5 a (by omega) (Or.inl (by omega)) (by omega)))
          (hG'.of_eq (by decide) (fun a h1 h2 => hm_a5 a (by omega) (Or.inl (by omega)) (by omega)))
          (hD'.of_eq (by decide) (fun a h1 h2 => hm_a5 a (by omega) (Or.inl (by omega)) (by omega)))
          (hL'.of_eq (by decide) (fun a h1 h2 => hm_a5 a (by omega) (Or.inl (by omega)) (by omega)))
          (hX1.of_eq (by decide) (fun a h1 h2 => by
            rw [rdW_exec_sd a4 .x27 .x5 616 (sb + 616) a ha616 (by omega) (by omega), ite_eq_right (by omega),
              rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), hm2 a (by omega) (Or.inl (by omega))]; rfl))
          (hBX'.of_eq (by decide) (fun a h1 h2 => by
            rw [rdW_exec_sd a4 .x27 .x5 616 (sb + 616) a ha616 (by omega) (by omega), ite_eq_right (by omega),
              rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), hm2 a (by omega) (Or.inl (by omega)), hm1' a (by omega) (by unfold xAddr; omega)]))
          (by simp [x3]) hne hbd hle (fun _ _ _ h1 h2 _ _ => by omega)
          (fun r hr => (hreg_a5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp)).trans ((hr1' r).trans (hreg r hr)))
      -- 345..347: s3 := s3 + 1; t0 := 3; blt s3, t0, 8100 (back to 324 or fall through to 348)
      let a7 := execInstrBr a6 (.ADDI .x19 .x19 1)
      let a8 := execInstrBr a7 (.ADDI .x5 .x0 3)
      let a9 := execInstrBr a8 (.BLT .x19 .x5 8100)
      have pa7 : a7.pc = BitVec.ofNat 64 (4096 + 4 * 346) := (pc_exec_addi_k4 ..).trans (b_pc_adv a6 345 pa6)
      have pa8 : a8.pc = BitVec.ofNat 64 (4096 + 4 * 347) := (pc_exec_addi_k4 ..).trans (b_pc_adv a7 346 pa7)
      have r_tl := ((b_pure (regions := regions) a6 345 _ (by decide) pa6 dec_345).thenDo
        (b_pure (regions := regions) a7 346 _ (by decide) pa7 dec_346)).thenDo
        (b_pure (regions := regions) a8 347 _ (by decide) pa8 dec_347)
      have ha8_19 : a8.getReg .x19 = BitVec.ofNat 64 (v3 + 1) := by
        rw [getReg_exec_addi_ne_k4 _ _ _ _ (by decide), show a7.getReg .x19 = a6.getReg .x19 + signExtend12 1 from gr_pc_eq (by decide),
          h19_6, bv64_sext_1']
        exact (BitVec.ofNat_add v3 1).symm
      have ha8_5 : a8.getReg .x5 = BitVec.ofNat 64 3 := by
        rw [show a8.getReg .x5 = a7.getReg .x0 + signExtend12 3 from gr_pc_eq (by decide), getReg_x0_k4]
        decide
      have hcov' : ∀ y : Fin 4 → Int, y ≠ 0 → 0 ≤ y 3 → y 3 < (v3 + 1 : Nat) →
          |y 2 - roundSym (-(bLam G 3 2 * y 3)) (bD G 3)| ≤ 2 →
          |y 1 - roundSym (-(bLam G 2 1 * y 2 + bLam G 3 1 * y 3)) (bD G 2)| ≤ 1 →
          y 0 = c0Of G y → qform G bx' ≤ qform G y := by
        intro y hy hy0 hy3 hy2 hy1 hyc
        by_cases hlt : y 3 < (v3 : Int)
        · exact hle6.trans (hcov y hy hy0 hlt hy2 hy1 hyc)
        · have hy3_eq : y 3 = (v3 : Int) := by omega
          exact hcov6 y hy hy3_eq (by simpa [hy3_eq] using hy2) hy1 hyc
      have hr9 : ∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → a9.getReg r = s.getReg r := by
        intro r hr
        rw [getReg_exec_blt_k4,
          getReg_exec_addi_ne_k4 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide),
          getReg_exec_addi_ne_k4 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)]
        exact hr6 r hr
      have hm9 : ∀ a, rdW a9 a = rdW a6 a := fun a => by
        rw [rdW_of_mem_eq_k4 (mem_exec_blt_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..), rdW_of_mem_eq_k4 (mem_exec_addi_k4 ..)]
      have ht : GuardedRunsLe regions image st a9 268049 268049 :=
        (((((GuardedRunsLe.of_exact r324).thenDo rec2).thenDo (GuardedRunsLe.of_exact r_sv)).thenDo rmid).thenDo (GuardedRunsLe.of_exact r_tl)).mono
          (by omega) (by simp only [instructionCycles]; omega)
      cases m with
      | zero =>
        have hv3_eq : v3 = 2 := by omega
        have hnotlt : ¬((a8.getReg .x19).slt (a8.getReg .x5) = true) := by rw [ha8_19, ha8_5, hv3_eq]; decide
        have pa9 : a9.pc = BitVec.ofNat 64 (4096 + 4 * 348) := by
          dsimp only [a9, execInstrBr, MachineState.setPC]; rw [ite_eq_right hnotlt]; exact b_pc_adv a8 347 pa8
        exact ⟨bx', a9, ht.mono (by omega) (by omega), pa9,
          hB6.of_eq (fun a _ _ => hm9 a), hBX6.of_eq (by decide) (fun a _ _ => hm9 a), hne6, hbd6, hle6.trans hle,
          fun y hy hy0 hy3 hy2 hy1 hyc => hcov' y hy hy0 (by omega) hy2 hy1 hyc, hr9⟩
      | succ m' =>
        have hv3_lt2 : v3 < 2 := by omega
        have hslt : (a8.getReg .x19).slt (a8.getReg .x5) = true := by
          rw [ha8_19, ha8_5]; interval_cases v3 <;> decide
        have pa9 : a9.pc = BitVec.ofNat 64 (4096 + 4 * 324) := by
          dsimp only [a9, execInstrBr, MachineState.setPC]; rw [ite_eq_left hslt, pa8]; exact pc_blt_347_324
        obtain ⟨bx'', st', r_rest, pst', hBf, hBXf, hnef, hbdf, hlef, hcovf, hregf⟩ :=
          ih (v3 + 1) a9 bx' x' (by omega) (by omega) pa9
            ((getReg_exec_blt_k4 ..).trans ha8_19)
            (hr9 .x26 (by simp) |>.trans hs10) (hr9 .x27 (by simp) |>.trans hs11)
            (by rw [getReg_exec_blt_k4, getReg_exec_addi_ne_k4 _ _ _ _ (by decide), getReg_exec_addi_ne_k4 _ _ _ _ (by decide)]; exact h18_6)
            (hB6.of_eq (fun a _ _ => hm9 a)) (hG6.of_eq (by decide) (fun a _ _ => hm9 a))
            (hD6.of_eq (by decide) (fun a _ _ => hm9 a)) (hL6.of_eq (by decide) (fun a _ _ => hm9 a))
            (hX6.of_eq (by decide) (fun a _ _ => hm9 a)) (hBX6.of_eq (by decide) (fun a _ _ => hm9 a))
            hne6 hbd6 (hle6.trans hle) hcov' hr9
        exact ⟨bx'', st', (ht.thenDo r_rest).mono (by omega) (by omega),
          pst', hBf, hBXf, hnef, hbdf, hlef, hcovf, hregf⟩
  have hs1_mem : s1.mem = s.mem := mem_exec_addi_k4 ..
  obtain ⟨bx, s', r, ps', hB', hBX', hne', hbd', hle', hcov', hr'⟩ :=
    houter 3 0 s1 bx0 x0 rfl (by omega) p1
      (by rw [show s1.getReg .x19 = s.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0_k4]; decide)
      (by rw [getReg_exec_addi_ne_k4 _ _ _ _ (by decide)]; exact hs10)
      (by rw [getReg_exec_addi_ne_k4 _ _ _ _ (by decide)]; exact hs11)
      (by rw [getReg_exec_addi_ne_k4 _ _ _ _ (by decide)]; exact hs2)
      (hB.of_eq fun a _ _ => rdW_of_mem_eq_k4 hs1_mem a)
      (hG.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k4 hs1_mem a)
      (hD.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k4 hs1_mem a)
      (hLam.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k4 hs1_mem a)
      (hX.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k4 hs1_mem a)
      (hBX.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k4 hs1_mem a)
      hbx0_ne hbx0_bd le_rfl (fun _ _ h0 h1 _ _ _ => by omega)
      (fun r hr => by rw [getReg_exec_addi_ne_k4 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)])
  exact ⟨bx, s', ((GuardedRunsLe.of_exact r323).thenDo r).mono (by omega) (by simp only [instructionCycles]; omega),
    ps', hB', hBX', hne', hbd', hle', hcov', hr'⟩

end HermiteSVP.Dim4
