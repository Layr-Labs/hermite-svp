import Submission.Dim4EnumDriverBase

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem getReg_exec_addi_ne_k3 (s : State) (rd rs1 : Reg) (imm : BitVec 12) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem mem_exec_addi_k3 (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_addi_k3 (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_blt_k3 (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BLT rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_blt_k3 (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLT rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem mem_exec_jal_k3 (s : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr s (.JAL rd imm)).mem = s.mem := by cases rd <;> rfl
private theorem getReg_exec_jal_x0_k3 (s : State) (imm : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := rfl
private theorem getReg_x0_k3 (s : State) : s.getReg .x0 = 0#64 := rfl
private theorem rdW_of_mem_eq_k3 {s s' : State} (h : s'.mem = s.mem) (a : Nat) :
    rdW s' a = rdW s a := by simp only [rdW, MachineState.getMem, h]
private theorem pc_blt_321_307 :
    BitVec.ofNat 64 (4096 + 4 * 321) + signExtend13 (8136 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 307) := by decide
private theorem pc_jal_322_348 :
    BitVec.ofNat 64 (4096 + 4 * 322) + signExtend21 (104 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 348) := by decide

theorem run_enum_k3 {regions : MemoryRegions} {p sb : Nat}
    {B : Fin 3 → Fin 3 → Int} {bx0 x0 : Fin 3 → Int}
    (s : State) (hsb : SbOk p 3 sb) (hB_lo : BBase + 8 * (3 * 3) ≤ sb) (hperm : DimPerms p 3 regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 306))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 3) (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hs2 : s.getReg .x18 = BitVec.ofInt 64 (qform (gramMat B) bx0))
    (hB : HasB s 3 B) (hG : HasG s sb 3 (gramMat B)) (hD : HasD s sb 3 (gramMat B))
    (hLam : HasLam s sb 3 (gramMat B)) (hX : HasX s sb 3 x0) (hBX : HasBestX s sb 3 bx0)
    (hdet : (Matrix.of B).det ≠ 0) (hGbd : ∀ i j : Fin 3, |gramMat B i j| ≤ 2 ^ 37)
    (hDpos : ∀ m ≤ 3, 0 < bD (gramMat B) m) (hDbd : ∀ m, m ≤ 3 → m ≤ 3 → bD (gramMat B) m ≤ 2 ^ 108)
    (hred : ∀ i j : Nat, j < i → i < 3 → |2 * bLam (gramMat B) i j| ≤ bD (gramMat B) (j + 1))
    (hbx0_ne : bx0 ≠ 0) (hbx0_bd : ∀ j, |bx0 j| ≤ 5) (hbx0_le : qform (gramMat B) bx0 ≤ gramMat B 0 0) :
    let G := gramMat B
    ∃ (bx : Fin 3 → Int) (s' : State),
      GuardedRunsLe regions image s s' 156000 156000 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 348) ∧
      HasB s' 3 B ∧ HasBestX s' sb 3 bx ∧ bx ≠ 0 ∧ (∀ j, |bx j| ≤ 5) ∧
      qform G bx ≤ qform G bx0 ∧
      (∀ y : Fin 3 → Int, y ≠ 0 → 0 ≤ y 2 → y 2 ≤ 2 →
        |y 1 - roundSym (-(bLam G 2 1 * y 2)) (bD G 2)| ≤ 1 →
        y 0 = c0Of G y → qform G bx ≤ qform G y) ∧
      (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s'.getReg r = s.getReg r) := by
  intro G
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  let s1 := execInstrBr s (.ADDI .x19 .x0 0)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 307) := (pc_exec_addi_k3 ..).trans (b_pc_adv s 306 hpc)
  have r306 := b_pure (regions := regions) s 306 _ (by decide) hpc dec_306
  have hloop : ∀ (rem v2 : Nat) (st : State) (bx x : Fin 3 → Int),
      3 - v2 = rem → v2 < 3 →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 307) →
      st.getReg .x19 = BitVec.ofNat 64 v2 →
      st.getReg .x26 = BitVec.ofNat 64 3 → st.getReg .x27 = BitVec.ofNat 64 sb →
      st.getReg .x18 = BitVec.ofInt 64 (qform G bx) →
      HasB st 3 B → HasG st sb 3 G → HasD st sb 3 G → HasLam st sb 3 G →
      HasX st sb 3 x → HasBestX st sb 3 bx →
      bx ≠ 0 → (∀ j, |bx j| ≤ 5) → qform G bx ≤ qform G bx0 →
      (∀ y : Fin 3 → Int, y ≠ 0 → 0 ≤ y 2 → y 2 < (v2 : Int) →
        |y 1 - roundSym (-(bLam G 2 1 * y 2)) (bD G 2)| ≤ 1 →
        y 0 = c0Of G y → qform G bx ≤ qform G y) →
      (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → st.getReg r = s.getReg r) →
      ∃ (bx' : Fin 3 → Int) (st' : State),
        GuardedRunsLe regions image st st' (rem * 51200 + 1) (rem * 51200 + 1) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 348) ∧
        HasB st' 3 B ∧ HasBestX st' sb 3 bx' ∧ bx' ≠ 0 ∧ (∀ j, |bx' j| ≤ 5) ∧
        qform G bx' ≤ qform G bx0 ∧
        (∀ y : Fin 3 → Int, y ≠ 0 → 0 ≤ y 2 → y 2 ≤ 2 →
          |y 1 - roundSym (-(bLam G 2 1 * y 2)) (bD G 2)| ≤ 1 →
          y 0 = c0Of G y → qform G bx' ≤ qform G y) ∧
        (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → st'.getReg r = s.getReg r) := by
    intro rem
    induction rem with
    | zero => intro v2 _ _ _ hrem hv2 _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
    | succ m ih =>
      intro v2 st bx x hrem hv2 hpc' h19 h26 h27 h18 hB' hG' hD' hL' hX' hBX' hne hbd hle hcov hreg
      have hv2_lt : v2 < 3 := by omega
      have h19_i : st.getReg .x19 = BitVec.ofInt 64 (v2 : Int) := by
        rw [h19]; apply BitVec.eq_of_toNat_eq; simp
      have hv2_bd : |(v2 : Int)| ≤ 5 := by rw [abs_of_nonneg (by omega)]; omega
      obtain ⟨r307, pa1, hr1, hX1, hm1⟩ :=
        step_store_x (regions := regions) (j := 2) hsb hperm (by decide) (by decide) rfl (by decide) hpc' h27 h19_i hv2_bd hX' dec_307
      let a1 := execInstrBr st (.SD .x27 .x19 496)
      have hr1' : ∀ r : Reg, a1.getReg r = st.getReg r := hr1
      have hm1' : ∀ a, a < 2 ^ 64 → a ≠ xAddr sb 2 → rdW a1 a = rdW st a := hm1
      let x2 := Function.update x ⟨2, by decide⟩ (v2 : Int)
      have hc1_eq : roundSym (-(∑ t ∈ Finset.univ.filter (fun t : Fin 3 => 1 < t.val), bLam G t.val 1 * x2 t)) (bD G 2) =
          roundSym (-(bLam G 2 1 * (v2 : Int))) (bD G 2) := by
        have hf : Finset.univ.filter (fun t : Fin 3 => (1 : Nat) < t.val) = {2} := by decide
        rw [hf, Finset.sum_singleton]; simp [x2]
      set c1 := roundSym (-(bLam G 2 1 * (v2 : Int))) (bD G 2)
      have hc1_bd : |c1| ≤ 1 := by
        apply roundSym_abs_le_of_strict (hDpos 2 (by decide)) (by decide)
        rw [abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ v2)]
        have hr21 : 2 * |bLam G 2 1| ≤ bD G 2 := by simpa [abs_mul] using hred 2 1 (by decide) (by decide)
        have hmul : (2 * |bLam G 2 1|) * (v2 : Int) ≤ bD G 2 * 2 :=
          mul_le_mul hr21 (by omega) (by omega) (by linarith [hDpos 2 (by decide)])
        linarith [hDpos 2 (by decide)]
      obtain ⟨a2, rec1, pa2, ha10, hr2, hm2⟩ :=
        call_enum_center (regions := regions) (j := 1) (idx := 308) a1 (by decide) (by decide) hsb hperm (by decide) pa1 rfl (by decide)
          ((hr1' .x26).trans h26) ((hr1' .x27).trans h27)
          (hD'.of_eq (by decide) fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          (hL'.of_eq (by decide) fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          hX1 (hDpos 2 (by decide)) (hDbd 2 (by decide) (by decide)) (fun t ht htk => hred t 1 ht htk)
          (fun t ht => by fin_cases t <;> first | (dsimp at ht; omega) | (simp [x2]; omega))
          dec_308 dec_309
      rw [hc1_eq] at ha10
      let a3 := execInstrBr a2 (.ADDI .x21 .x10 4095)
      let a4 := execInstrBr a3 (.ADDI .x22 .x10 1)
      have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * 311) := (pc_exec_addi_k3 ..).trans (b_pc_adv a2 310 pa2)
      have pa4 : a4.pc = BitVec.ofNat 64 (4096 + 4 * 312) := (pc_exec_addi_k3 ..).trans (b_pc_adv a3 311 pa3)
      have r_set := (b_pure (regions := regions) a2 310 _ (by decide) pa2 dec_310).thenDo
        (b_pure (regions := regions) a3 311 _ (by decide) pa3 dec_311)
      have ha4_21 : a4.getReg .x21 = BitVec.ofInt 64 (c1 - 1) := by
        rw [getReg_exec_addi_ne_k3 _ _ _ _ (by decide), show a3.getReg .x21 = a2.getReg .x10 + signExtend12 4095 from gr_pc_eq (by decide),
          ha10, bv64_sext_4095', ← BitVec.ofInt_add]
        congr 1
      have ha4_22 : a4.getReg .x22 = BitVec.ofInt 64 (c1 + 1) := by
        have ha3_10 : a3.getReg .x10 = BitVec.ofInt 64 c1 := by
          rw [getReg_exec_addi_ne_k3 _ _ _ _ (by decide), ha10]
        rw [show a4.getReg .x22 = a3.getReg .x10 + signExtend12 1 from gr_pc_eq (by decide),
          ha3_10, bv64_sext_1', show (1#64 : Limb) = BitVec.ofInt 64 1 by decide, ← BitVec.ofInt_add]
      have hnum_hi : ∀ w1 : Int, |w1 - c1| ≤ 1 →
          2 * |∑ t ∈ Finset.univ.filter (fun t : Fin 3 => 0 < t.val),
                bLam G t.val 0 * Function.update x2 ⟨1, by decide⟩ w1 t| < 11 * bD G 1 := by
        intro w1 hw1
        have hf : Finset.univ.filter (fun t : Fin 3 => (0 : Nat) < t.val) = {1, 2} := by decide
        rw [hf, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        simp only [show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, Function.update_self,
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ ⟨1, by decide⟩),
          show x2 2 = (v2 : Int) from by simp [x2]]
        have hr10 : 2 * |bLam G 1 0| ≤ bD G 1 := by simpa [abs_mul] using hred 1 0 (by decide) (by decide)
        have hr20 : 2 * |bLam G 2 0| ≤ bD G 1 := by simpa [abs_mul] using hred 2 0 (by decide) (by decide)
        have htri := abs_add_le (bLam G 1 0 * w1) (bLam G 2 0 * (v2 : Int))
        rw [abs_mul, abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ v2)] at htri
        have hw1' : |w1| ≤ 2 := by have := abs_le.mp hw1; have := abs_le.mp hc1_bd; rw [abs_le]; constructor <;> omega
        have hm10 : (2 * |bLam G 1 0|) * |w1| ≤ bD G 1 * 2 :=
          mul_le_mul hr10 hw1' (abs_nonneg w1) (by linarith [hDpos 1 (by decide)])
        have hm20 : (2 * |bLam G 2 0|) * (v2 : Int) ≤ bD G 1 * 2 :=
          mul_le_mul hr20 (by omega) (by omega) (by linarith [hDpos 1 (by decide)])
        change 2 * |bLam G 1 0 * w1 + bLam G 2 0 * (v2 : Int)| < 11 * bD G 1
        linarith [hDpos 1 (by decide)]
      have hm_a4 : ∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW a4 a = rdW st a := fun a ha ho => by
        rw [rdW_of_mem_eq_k3 (mem_exec_addi_k3 ..), rdW_of_mem_eq_k3 (mem_exec_addi_k3 ..), hm2 a ha (by omega), hm1' a ha (by unfold xAddr; omega)]
      have hreg_a4 : ∀ r : Reg, r = .x18 ∨ r = .x19 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
          a4.getReg r = st.getReg r := fun r hr => by
        rw [getReg_exec_addi_ne_k3 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          getReg_exec_addi_ne_k3 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp), hr1' r]
      obtain ⟨bx', x3, a5, rin, pa5, hB5, hG5, hD5, hL5, hX5, hBX5, ht5, hne5, hbd5, hle5, h18_5, hcov5, hr5, hm5⟩ :=
        run_x1_inner_loop (regions := regions) (idx := 312) a4 (by decide) hsb hB_lo hperm (by decide) pa4
          (by decide) (by decide) dec_312 dec_313 dec_314 dec_315 dec_316 dec_317 dec_318
          (hc1_bd.trans (by decide)) ha4_21 ha4_22
          ((hreg_a4 .x26 (by simp)).trans h26) ((hreg_a4 .x27 (by simp)).trans h27)
          ((hreg_a4 .x18 (by simp)).trans h18)
          (hB'.of_eq (fun a h1 h2 => hm_a4 a (by omega) (Or.inl (by omega))))
          (hG'.of_eq (by decide) (fun a h1 h2 => hm_a4 a (by omega) (Or.inl (by omega))))
          (hD'.of_eq (by decide) (fun a h1 h2 => hm_a4 a (by omega) (Or.inl (by omega))))
          (hL'.of_eq (by decide) (fun a h1 h2 => hm_a4 a (by omega) (Or.inl (by omega))))
          (hX1.of_eq (by decide) (fun a h1 h2 => by rw [rdW_of_mem_eq_k3 (mem_exec_addi_k3 ..), rdW_of_mem_eq_k3 (mem_exec_addi_k3 ..), hm2 a (by omega) (Or.inl (by omega))]; rfl))
          (hBX'.of_eq (by decide) (fun a h1 h2 => by rw [rdW_of_mem_eq_k3 (mem_exec_addi_k3 ..), rdW_of_mem_eq_k3 (mem_exec_addi_k3 ..), hm2 a (by omega) (Or.inl (by omega)), hm1' a (by omega) (by unfold xAddr; omega)]))
          hdet hGbd hDpos hDbd hred hne hbd (hle.trans hbx0_le)
          (fun t ht => by fin_cases t <;> first | (dsimp at ht; omega) | (simp [x2]; omega))
          hnum_hi
      let a6 := execInstrBr a5 (.ADDI .x19 .x19 1)
      let a7 := execInstrBr a6 (.ADDI .x5 .x0 3)
      let a8 := execInstrBr a7 (.BLT .x19 .x5 8136)
      have pa6 : a6.pc = BitVec.ofNat 64 (4096 + 4 * 320) := (pc_exec_addi_k3 ..).trans (b_pc_adv a5 319 pa5)
      have pa7 : a7.pc = BitVec.ofNat 64 (4096 + 4 * 321) := (pc_exec_addi_k3 ..).trans (b_pc_adv a6 320 pa6)
      have r_tl := ((b_pure (regions := regions) a5 319 _ (by decide) pa5 dec_319).thenDo
        (b_pure (regions := regions) a6 320 _ (by decide) pa6 dec_320)).thenDo
        (b_pure (regions := regions) a7 321 _ (by decide) pa7 dec_321)
      have h19_5 : a5.getReg .x19 = BitVec.ofNat 64 v2 := (hr5 .x19 (by simp)).trans ((hreg_a4 .x19 (by simp)).trans h19)
      have ha7_19 : a7.getReg .x19 = BitVec.ofNat 64 (v2 + 1) := by
        rw [getReg_exec_addi_ne_k3 _ _ _ _ (by decide), show a6.getReg .x19 = a5.getReg .x19 + signExtend12 1 from gr_pc_eq (by decide),
          h19_5, bv64_sext_1']
        exact (BitVec.ofNat_add v2 1).symm
      have ha7_5 : a7.getReg .x5 = BitVec.ofNat 64 3 := by
        rw [show a7.getReg .x5 = a6.getReg .x0 + signExtend12 3 from gr_pc_eq (by decide), getReg_x0_k3]
        decide
      have hcov' : ∀ y : Fin 3 → Int, y ≠ 0 → 0 ≤ y 2 → y 2 < (v2 + 1 : Nat) →
          |y 1 - roundSym (-(bLam G 2 1 * y 2)) (bD G 2)| ≤ 1 →
          y 0 = c0Of G y → qform G bx' ≤ qform G y := by
        intro y hy hy0 hy2 hy1 hyc
        by_cases hlt : y 2 < (v2 : Int)
        · exact hle5.trans (hcov y hy hy0 hlt hy1 hyc)
        · have hy2_eq : y 2 = (v2 : Int) := by omega
          exact hcov5 y hy (fun t ht => by fin_cases t <;> first | (dsimp at ht; omega) | (simp [x2, hy2_eq])) (by simpa [hy2_eq] using hy1) hyc
      have hr8 : ∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → a8.getReg r = s.getReg r := by
        intro r hr
        rw [getReg_exec_blt_k3,
          getReg_exec_addi_ne_k3 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide),
          getReg_exec_addi_ne_k3 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide),
          hr5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp),
          hreg_a4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp)]
        exact hreg r hr
      cases m with
      | zero =>
        have hv2_eq : v2 = 2 := by omega
        have hnotlt : ¬((a7.getReg .x19).slt (a7.getReg .x5) = true) := by rw [ha7_19, ha7_5, hv2_eq]; decide
        have pa8 : a8.pc = BitVec.ofNat 64 (4096 + 4 * 322) := by
          dsimp only [a8, execInstrBr, MachineState.setPC]; rw [ite_eq_right hnotlt]; exact b_pc_adv a7 321 pa7
        let a9 := execInstrBr a8 (.JAL .x0 104)
        have ha9_mem : a9.mem = a5.mem :=
          (mem_exec_jal_k3 ..).trans ((mem_exec_blt_k3 ..).trans ((mem_exec_addi_k3 ..).trans (mem_exec_addi_k3 ..)))
        have r322 := b_pure (regions := regions) a8 322 _ (by decide) pa8 dec_322
        have pa9 : a9.pc = BitVec.ofNat 64 (4096 + 4 * 348) := by
          dsimp only [a9, execInstrBr, MachineState.setPC]; rw [pa8]; exact pc_jal_322_348
        have htot : GuardedRunsLe regions image st a9 51109 51109 :=
          (((((GuardedRunsLe.of_exact r307).thenDo rec1).thenDo (GuardedRunsLe.of_exact r_set)).thenDo rin).thenDo
            (GuardedRunsLe.of_exact (r_tl.thenDo r322))).mono (by omega) (by simp only [instructionCycles]; omega)
        refine ⟨bx', a9, htot.mono (by omega) (by omega), pa9,
          hB5.of_eq (fun a _ _ => rdW_of_mem_eq_k3 ha9_mem a),
          hBX5.of_eq (by decide) (fun a _ _ => rdW_of_mem_eq_k3 ha9_mem a),
          hne5, hbd5, hle5.trans hle,
          fun y hy hy0 hy2 hy1 hyc => hcov' y hy hy0 (by omega) hy1 hyc,
          fun r hr => (getReg_exec_jal_x0_k3 ..).trans (hr8 r hr)⟩
      | succ m' =>
        have hv2_lt2 : v2 < 2 := by omega
        have hslt : (a7.getReg .x19).slt (a7.getReg .x5) = true := by
          rw [ha7_19, ha7_5]; interval_cases v2 <;> decide
        have pa8 : a8.pc = BitVec.ofNat 64 (4096 + 4 * 307) := by
          dsimp only [a8, execInstrBr, MachineState.setPC]; rw [ite_eq_left hslt, pa7]; exact pc_blt_321_307
        have hm8 : ∀ a, rdW a8 a = rdW a5 a := fun a => by
          rw [rdW_of_mem_eq_k3 (mem_exec_blt_k3 ..), rdW_of_mem_eq_k3 (mem_exec_addi_k3 ..), rdW_of_mem_eq_k3 (mem_exec_addi_k3 ..)]
        obtain ⟨bx'', st', r_rest, pst', hBf, hBXf, hnef, hbdf, hlef, hcovf, hregf⟩ :=
          ih (v2 + 1) a8 bx' x3 (by omega) (by omega) pa8
            ((getReg_exec_blt_k3 ..).trans ha7_19)
            (hr8 .x26 (by simp) |>.trans hs10) (hr8 .x27 (by simp) |>.trans hs11)
            (by rw [getReg_exec_blt_k3, getReg_exec_addi_ne_k3 _ _ _ _ (by decide), getReg_exec_addi_ne_k3 _ _ _ _ (by decide)]; exact h18_5)
            (hB5.of_eq (fun a _ _ => hm8 a)) (hG5.of_eq (by decide) (fun a _ _ => hm8 a))
            (hD5.of_eq (by decide) (fun a _ _ => hm8 a)) (hL5.of_eq (by decide) (fun a _ _ => hm8 a))
            (hX5.of_eq (by decide) (fun a _ _ => hm8 a)) (hBX5.of_eq (by decide) (fun a _ _ => hm8 a))
            hne5 hbd5 (hle5.trans hle) hcov' hr8
        have htot : GuardedRunsLe regions image st a8 51108 51108 :=
          (((((GuardedRunsLe.of_exact r307).thenDo rec1).thenDo (GuardedRunsLe.of_exact r_set)).thenDo rin).thenDo
            (GuardedRunsLe.of_exact r_tl)).mono (by omega) (by simp only [instructionCycles]; omega)
        exact ⟨bx'', st', (htot.thenDo r_rest).mono (by omega) (by omega),
          pst', hBf, hBXf, hnef, hbdf, hlef, hcovf, hregf⟩
  have hs1_mem : s1.mem = s.mem := mem_exec_addi_k3 ..
  obtain ⟨bx, s', r, ps', hB', hBX', hne', hbd', hle', hcov', hr'⟩ :=
    hloop 3 0 s1 bx0 x0 rfl (by omega) p1
      (by rw [show s1.getReg .x19 = s.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0_k3]; decide)
      (by rw [getReg_exec_addi_ne_k3 _ _ _ _ (by decide)]; exact hs10)
      (by rw [getReg_exec_addi_ne_k3 _ _ _ _ (by decide)]; exact hs11)
      (by rw [getReg_exec_addi_ne_k3 _ _ _ _ (by decide)]; exact hs2)
      (hB.of_eq fun a _ _ => rdW_of_mem_eq_k3 hs1_mem a)
      (hG.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k3 hs1_mem a)
      (hD.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k3 hs1_mem a)
      (hLam.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k3 hs1_mem a)
      (hX.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k3 hs1_mem a)
      (hBX.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_k3 hs1_mem a)
      hbx0_ne hbx0_bd le_rfl (fun _ _ h0 h1 _ _ => by omega)
      (fun r hr => by rw [getReg_exec_addi_ne_k3 _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)])
  exact ⟨bx, s', ((GuardedRunsLe.of_exact r306).thenDo r).mono (by omega) (by simp only [instructionCycles]; omega),
    ps', hB', hBX', hne', hbd', hle', hcov', hr'⟩

end HermiteSVP.Dim4
