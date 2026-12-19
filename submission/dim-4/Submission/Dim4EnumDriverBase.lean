import Submission.Dim4Enum

/-! Complete RV64IM execution proofs for `lll_done` and enumeration drivers (`idx = 281..347`):
- `run_enum_k2` (`idx = 296..305`)
- `run_enum_k3` (`idx = 306..322`)
- `run_enum_k4` (`idx = 323..347`)
- `run_lll_done_and_enum` (`idx = 281..347`, ≤ 1,620,000 steps/cycles), returning `bx ≠ 0`
  satisfying `|bx j| ≤ 5` and the exact integer Hermite bound (`4/3`, `2`, `4`) for `k = 2, 3, 4`.
-/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

theorem bv64_sext_1' : signExtend12 (1 : BitVec 12) = 1#64 := by decide
theorem bv64_sext_2' : signExtend12 (2 : BitVec 12) = 2#64 := by decide
theorem bv64_sext_4095' : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
theorem bv64_sext_4094' : signExtend12 (4094 : BitVec 12) = BitVec.ofInt 64 (-2) := by decide

private theorem mem_exec_sd_b (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).mem = (s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).mem := rfl
private theorem getReg_exec_sd_b (s : State) (rs1 rs2 : Reg) (off : BitVec 12) (r : Reg) :
    (execInstrBr s (.SD rs1 rs2 off)).getReg r = s.getReg r := rfl
private theorem pc_exec_sd_b (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).pc = s.pc + 4 := rfl
private theorem getReg_exec_addi_ne_b (s : State) (rd rs1 : Reg) (imm : BitVec 12) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.ADDI rd rs1 imm)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem getReg_exec_jal_ne_b (s : State) (rd : Reg) (imm : BitVec 21) {r : Reg} (h : rd ≠ r) :
    (execInstrBr s (.JAL rd imm)).getReg r = s.getReg r := by cases rd <;> simp [execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC, h]
private theorem mem_exec_addi_b (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).mem = s.mem := by cases rd <;> rfl
private theorem pc_exec_addi_b (s : State) (rd rs1 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs1 imm)).pc = s.pc + 4 := by cases rd <;> rfl
private theorem mem_exec_jal_b (s : State) (rd : Reg) (imm : BitVec 21) :
    (execInstrBr s (.JAL rd imm)).mem = s.mem := by cases rd <;> rfl
private theorem mem_exec_blt_b (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BLT rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_blt_b (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BLT rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem mem_exec_bge_b (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) :
    (execInstrBr s (.BGE rs1 rs2 imm)).mem = s.mem := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_bge_b (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (r : Reg) :
    (execInstrBr s (.BGE rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp only [execInstrBr, MachineState.setPC]; split_ifs <;> rfl
private theorem getReg_exec_jal_x0_b (s : State) (imm : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := rfl
private theorem getReg_x0_b (s : State) : s.getReg .x0 = 0#64 := rfl
private theorem rdW_of_mem_eq_b {s s' : State} (h : s'.mem = s.mem) (a : Nat) :
    rdW s' a = rdW s a := by simp only [rdW, MachineState.getMem, h]
private theorem bv64_toInt_ofNat_b (n : Nat) (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; omega
private theorem bv64_toInt_ofInt_b (z : Int) (hlo : -2 ^ 63 ≤ z) (hhi : z < 2 ^ 63) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]; omega

/-- Helper: store `rs` to `sb + off` (`X[j]`) and update `HasX`. -/
theorem step_store_x {regions : MemoryRegions} {p k sb j idx : Nat}
    {off : BitVec 12} {rs : Reg} {s : State} {x : Fin k → Int} {v : Int}
    (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hj : j < k) (hk : k ≤ 4) (hoff : off = BitVec.ofNat 12 (480 + 8 * j))
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 sb) (hval : s.getReg rs = BitVec.ofInt 64 v)
    (hv : |v| ≤ 5) (hX : HasX s sb k x)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SD .x27 rs off))) :
    let s' := execInstrBr s (.SD .x27 rs off)
    GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      (∀ r : Reg, s'.getReg r = s.getReg r) ∧
      HasX s' sb k (Function.update x ⟨j, hj⟩ v) ∧
      (∀ a, a < 2 ^ 64 → a ≠ xAddr sb j → rdW s' a = rdW s a) := by
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hsba := hsb.align; have hsbb := hsb.sb_eq
  have ha : s.getReg .x27 + signExtend12 off = BitVec.ofNat 64 (xAddr sb j) := by
    rw [h27, hoff]; exact bv64_add_off sb (480 + 8 * j) (by omega) (by omega) |>.trans (congrArg (BitVec.ofNat 64) (by unfold xAddr; omega))
  have hr := GuardedRuns.step_sd (regions := regions) hidx hpc hdec ha
    (by unfold MEMORY_BYTES xAddr; omega) (by unfold xAddr; omega)
    (by rw [hsbb, show xAddr (scratchBase p k) j = scratchBase p k + (480 + 8 * j) by unfold xAddr; omega]
        exact hperm.scr_w _ (by unfold SCRATCH_BYTES; omega) (by omega))
  have hm : ∀ a, a < 2 ^ 64 → rdW (execInstrBr s (.SD .x27 rs off)) a =
      if a = xAddr sb j then s.getReg rs else rdW s a :=
    fun a hlt => rdW_exec_sd s .x27 rs off (xAddr sb j) a ha (by unfold xAddr; omega) hlt
  have hX' : HasX (execInstrBr s (.SD .x27 rs off)) sb k (Function.update x ⟨j, hj⟩ v) := by
    constructor
    · intro u
      rw [hm (xAddr sb u.val) (by unfold xAddr; omega)]
      by_cases heq : u.val = j
      · have hu : u = ⟨j, hj⟩ := Fin.ext heq; subst hu
        rw [ite_eq_left rfl, hval, Function.update_self, bv64_toInt_ofInt_b _ (by have := abs_le.mp hv; omega) (by have := abs_le.mp hv; omega)]
      · rw [ite_eq_right (by unfold xAddr; omega), Function.update_of_ne (fun h => heq (congrArg Fin.val h))]
        exact hX.1 u
    · intro u hu h4
      rw [hm (xAddr sb u) (by unfold xAddr; omega), ite_eq_right (by unfold xAddr; omega)]
      exact hX.2 u hu h4
  exact ⟨hr, (pc_exec_sd_b ..).trans (b_pc_adv s idx hpc), fun r => getReg_exec_sd_b s .x27 rs off r, hX',
    fun a hlt hne => by rw [hm a hlt, ite_eq_right hne]⟩

/-- Helper: `ADDI a0, x0, j; JAL ra, enum_center` (`idx`, `idx+1`). -/
theorem call_enum_center {regions : MemoryRegions} {p k sb j idx : Nat}
    {immJ : BitVec 12} {immC : BitVec 21} {G : Matrix (Fin k) (Fin k) Int} {x : Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hj : j < k) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hidx : idx + 2 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (himmJ : immJ = BitVec.ofNat 12 j)
    (hjump : 4096 + 4 * (idx + 1) + (signExtend21 immC).toInt = 4096 + 4 * 373)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k) (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hD : HasD s sb k G) (hLam : HasLam s sb k G) (hX : HasX s sb k x)
    (hDpos : 0 < bD G (j + 1)) (hDbd : bD G (j + 1) ≤ 2 ^ 108)
    (hred : ∀ t, j < t → t < k → |2 * bLam G t j| ≤ bD G (j + 1))
    (hxbd : ∀ t : Fin k, j < t.val → |x t| ≤ 5)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 immJ)))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.JAL .x1 immC))) :
    let res := roundSym (-(∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t.val), bLam G t.val j * x t)) (bD G (j + 1))
    ∃ s', GuardedRunsLe regions image s s' 12502 12502 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 2)) ∧
      s'.getReg .x10 = BitVec.ofInt 64 res ∧
      (∀ r : Reg, r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨
        r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s'.getReg r = s.getReg r) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 544 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW s' a = rdW s a) := by
  let s1 := execInstrBr s (.ADDI .x10 .x0 immJ)
  let s2 := execInstrBr s1 (.JAL .x1 immC)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) := (pc_exec_addi_b ..).trans (b_pc_adv s idx hpc)
  have r0 := b_pure (regions := regions) s idx _ (by omega) hpc d0
  have r1 := b_pure (regions := regions) s1 (idx + 1) _ (by omega) p1 d1
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 373) := by
    dsimp only [s2, execInstrBr, MachineState.setPC]; apply BitVec.eq_of_toInt_eq
    have hp1_i : s1.pc.toInt = (4096 + 4 * (idx + 1) : Int) := by
      rw [p1, bv64_toInt_ofNat_b _ (by omega)]; push_cast; rfl
    have : (s1.pc + signExtend21 immC).toInt = (4096 + 4 * 373 : Int) := by
      rw [BitVec.toInt_add, hp1_i, Int.bmod]; omega
    rw [this, bv64_toInt_ofNat_b _ (by omega)]; norm_num
  have ha0 : s2.getReg .x10 = BitVec.ofNat 64 j := by
    rw [getReg_exec_jal_ne_b _ _ _ (by decide), show s1.getReg .x10 = s.getReg .x0 + signExtend12 immJ from gr_pc_eq (by decide),
      getReg_x0_b, BitVec.zero_add, himmJ]
    have hj4 : j < 4 := by omega
    interval_cases j <;> decide
  have hra : s2.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * (idx + 2)) := by
    dsimp [s2, execInstrBr]; simp only [MachineState.getReg_setPC]
    exact b_pc_adv s1 (idx + 1) p1
  have hs2_mem : s2.mem = s.mem := (mem_exec_jal_b ..).trans (mem_exec_addi_b ..)
  obtain ⟨s3, r_ec, p3, ha10, hreg, hmem⟩ :=
    run_enum_center (regions := regions) s2 hk hj hsb hperm p2 ha0
      (by rw [getReg_exec_jal_ne_b _ _ _ (by decide), getReg_exec_addi_ne_b _ _ _ _ (by decide), hs10])
      (by rw [getReg_exec_jal_ne_b _ _ _ (by decide), getReg_exec_addi_ne_b _ _ _ _ (by decide), hs11])
      (hD.of_eq (by omega) fun a _ _ => rdW_of_mem_eq_b hs2_mem a)
      (hLam.of_eq hk.2 fun a _ _ => rdW_of_mem_eq_b hs2_mem a)
      (hX.of_eq hk.2 fun a _ _ => rdW_of_mem_eq_b hs2_mem a)
      hDpos hDbd hred hxbd
  refine ⟨s3, ((GuardedRunsLe.of_exact (r0.thenDo r1)).thenDo r_ec).mono (by omega) (by simp only [instructionCycles]; omega),
    by rw [p3, hra]; exact even_pc_mask (by omega) (by omega), ha10, ?_,
    fun a ha ho => (hmem a ha ho).trans (rdW_of_mem_eq_b hs2_mem a)⟩
  intro r hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact (hreg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by rw [getReg_exec_jal_ne_b _ _ _ (by decide), getReg_exec_addi_ne_b _ _ _ _ (by decide)])

/-- Helper: `JAL ra, try_x` (`idx`). -/
theorem call_try_x {regions : MemoryRegions} {p k sb idx : Nat} {immC : BitVec 21}
    {G : Matrix (Fin k) (Fin k) Int} {x bestx : Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hidx : idx + 1 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hjump : 4096 + 4 * idx + (signExtend21 immC).toInt = 4096 + 4 * 456)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k) (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hG : HasG s sb k G) (hX : HasX s sb k x) (hBX : HasBestX s sb k bestx)
    (hGbd : ∀ i j : Fin k, |G i j| ≤ 2 ^ 37) (hxbd : ∀ j : Fin k, |x j| ≤ 5)
    (hs2 : s.getReg .x18 = BitVec.ofInt 64 (qform G bestx)) (hbx_bd : |qform G bestx| < 2 ^ 63)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL .x1 immC))) :
    ∃ (bestx' : Fin k → Int) (s' : State),
      GuardedRunsLe regions image s s' 351 351 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      HasBestX s' sb k bestx' ∧
      s'.getReg .x18 = BitVec.ofInt 64 (qform G bestx') ∧
      (bestx' = bestx ∨ (x ≠ 0 ∧ qform G x < qform G bestx ∧ bestx' = x)) ∧
      (x ≠ 0 → qform G bestx' ≤ qform G x) ∧
      qform G bestx' ≤ qform G bestx ∧
      (∀ r : Reg, r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨
        r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s'.getReg r = s.getReg r) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 512 ∨ sb + 544 ≤ a) → rdW s' a = rdW s a) := by
  let s1 := execInstrBr s (.JAL .x1 immC)
  have r0 := b_pure (regions := regions) s idx _ (by omega) hpc d0
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 456) := by
    dsimp only [s1, execInstrBr, MachineState.setPC]; apply BitVec.eq_of_toInt_eq
    have hp_i : s.pc.toInt = (4096 + 4 * idx : Int) := by rw [hpc, bv64_toInt_ofNat_b _ (by omega)]; push_cast; rfl
    have : (s.pc + signExtend21 immC).toInt = (4096 + 4 * 456 : Int) := by
      rw [BitVec.toInt_add, hp_i, Int.bmod]; omega
    rw [this, bv64_toInt_ofNat_b _ (by omega)]; norm_num
  have hra : s1.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) := by
    dsimp [s1, execInstrBr]; simp only [MachineState.getReg_setPC]
    exact b_pc_adv s idx hpc
  have hs1_mem : s1.mem = s.mem := mem_exec_jal_b ..
  obtain ⟨bx', s2, rtx, p2, hBX', hs2', hor, hle, hmono, hreg, hmem⟩ :=
    run_try_x (regions := regions) s1 hk hsb hperm p1
      (by rw [getReg_exec_jal_ne_b _ _ _ (by decide), hs10])
      (by rw [getReg_exec_jal_ne_b _ _ _ (by decide), hs11])
      (hG.of_eq hk.2 fun a _ _ => rdW_of_mem_eq_b hs1_mem a)
      (hX.of_eq hk.2 fun a _ _ => rdW_of_mem_eq_b hs1_mem a)
      (hBX.of_eq hk.2 fun a _ _ => rdW_of_mem_eq_b hs1_mem a)
      hGbd hxbd (by rw [getReg_exec_jal_ne_b _ _ _ (by decide), hs2]) hbx_bd
  refine ⟨bx', s2, ((GuardedRunsLe.of_exact r0).thenDo rtx).mono (by omega) (by simp only [instructionCycles]; omega),
    by rw [p2, hra]; exact even_pc_mask (by omega) (by omega), hBX', hs2', hor, hle, hmono, ?_,
    fun a ha ho => (hmem a ha ho).trans (rdW_of_mem_eq_b hs1_mem a)⟩
  intro r hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact (hreg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (getReg_exec_jal_ne_b _ _ _ (by decide))

/-- Helper: `|roundSym (-num) d| ≤ S` whenever `2 * |num| < (2 * S + 1) * d`. -/
theorem roundSym_abs_le_of_strict {num d S : Int} (hd : 0 < d) (hS : 0 ≤ S)
    (hlt : 2 * |num| < (2 * S + 1) * d) : |roundSym (-num) d| ≤ S := by
  have hsp := abs_le.mp (roundSym_spec (-num) d hd)
  have hna := abs_le.mp (le_refl |num|)
  by_cases hr : 0 ≤ roundSym (-num) d
  · rw [abs_of_nonneg hr]; nlinarith
  · push Not at hr; rw [abs_of_neg hr]; nlinarith

/-- Helper: integer `qform` equals `∑ y_i G_ij y_j`. -/
theorem qform_eq_sum {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x : Fin k → Int) :
    qform G x = ∑ i : Fin k, ∑ j : Fin k, x i * G i j * x j := by
  unfold qform; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

/-- Shared `enum_center` + `try_x` innermost step (`x1` loop body helper). -/
theorem enum_x1_step {regions : MemoryRegions} {p k sb : Nat}
    {G : Matrix (Fin k) (Fin k) Int} {x bestx : Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hperm : DimPerms p k regions)
    (hG : HasG s sb k G) (hD : HasD s sb k G) (hLam : HasLam s sb k G) (hX : HasX s sb k x) (hBX : HasBestX s sb k bestx)
    (hGbd : ∀ i j : Fin k, |G i j| ≤ 2 ^ 37)
    (hDpos : ∀ m ≤ k, 0 < bD G m) (hDbd : ∀ m, m ≤ 3 → m ≤ k → bD G m ≤ 2 ^ 108)
    (hred : ∀ i j : Nat, j < i → i < k → |2 * bLam G i j| ≤ bD G (j + 1))
    (hxbd : ∀ t : Fin k, 0 < t.val → |x t| ≤ 5)
    (hnum_bd : 2 * |∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val), bLam G t.val 0 * x t| < 11 * bD G 1)
    (hbx_bd : |qform G bestx| < 2 ^ 63)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k) (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hs2 : s.getReg .x18 = BitVec.ofInt 64 (qform G bestx))
    {idx : Nat} {immC : BitVec 21} {immT : BitVec 21}
    (hidx : idx + 4 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hjC : 4096 + 4 * (idx + 1) + (signExtend21 immC).toInt = 4096 + 4 * 373)
    (hjT : 4096 + 4 * (idx + 3) + (signExtend21 immT).toInt = 4096 + 4 * 456)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.JAL .x1 immC)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.SD .x27 .x10 (480 : BitVec 12))))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.JAL .x1 immT))) :
    let c0 := roundSym (-(∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val), bLam G t.val 0 * x t)) (bD G 1)
    let x' := Function.update x ⟨0, by omega⟩ c0
    ∃ (bx' : Fin k → Int) (s' : State),
      GuardedRunsLe regions image s s' 12854 12854 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧
      HasG s' sb k G ∧ HasD s' sb k G ∧ HasLam s' sb k G ∧ HasX s' sb k x' ∧ HasBestX s' sb k bx' ∧
      s'.getReg .x18 = BitVec.ofInt 64 (qform G bx') ∧
      (x' ≠ 0 → qform G bx' ≤ qform G x') ∧
      qform G bx' ≤ qform G bestx ∧
      (bx' = bestx ∨ (x' ≠ 0 ∧ bx' = x' ∧ ∀ u, |bx' u| ≤ 5)) ∧
      (∀ r : Reg, r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨
        r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s'.getReg r = s.getReg r) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW s' a = rdW s a) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ (sb + 488 ≤ a ∧ a < sb + 512) ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW s' a = rdW s a) := by
  intro c0 x'
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hc0_bd : |c0| ≤ 5 :=
    roundSym_abs_le_of_strict (hDpos 1 (by omega)) (by decide) hnum_bd
  obtain ⟨s1, rec0, p1, ha10, hr1, hm1⟩ :=
    call_enum_center (regions := regions) (j := 0) s hk (by omega) hsb hperm (by omega) hpc rfl hjC
      hs10 hs11 hD hLam hX (hDpos 1 (by omega)) (hDbd 1 (by decide) (by omega)) (fun t ht htk => hred t 0 ht htk) hxbd d0 d1
  have h1_27 : s1.getReg .x27 = BitVec.ofNat 64 sb := (hr1 .x27 (by simp)).trans hs11
  obtain ⟨rsd, p2, hr2, hX2, hm2⟩ :=
    step_store_x (regions := regions) (j := 0) hsb hperm (by omega) hk.2 rfl (by omega) p1 h1_27 ha10 hc0_bd
      (hX.of_eq hk.2 fun a h1 h2 => hm1 a (by omega) (Or.inl (by omega))) d2
  let s2 := execInstrBr s1 (.SD .x27 .x10 480)
  have hm2' : ∀ a, a < 2 ^ 64 → a ≠ xAddr sb 0 → rdW s2 a = rdW s1 a := hm2
  have hx'_bd : ∀ j : Fin k, |x' j| ≤ 5 := fun j => by
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0; simpa [x'] using hc0_bd
    · rw [show x' j = x j from Function.update_of_ne h0 c0 x]; exact hxbd j (by have := Fin.val_ne_of_ne h0; dsimp at this; omega)
  obtain ⟨bx', s3, rtx, p3, hBX3, hs2_3, hor3, hle3, hmono3, hr3, hm3⟩ :=
    call_try_x (regions := regions) (idx := idx + 3) (x := x') (bestx := bestx) s2 hk hsb hperm (by omega) p2 hjT
      ((hr2 .x26).trans ((hr1 .x26 (by simp)).trans hs10))
      ((hr2 .x27).trans h1_27)
      (hG.of_eq hk.2 fun a h1 h2 => (hm2' a (by omega) (by unfold xAddr; omega)).trans (hm1 a (by omega) (Or.inl (by omega))))
      hX2
      (hBX.of_eq hk.2 fun a h1 h2 => (hm2' a (by omega) (by unfold xAddr; omega)).trans (hm1 a (by omega) (Or.inl (by omega))))
      hGbd hx'_bd ((hr2 .x18).trans ((hr1 .x18 (by simp)).trans hs2)) hbx_bd d3
  have hm_all : ∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW s3 a = rdW s a := fun a ha ho => by
    rw [hm3 a ha (by omega), hm2' a ha (by unfold xAddr; omega), hm1 a ha (by omega)]
  have htot : GuardedRunsLe regions image s s3 12854 12854 :=
    ((rec0.thenDo (GuardedRunsLe.of_exact rsd)).thenDo rtx).mono (by omega) (by omega)
  refine ⟨bx', s3, htot, p3,
    hG.of_eq hk.2 fun a h1 h2 => hm_all a (by omega) (Or.inl (by omega)),
    hD.of_eq hk.2 fun a h1 h2 => hm_all a (by omega) (Or.inl (by omega)),
    hLam.of_eq hk.2 fun a h1 h2 => hm_all a (by omega) (Or.inl (by omega)),
    hX2.of_eq hk.2 fun a h1 h2 => hm3 a (by omega) (Or.inl (by omega)),
    hBX3, hs2_3, hle3, hmono3, ?_,
    fun r hr => (hr3 r hr).trans ((hr2 r).trans (hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))),
    hm_all, fun a ha ho => by
      rw [hm3 a ha (by omega), hm2' a ha (by unfold xAddr; omega), hm1 a ha (by omega)]⟩
  rcases hor3 with h | ⟨hxnz, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hxnz, h, by simpa [h] using hx'_bd⟩

/-- Helper: `c_0` for a vector `y : Fin k → Int`. -/
def c0Of {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (y : Fin k → Int) : Int :=
  roundSym (-(∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val), bLam G t.val 0 * y t)) (bD G 1)

/-- Helper: `G 0 0` fits in positive `i64` and `qform G bestx` stays in `(0, G 0 0]`. -/
theorem pos_qform_of_ne_zero {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (x : Fin k → Int) (hx : x ≠ 0) :
    0 < qform (gramMat B) x := by
  have hM : ((Matrix.of B).transpose).det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
  have hpd := posDefInt_gram (Matrix.of B).transpose (fun y hy => by
    have hz : ((Matrix.of B).transpose).mulVec y = 0 := funext fun r => hy r
    have := congrArg (fun v => (Matrix.of B).transpose.adjugate.mulVec v) hz
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact funext fun i => (mul_eq_zero.mp (congrFun this i)).resolve_left hM)
  have hGeq : (Matrix.of B).transpose.transpose * (Matrix.of B).transpose = gramMat B := by
    ext i j; simp [Matrix.mul_apply, gramMat, vdot]
  rw [← hGeq]; exact hpd.pos x hx

private theorem pc_jal_305_348 :
    BitVec.ofNat 64 (4096 + 4 * 305) + signExtend21 (172 : BitVec 21) = BitVec.ofNat 64 (4096 + 4 * 348) := by decide
private theorem pc_blt_304_297 :
    BitVec.ofNat 64 (4096 + 4 * 304) + signExtend13 (8164 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * 297) := by decide
private theorem pc_bge_back_b (idx : Nat) (hidx : idx + 7 < 2 ^ 40) :
    BitVec.ofNat 64 (4096 + 4 * (idx + 6)) + signExtend13 (8168 : BitVec 13) = BitVec.ofNat 64 (4096 + 4 * idx) := by
  have hsx : signExtend13 (8168 : BitVec 13) = BitVec.ofInt 64 (-24) := by decide
  have ht : (BitVec.ofInt 64 (-24)).toNat = 2 ^ 64 - 24 := by decide
  rw [hsx]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ht]
  rw [Nat.mod_eq_of_lt (show 4096 + 4 * (idx + 6) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 4096 + 4 * idx < 2 ^ 64 by omega)]
  have hsum : 4096 + 4 * (idx + 6) + (2 ^ 64 - 24) = 2 ^ 64 + (4096 + 4 * idx) := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (show 4096 + 4 * idx < 2 ^ 64 by omega)]

/-- `enum_k2` (`idx = 296..305`, `k = 2`). -/
theorem run_enum_k2 {regions : MemoryRegions} {p sb : Nat}
    {B : Fin 2 → Fin 2 → Int} {bx0 : Fin 2 → Int} {x0 : Fin 2 → Int}
    (s : State) (hsb : SbOk p 2 sb) (hB_lo : BBase + 32 ≤ sb) (hperm : DimPerms p 2 regions)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 296))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 2) (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hs2 : s.getReg .x18 = BitVec.ofInt 64 (qform (gramMat B) bx0))
    (hB : HasB s 2 B) (hG : HasG s sb 2 (gramMat B)) (hD : HasD s sb 2 (gramMat B))
    (hLam : HasLam s sb 2 (gramMat B)) (hX : HasX s sb 2 x0) (hBX : HasBestX s sb 2 bx0)
    (hdet : (Matrix.of B).det ≠ 0) (hGbd : ∀ i j : Fin 2, |gramMat B i j| ≤ 2 ^ 37)
    (hDpos : ∀ m ≤ 2, 0 < bD (gramMat B) m) (hDbd : ∀ m, m ≤ 3 → m ≤ 2 → bD (gramMat B) m ≤ 2 ^ 108)
    (hred : ∀ i j : Nat, j < i → i < 2 → |2 * bLam (gramMat B) i j| ≤ bD (gramMat B) (j + 1))
    (hbx0_ne : bx0 ≠ 0) (hbx0_bd : ∀ j, |bx0 j| ≤ 5) (hbx0_le : qform (gramMat B) bx0 ≤ gramMat B 0 0) :
    let G := gramMat B
    ∃ (bx : Fin 2 → Int) (s' : State),
      GuardedRunsLe regions image s s' 26000 26000 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 348) ∧
      HasB s' 2 B ∧ HasBestX s' sb 2 bx ∧ bx ≠ 0 ∧ (∀ j, |bx j| ≤ 5) ∧
      qform G bx ≤ qform G bx0 ∧
      (∀ y : Fin 2 → Int, y ≠ 0 → 0 ≤ y 1 → y 1 ≤ 1 → y 0 = c0Of G y → qform G bx ≤ qform G y) ∧
      (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s'.getReg r = s.getReg r) := by
  intro G
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hG00_bd : G 0 0 ≤ 2 ^ 37 := (abs_le.mp (hGbd 0 0)).2
  let s1 := execInstrBr s (.ADDI .x19 .x0 0)
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 297) := (pc_exec_addi_b ..).trans (b_pc_adv s 296 hpc)
  have r296 := b_pure (regions := regions) s 296 _ (by decide) hpc dec_296
  have hloop : ∀ (rem v1 : Nat) (st : State) (bx : Fin 2 → Int) (x : Fin 2 → Int),
      2 - v1 = rem → v1 < 2 →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 297) →
      st.getReg .x19 = BitVec.ofNat 64 v1 →
      st.getReg .x26 = BitVec.ofNat 64 2 → st.getReg .x27 = BitVec.ofNat 64 sb →
      st.getReg .x18 = BitVec.ofInt 64 (qform G bx) →
      HasB st 2 B → HasG st sb 2 G → HasD st sb 2 G → HasLam st sb 2 G →
      HasX st sb 2 x → HasBestX st sb 2 bx →
      bx ≠ 0 → (∀ j, |bx j| ≤ 5) → qform G bx ≤ qform G bx0 →
      (∀ y : Fin 2 → Int, y ≠ 0 → 0 ≤ y 1 → y 1 < (v1 : Int) → y 0 = c0Of G y → qform G bx ≤ qform G y) →
      (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → st.getReg r = s.getReg r) →
      ∃ (bx' : Fin 2 → Int) (st' : State),
        GuardedRunsLe regions image st st' (rem * 12860 + 1) (rem * 12860 + 1) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * 348) ∧
        HasB st' 2 B ∧ HasBestX st' sb 2 bx' ∧ bx' ≠ 0 ∧ (∀ j, |bx' j| ≤ 5) ∧
        qform G bx' ≤ qform G bx0 ∧
        (∀ y : Fin 2 → Int, y ≠ 0 → 0 ≤ y 1 → y 1 ≤ 1 → y 0 = c0Of G y → qform G bx' ≤ qform G y) ∧
        (∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → st'.getReg r = s.getReg r) := by
    intro rem
    induction rem with
    | zero => intro v1 _ hrem hv1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
    | succ m ih =>
      intro v1 st bx x hrem hv1 hpc' h19 h26 h27 h18 hB' hG' hD' hL' hX' hBX' hne hbd hle hcov hreg
      have hv1_lt : v1 < 2 := hv1
      have h19_i : st.getReg .x19 = BitVec.ofInt 64 (v1 : Int) := by
        rw [h19]; apply BitVec.eq_of_toNat_eq; simp
      have hv1_bd : |(v1 : Int)| ≤ 5 := by rw [abs_of_nonneg (by omega)]; omega
      obtain ⟨rsd, p1', hr1, hX1, hm1⟩ :=
        step_store_x (regions := regions) (j := 1) hsb hperm (by decide) (by decide) rfl (by decide) hpc' h27 h19_i hv1_bd hX' dec_297
      let a1 := execInstrBr st (.SD .x27 .x19 488)
      have hr1' : ∀ r : Reg, a1.getReg r = st.getReg r := hr1
      have hm1' : ∀ a, a < 2 ^ 64 → a ≠ xAddr sb 1 → rdW a1 a = rdW st a := hm1
      let x1 := Function.update x ⟨1, by decide⟩ (v1 : Int)
      have hnum_bd : 2 * |∑ t ∈ Finset.univ.filter (fun t : Fin 2 => 0 < t.val), bLam G t.val 0 * x1 t| < 11 * bD G 1 := by
        have hf : Finset.univ.filter (fun t : Fin 2 => (0 : Nat) < t.val) = {1} := by decide
        rw [hf, Finset.sum_singleton, show x1 1 = (v1 : Int) from by simp [x1]]
        have hr10 : 2 * |bLam G 1 0| ≤ bD G 1 := by simpa [abs_mul] using hred 1 0 (by decide) (by decide)
        rw [abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ v1)]
        have hdp : 0 < bD G 1 := hDpos 1 (by decide)
        change 2 * (|bLam G 1 0| * (v1 : Int)) < 11 * bD G 1
        have hmul : 2 * (|bLam G 1 0| * (v1 : Int)) ≤ bD G 1 * 1 := by
          have := mul_le_mul hr10 (by omega : (v1 : Int) ≤ 1) (by omega) hdp.le
          linarith
        linarith
      have hbx_i : |qform G bx| < 2 ^ 63 := by
        have hp := pos_qform_of_ne_zero B hdet bx hne
        rw [abs_of_pos hp]
        exact (hle.trans hbx0_le).trans_lt (hG00_bd.trans_lt (by norm_num))
      obtain ⟨bx', a2, rstep, pa2, hG2, hD2, hL2, hX2, hBX2, h18_2, hle_x, hmono, hor_bx, hr2, hm2, _⟩ :=
        enum_x1_step (regions := regions) a1 (by decide) hsb hperm
          (hG'.of_eq (by decide) fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          (hD'.of_eq (by decide) fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          (hL'.of_eq (by decide) fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          hX1
          (hBX'.of_eq (by decide) fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          hGbd hDpos hDbd hred
          (fun t ht => by
            have ht1 : t = 1 := by fin_cases t <;> simp_all
            subst ht1; simp [x1]; omega)
          hnum_bd hbx_i ((hr1' .x26).trans h26) ((hr1' .x27).trans h27) ((hr1' .x18).trans h18)
          (idx := 298) (by decide) p1' (by decide) (by decide) dec_298 dec_299 dec_300 dec_301
      have hm_all : ∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW a2 a = rdW st a := fun a ha ho => by
        rw [hm2 a ha ho, hm1' a ha (by unfold xAddr; omega)]
      have hB2 : HasB a2 2 B := hB'.of_eq (fun a h1 h2 => hm_all a (by omega) (Or.inl (by omega)))
      have hbx'_ne : bx' ≠ 0 := by
        rcases hor_bx with h | ⟨hxnz, h, _⟩
        · rw [h]; exact hne
        · rw [h]; exact hxnz
      have hbx'_bd : ∀ j, |bx' j| ≤ 5 := by
        rcases hor_bx with h | ⟨_, _, h⟩
        · rw [h]; exact hbd
        · exact h
      let a3 := execInstrBr a2 (.ADDI .x19 .x19 1)
      let a4 := execInstrBr a3 (.ADDI .x5 .x0 2)
      let a5 := execInstrBr a4 (.BLT .x19 .x5 8164)
      have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * 303) := (pc_exec_addi_b ..).trans (b_pc_adv a2 302 pa2)
      have pa4 : a4.pc = BitVec.ofNat 64 (4096 + 4 * 304) := (pc_exec_addi_b ..).trans (b_pc_adv a3 303 pa3)
      have r_tail := ((b_pure (regions := regions) a2 302 _ (by decide) pa2 dec_302).thenDo
        (b_pure (regions := regions) a3 303 _ (by decide) pa3 dec_303)).thenDo
        (b_pure (regions := regions) a4 304 _ (by decide) pa4 dec_304)
      have ha4_19 : a4.getReg .x19 = BitVec.ofNat 64 (v1 + 1) := by
        have h19_2 : a2.getReg .x19 = BitVec.ofNat 64 v1 := (hr2 .x19 (by simp)).trans ((hr1' .x19).trans h19)
        rw [getReg_exec_addi_ne_b _ _ _ _ (by decide), show a3.getReg .x19 = a2.getReg .x19 + signExtend12 1 from gr_pc_eq (by decide),
          h19_2, bv64_sext_1']
        exact (BitVec.ofNat_add v1 1).symm
      have ha4_5 : a4.getReg .x5 = BitVec.ofNat 64 2 := by
        rw [show a4.getReg .x5 = a3.getReg .x0 + signExtend12 2 from gr_pc_eq (by decide),
          getReg_x0_b, bv64_sext_2']
        decide
      have ha5_19 : a5.getReg .x19 = BitVec.ofNat 64 (v1 + 1) := (getReg_exec_blt_b ..).trans ha4_19
      have hcov' : ∀ y : Fin 2 → Int, y ≠ 0 → 0 ≤ y 1 → y 1 < (v1 + 1 : Nat) → y 0 = c0Of G y → qform G bx' ≤ qform G y := by
        intro y hy hy0 hy1 hyc
        by_cases hlt : y 1 < (v1 : Int)
        · exact hmono.trans (hcov y hy hy0 hlt hyc)
        · have hy1_eq : y 1 = (v1 : Int) := by omega
          have hy_eq : y = Function.update x1 ⟨0, by decide⟩ (c0Of G x1) := by
            ext j; fin_cases j
            · change y 0 = Function.update x1 ⟨0, by decide⟩ (c0Of G x1) 0
              rw [hyc]; simp only [show (0 : Fin 2) = ⟨0, by decide⟩ from rfl, Function.update_self, c0Of]
              have hf : Finset.univ.filter (fun t : Fin 2 => (0 : Nat) < t.val) = {1} := by decide
              simp only [hf, Finset.sum_singleton, show (1 : Fin 2).val = 1 from rfl,
                show x1 1 = (v1 : Int) from by simp [x1], hy1_eq]
            · simp [x1, hy1_eq]
          rw [hy_eq] at hy ⊢; exact hle_x hy
      cases m with
      | zero =>
        have hv1_eq : v1 = 1 := by omega
        have hnotlt : ¬((a4.getReg .x19).slt (a4.getReg .x5) = true) := by
          rw [ha4_19, ha4_5, hv1_eq]; decide
        have pa5 : a5.pc = BitVec.ofNat 64 (4096 + 4 * 305) := by
          dsimp only [a5, execInstrBr, MachineState.setPC]; rw [ite_eq_right hnotlt]
          exact b_pc_adv a4 304 pa4
        let a6 := execInstrBr a5 (.JAL .x0 172)
        have ha6_mem : a6.mem = a2.mem :=
          (mem_exec_jal_b ..).trans ((mem_exec_blt_b ..).trans ((mem_exec_addi_b ..).trans (mem_exec_addi_b ..)))
        have r305 := b_pure (regions := regions) a5 305 _ (by decide) pa5 dec_305
        have pa6 : a6.pc = BitVec.ofNat 64 (4096 + 4 * 348) := by
          dsimp only [a6, execInstrBr, MachineState.setPC]; rw [pa5]; exact pc_jal_305_348
        have htot := (((GuardedRunsLe.of_exact rsd).thenDo rstep).thenDo (GuardedRunsLe.of_exact r_tail)).thenDo (GuardedRunsLe.of_exact r305)
        refine ⟨bx', a6, htot.mono (by omega) (by simp only [instructionCycles]; omega), pa6,
          hB2.of_eq (fun a _ _ => rdW_of_mem_eq_b ha6_mem a),
          hBX2.of_eq (by decide) (fun a _ _ => rdW_of_mem_eq_b ha6_mem a),
          hbx'_ne, hbx'_bd, hmono.trans hle,
          fun y hy hy0 hy1 hyc => hcov' y hy hy0 (by omega) hyc,
          fun r hr => by
            have hne19 : r ≠ .x19 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
            have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
            rw [getReg_exec_jal_x0_b, getReg_exec_blt_b, getReg_exec_addi_ne_b _ _ _ _ hne5.symm, getReg_exec_addi_ne_b _ _ _ _ hne19.symm,
              hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp), hr1' r]
            exact hreg r hr⟩
      | succ m' =>
        have hv1_eq : v1 = 0 := by omega
        have hslt : (a4.getReg .x19).slt (a4.getReg .x5) = true := by
          rw [ha4_19, ha4_5, hv1_eq]; decide
        have pa5 : a5.pc = BitVec.ofNat 64 (4096 + 4 * 297) := by
          dsimp only [a5, execInstrBr, MachineState.setPC]; rw [ite_eq_left hslt, pa4]; exact pc_blt_304_297
        have hr5 : ∀ r : Reg, r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → a5.getReg r = s.getReg r := by
          intro r hr
          have hne19 : r ≠ .x19 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
          have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
          rw [getReg_exec_blt_b, getReg_exec_addi_ne_b _ _ _ _ hne5.symm, getReg_exec_addi_ne_b _ _ _ _ hne19.symm,
            hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp), hr1' r]
          exact hreg r hr
        obtain ⟨bx'', st', r_rest, pst', hBf, hBXf, hnef, hbdf, hlef, hcovf, hregf⟩ :=
          ih (v1 + 1) a5 bx' (Function.update x1 ⟨0, by decide⟩ (c0Of G x1)) (by omega) (by omega) pa5 ha5_19
            (hr5 .x26 (by simp) |>.trans hs10) (hr5 .x27 (by simp) |>.trans hs11)
            (by rw [getReg_exec_blt_b, getReg_exec_addi_ne_b _ _ _ _ (by decide), getReg_exec_addi_ne_b _ _ _ _ (by decide)]; exact h18_2)
            (hB2.of_eq (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_blt_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
            (hG2.of_eq (by decide) (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_blt_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
            (hD2.of_eq (by decide) (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_blt_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
            (hL2.of_eq (by decide) (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_blt_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
            (hX2.of_eq (by decide) (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_blt_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
            (hBX2.of_eq (by decide) (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_blt_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
            hbx'_ne hbx'_bd (hmono.trans hle) hcov' hr5
        have htot : GuardedRunsLe regions image st a5 12858 12858 :=
          (((GuardedRunsLe.of_exact rsd).thenDo rstep).thenDo (GuardedRunsLe.of_exact r_tail)).mono
            (by omega) (by simp only [instructionCycles]; omega)
        exact ⟨bx'', st', (htot.thenDo r_rest).mono (by omega) (by omega), pst', hBf, hBXf, hnef, hbdf, hlef, hcovf, hregf⟩
  have hs1_mem : s1.mem = s.mem := mem_exec_addi_b ..
  obtain ⟨bx, s', r, ps', hB', hBX', hne', hbd', hle', hcov', hr'⟩ :=
    hloop 2 0 s1 bx0 x0 rfl (by omega) p1
      (by rw [show s1.getReg .x19 = s.getReg .x0 + signExtend12 0 from gr_pc_eq (by decide), getReg_x0_b]; decide)
      (by rw [getReg_exec_addi_ne_b _ _ _ _ (by decide)]; exact hs10)
      (by rw [getReg_exec_addi_ne_b _ _ _ _ (by decide)]; exact hs11)
      (by rw [getReg_exec_addi_ne_b _ _ _ _ (by decide)]; exact hs2)
      (hB.of_eq fun a _ _ => rdW_of_mem_eq_b hs1_mem a)
      (hG.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_b hs1_mem a)
      (hD.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_b hs1_mem a)
      (hLam.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_b hs1_mem a)
      (hX.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_b hs1_mem a)
      (hBX.of_eq (by decide) fun a _ _ => rdW_of_mem_eq_b hs1_mem a)
      hbx0_ne hbx0_bd le_rfl (fun _ _ hy0 hy1 _ => by omega)
      (fun r hr => by rw [getReg_exec_addi_ne_b _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)])
  exact ⟨bx, s', ((GuardedRunsLe.of_exact r296).thenDo r).mono (by omega) (by simp only [instructionCycles]; omega),
    ps', hB', hBX', hne', hbd', hle', hcov', hr'⟩

/-- Shared inner `x1 ∈ [lo, hi]` loop (`idx = 312..318` for `k = 3`, `idx = 335..341` for `k = 4`). -/
theorem run_x1_inner_loop {regions : MemoryRegions} {p k sb idx : Nat}
    {immC immT : BitVec 21} {B : Fin k → Fin k → Int} {bx0 x0 : Fin k → Int} {c1 : Int}
    (s : State) (hk : 3 ≤ k ∧ k ≤ 4) (hsb : SbOk p k sb) (hB_lo : BBase + 8 * (k * k) ≤ sb) (hperm : DimPerms p k regions)
    (hidx : idx + 7 < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hjC : 4096 + 4 * (idx + 2) + (signExtend21 immC).toInt = 4096 + 4 * 373)
    (hjT : 4096 + 4 * (idx + 4) + (signExtend21 immT).toInt = 4096 + 4 * 456)
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.SD .x27 .x21 (488 : BitVec 12))))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.JAL .x1 immC)))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.SD .x27 .x10 (480 : BitVec 12))))
    (d4 : (image.code[idx+4]?).bind decodeInstruction = some (.base (.JAL .x1 immT)))
    (d5 : (image.code[idx+5]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1 : BitVec 12))))
    (d6 : (image.code[idx+6]?).bind decodeInstruction = some (.base (.BGE .x22 .x21 (8168 : BitVec 13))))
    (hc1 : |c1| ≤ 3) (hs5 : s.getReg .x21 = BitVec.ofInt 64 (c1 - 1))
    (hs6 : s.getReg .x22 = BitVec.ofInt 64 (c1 + 1))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k) (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hs2 : s.getReg .x18 = BitVec.ofInt 64 (qform (gramMat B) bx0))
    (hB : HasB s k B) (hG : HasG s sb k (gramMat B)) (hD : HasD s sb k (gramMat B))
    (hLam : HasLam s sb k (gramMat B)) (hX : HasX s sb k x0) (hBX : HasBestX s sb k bx0)
    (hdet : (Matrix.of B).det ≠ 0) (hGbd : ∀ i j : Fin k, |gramMat B i j| ≤ 2 ^ 37)
    (hDpos : ∀ m ≤ k, 0 < bD (gramMat B) m) (hDbd : ∀ m, m ≤ 3 → m ≤ k → bD (gramMat B) m ≤ 2 ^ 108)
    (hred : ∀ i j : Nat, j < i → i < k → |2 * bLam (gramMat B) i j| ≤ bD (gramMat B) (j + 1))
    (hbx0_ne : bx0 ≠ 0) (hbx0_bd : ∀ j, |bx0 j| ≤ 5) (hbx0_le : qform (gramMat B) bx0 ≤ gramMat B ⟨0, by omega⟩ ⟨0, by omega⟩)
    (hx_hi : ∀ t : Fin k, 2 ≤ t.val → |x0 t| ≤ 3)
    (hnum_hi : ∀ v1 : Int, |v1 - c1| ≤ 1 →
      2 * |∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val),
            bLam (gramMat B) t.val 0 * Function.update x0 ⟨1, by omega⟩ v1 t| < 11 * bD (gramMat B) 1) :
    let G := gramMat B
    ∃ (bx : Fin k → Int) (x1 : Fin k → Int) (s' : State),
      GuardedRunsLe regions image s s' 38600 38600 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 7)) ∧
      HasB s' k B ∧ HasG s' sb k G ∧ HasD s' sb k G ∧ HasLam s' sb k G ∧
      HasX s' sb k x1 ∧ HasBestX s' sb k bx ∧
      (∀ t : Fin k, 2 ≤ t.val → x1 t = x0 t) ∧
      bx ≠ 0 ∧ (∀ j, |bx j| ≤ 5) ∧ qform G bx ≤ qform G bx0 ∧
      s'.getReg .x18 = BitVec.ofInt 64 (qform G bx) ∧
      (∀ y : Fin k → Int, y ≠ 0 → (∀ t : Fin k, 2 ≤ t.val → y t = x0 t) →
        |y ⟨1, by omega⟩ - c1| ≤ 1 → y ⟨0, by omega⟩ = c0Of G y → qform G bx ≤ qform G y) ∧
      (∀ r : Reg, r = .x19 ∨ r = .x20 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
        s'.getReg r = s.getReg r) ∧
      (∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW s' a = rdW s a) := by
  intro G
  have hsbl : sb + 640 < 2 ^ 64 := by simpa [SCRATCH_BYTES] using hsb.hi
  have hG00_bd : G ⟨0, by omega⟩ ⟨0, by omega⟩ ≤ 2 ^ 37 := (abs_le.mp (hGbd ⟨0, by omega⟩ ⟨0, by omega⟩)).2
  have hloop : ∀ (rem : Nat) (st : State) (bx x : Fin k → Int),
      rem ≤ 2 →
      st.pc = BitVec.ofNat 64 (4096 + 4 * idx) →
      st.getReg .x21 = BitVec.ofInt 64 (c1 + 1 - (rem : Int)) → st.getReg .x22 = BitVec.ofInt 64 (c1 + 1) →
      st.getReg .x26 = BitVec.ofNat 64 k → st.getReg .x27 = BitVec.ofNat 64 sb →
      st.getReg .x18 = BitVec.ofInt 64 (qform G bx) →
      HasB st k B → HasG st sb k G → HasD st sb k G → HasLam st sb k G →
      HasX st sb k x → HasBestX st sb k bx →
      (∀ t : Fin k, 2 ≤ t.val → x t = x0 t) →
      bx ≠ 0 → (∀ j, |bx j| ≤ 5) → qform G bx ≤ qform G bx0 →
      (∀ y : Fin k → Int, y ≠ 0 → (∀ t : Fin k, 2 ≤ t.val → y t = x0 t) →
        c1 - 1 ≤ y ⟨1, by omega⟩ → y ⟨1, by omega⟩ < c1 + 1 - (rem : Int) → y ⟨0, by omega⟩ = c0Of G y → qform G bx ≤ qform G y) →
      (∀ r : Reg, r = .x19 ∨ r = .x20 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
        st.getReg r = s.getReg r) →
      (∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW st a = rdW s a) →
      ∃ (bx' x' : Fin k → Int) (st' : State),
        GuardedRunsLe regions image st st' ((rem + 1) * 12860) ((rem + 1) * 12860) ∧
        st'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 7)) ∧
        HasB st' k B ∧ HasG st' sb k G ∧ HasD st' sb k G ∧ HasLam st' sb k G ∧
        HasX st' sb k x' ∧ HasBestX st' sb k bx' ∧
        (∀ t : Fin k, 2 ≤ t.val → x' t = x0 t) ∧
        bx' ≠ 0 ∧ (∀ j, |bx' j| ≤ 5) ∧ qform G bx' ≤ qform G bx0 ∧
        st'.getReg .x18 = BitVec.ofInt 64 (qform G bx') ∧
        (∀ y : Fin k → Int, y ≠ 0 → (∀ t : Fin k, 2 ≤ t.val → y t = x0 t) →
          |y ⟨1, by omega⟩ - c1| ≤ 1 → y ⟨0, by omega⟩ = c0Of G y → qform G bx' ≤ qform G y) ∧
        (∀ r : Reg, r = .x19 ∨ r = .x20 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
          st'.getReg r = s.getReg r) ∧
        (∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW st' a = rdW s a) := by
    intro rem
    induction rem with
    | zero =>
      intro st bx x _ hpc' h21 h22 h26 h27 h18 hB' hG' hD' hL' hX' hBX' htail hne hbd hle hcov hreg hmem
      have hv1_eq : c1 + 1 - (0 : Int) = c1 + 1 := by ring
      have hv1_bd : |c1 + 1| ≤ 4 := by have := abs_le.mp hc1; rw [abs_le]; constructor <;> omega
      obtain ⟨rsd, p1, hr1, hX1, hm1⟩ :=
        step_store_x (regions := regions) (j := 1) hsb hperm (by omega) hk.2 rfl (by omega) hpc' h27
          (by simpa [hv1_eq] using h21) (hv1_bd.trans (by decide)) hX' d0
      let a1 := execInstrBr st (.SD .x27 .x21 488)
      have hr1' : ∀ r : Reg, a1.getReg r = st.getReg r := hr1
      have hm1' : ∀ a, a < 2 ^ 64 → a ≠ xAddr sb 1 → rdW a1 a = rdW st a := hm1
      let x1 := Function.update x ⟨1, by omega⟩ (c1 + 1)
      have hnum : 2 * |∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val), bLam G t.val 0 * x1 t| < 11 * bD G 1 := by
        have hsum_eq : ∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val), bLam G t.val 0 * x1 t =
            ∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val),
              bLam G t.val 0 * Function.update x0 ⟨1, by omega⟩ (c1 + 1) t :=
          Finset.sum_congr rfl fun t ht => by
            congr 1; have h0t : 0 < t.val := (Finset.mem_filter.mp ht).2
            by_cases h1 : t = ⟨1, by omega⟩
            · rw [h1]; simp [x1]
            · simp only [x1, Function.update_of_ne h1]
              exact htail t (by have := Fin.val_ne_of_ne h1; dsimp at this; omega)
        rw [hsum_eq]; exact hnum_hi (c1 + 1) (by rw [abs_le]; constructor <;> omega)
      have hbx_i : |qform G bx| < 2 ^ 63 := by
        have hp := pos_qform_of_ne_zero B hdet bx hne
        rw [abs_of_pos hp]
        exact (hle.trans hbx0_le).trans_lt (hG00_bd.trans_lt (by norm_num))
      obtain ⟨bx', a2, rstep, pa2, hG2, hD2, hL2, hX2, hBX2, h18_2, hle_x, hmono, hor_bx, hr2, hm2, _⟩ :=
        enum_x1_step (regions := regions) a1 ⟨by omega, hk.2⟩ hsb hperm
          (hG'.of_eq hk.2 fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          (hD'.of_eq hk.2 fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          (hL'.of_eq hk.2 fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          hX1 (hBX'.of_eq hk.2 fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          hGbd hDpos hDbd hred
          (fun t ht => by
            by_cases h1 : t = ⟨1, by omega⟩
            · rw [h1]; simpa [x1] using hv1_bd.trans (by decide)
            · simp only [x1, Function.update_of_ne h1]
              rw [htail t (by have := Fin.val_ne_of_ne h1; dsimp at this; omega)]
              exact (hx_hi t (by have := Fin.val_ne_of_ne h1; dsimp at this; omega)).trans (by decide))
          hnum hbx_i ((hr1' .x26).trans h26) ((hr1' .x27).trans h27) ((hr1' .x18).trans h18)
          (by omega) p1 hjC hjT d1 d2 d3 d4
      let a3 := execInstrBr a2 (.ADDI .x21 .x21 1)
      let a4 := execInstrBr a3 (.BGE .x22 .x21 8168)
      have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 6)) := (pc_exec_addi_b ..).trans (b_pc_adv a2 (idx + 5) pa2)
      have r_tl := (b_pure (regions := regions) a2 (idx + 5) _ (by omega) pa2 d5).thenDo
        (b_pure (regions := regions) a3 (idx + 6) _ (by omega) pa3 d6)
      have ha3_21 : (a3.getReg .x21).toInt = c1 + 2 := by
        have h21_2 : a2.getReg .x21 = BitVec.ofInt 64 (c1 + 1) := by
          rw [hr2 .x21 (by simp), hr1' .x21]; simpa [hv1_eq] using h21
        have hv : a3.getReg .x21 = BitVec.ofInt 64 (c1 + 1) + 1#64 := by
          rw [show a3.getReg .x21 = a2.getReg .x21 + signExtend12 1 from gr_pc_eq (by decide), h21_2, bv64_sext_1']
        rw [hv, show (1#64 : Limb) = BitVec.ofInt 64 1 by decide, ← BitVec.ofInt_add,
          bv64_toInt_ofInt_b _ (by have := abs_le.mp hc1; omega) (by have := abs_le.mp hc1; omega)]
        omega
      have ha3_22 : (a3.getReg .x22).toInt = c1 + 1 := by
        have h22_2 : a2.getReg .x22 = BitVec.ofInt 64 (c1 + 1) := by
          rw [hr2 .x22 (by simp), hr1' .x22]; exact h22
        rw [getReg_exec_addi_ne_b _ _ _ _ (by decide), h22_2, bv64_toInt_ofInt_b]
        · have := abs_le.mp hc1; omega
        · have := abs_le.mp hc1; omega
      have hslt : (a3.getReg .x22).slt (a3.getReg .x21) = true := by
        simp only [BitVec.slt, ha3_22, ha3_21, decide_eq_true_eq]; omega
      have pa4 : a4.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 7)) := by
        dsimp only [a4, execInstrBr, MachineState.setPC]; rw [ite_eq_right (not_not.mpr hslt)]
        exact b_pc_adv a3 (idx + 6) pa3
      have hm_all : ∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW a4 a = rdW st a := fun a ha ho => by
        rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..), hm2 a ha ho, hm1' a ha (by unfold xAddr; omega)]
      have hbx'_ne : bx' ≠ 0 := by
        rcases hor_bx with h | ⟨hxnz, h, _⟩
        · rw [h]; exact hne
        · rw [h]; exact hxnz
      have hbx'_bd : ∀ j, |bx' j| ≤ 5 := by
        rcases hor_bx with h | ⟨_, _, h⟩
        · rw [h]; exact hbd
        · exact h
      have hcov' : ∀ y : Fin k → Int, y ≠ 0 → (∀ t : Fin k, 2 ≤ t.val → y t = x0 t) →
          |y ⟨1, by omega⟩ - c1| ≤ 1 → y ⟨0, by omega⟩ = c0Of G y → qform G bx' ≤ qform G y := by
        intro y hy hyt hy1 hyc
        have h1b := abs_le.mp hy1
        by_cases hlt : y ⟨1, by omega⟩ < c1 + 1
        · exact hmono.trans (hcov y hy hyt (by omega) (by simpa [hv1_eq] using hlt) hyc)
        · have hy1_eq : y ⟨1, by omega⟩ = c1 + 1 := by omega
          have hy_eq : y = Function.update x1 ⟨0, by omega⟩ (c0Of G x1) := by
            ext t
            by_cases h0 : t = ⟨0, by omega⟩
            · rw [h0, hyc]; simp only [Function.update_self, c0Of]; congr 2
              refine Finset.sum_congr rfl fun u hu => ?_
              have h0u : 0 < u.val := (Finset.mem_filter.mp hu).2; congr 1
              by_cases h1 : u = ⟨1, by omega⟩
              · rw [h1]; simp [x1, hy1_eq]
              · simp only [x1, Function.update_of_ne h1]
                rw [hyt u (by have := Fin.val_ne_of_ne h1; dsimp at this; omega), htail u (by have := Fin.val_ne_of_ne h1; dsimp at this; omega)]
            · rw [Function.update_of_ne h0]
              by_cases h1 : t = ⟨1, by omega⟩
              · rw [h1]; simp [x1, hy1_eq]
              · simp only [x1, Function.update_of_ne h1]
                rw [hyt t (by have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h1; dsimp at *; omega),
                  htail t (by have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h1; dsimp at *; omega)]
          rw [hy_eq] at hy ⊢; exact hle_x hy
      have htot := ((GuardedRunsLe.of_exact rsd).thenDo rstep).thenDo (GuardedRunsLe.of_exact r_tl)
      refine ⟨bx', Function.update x1 ⟨0, by omega⟩ (c0Of G x1), a4, htot.mono (by omega) (by simp only [instructionCycles]; omega), pa4,
        hB'.of_eq (fun a h1 h2 => hm_all a (by omega) (Or.inl (by omega))),
        hG2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]),
        hD2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]),
        hL2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]),
        hX2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]),
        hBX2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]),
        fun t ht => by
          have h0 : t ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have h1 : t ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [x1, Function.update_of_ne h0, Function.update_of_ne h1, htail t ht],
        hbx'_ne, hbx'_bd, hmono.trans hle,
        by rw [getReg_exec_bge_b, getReg_exec_addi_ne_b _ _ _ _ (by decide)]; exact h18_2,
        hcov',
        fun r hr => by
          rw [getReg_exec_bge_b, getReg_exec_addi_ne_b _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
            hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp), hr1' r]
          exact hreg r hr,
        fun a ha ho => (hm_all a ha ho).trans (hmem a ha ho)⟩
    | succ m ih =>
      intro st bx x hrem hpc' h21 h22 h26 h27 h18 hB' hG' hD' hL' hX' hBX' htail hne hbd hle hcov hreg hmem
      set v1 : Int := c1 + 1 - ((m + 1 : Nat) : Int)
      have hv1_bd : |v1| ≤ 4 := by have := abs_le.mp hc1; rw [abs_le]; constructor <;> omega
      obtain ⟨rsd, p1, hr1, hX1, hm1⟩ :=
        step_store_x (regions := regions) (j := 1) hsb hperm (by omega) hk.2 rfl (by omega) hpc' h27
          h21 (hv1_bd.trans (by decide)) hX' d0
      let a1 := execInstrBr st (.SD .x27 .x21 488)
      have hr1' : ∀ r : Reg, a1.getReg r = st.getReg r := hr1
      have hm1' : ∀ a, a < 2 ^ 64 → a ≠ xAddr sb 1 → rdW a1 a = rdW st a := hm1
      let x1 := Function.update x ⟨1, by omega⟩ v1
      have hnum : 2 * |∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val), bLam G t.val 0 * x1 t| < 11 * bD G 1 := by
        have hsum_eq : ∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val), bLam G t.val 0 * x1 t =
            ∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val),
              bLam G t.val 0 * Function.update x0 ⟨1, by omega⟩ v1 t :=
          Finset.sum_congr rfl fun t ht => by
            congr 1; have h0t : 0 < t.val := (Finset.mem_filter.mp ht).2
            by_cases h1 : t = ⟨1, by omega⟩
            · rw [h1]; simp [x1]
            · simp only [x1, Function.update_of_ne h1]; exact htail t (by have := Fin.val_ne_of_ne h1; dsimp at this; omega)
        rw [hsum_eq]; exact hnum_hi v1 (by rw [abs_le]; constructor <;> omega)
      have hbx_i : |qform G bx| < 2 ^ 63 := by
        have hp := pos_qform_of_ne_zero B hdet bx hne
        rw [abs_of_pos hp]
        exact (hle.trans hbx0_le).trans_lt (hG00_bd.trans_lt (by norm_num))
      obtain ⟨bx', a2, rstep, pa2, hG2, hD2, hL2, hX2, hBX2, h18_2, hle_x, hmono, hor_bx, hr2, hm2, _⟩ :=
        enum_x1_step (regions := regions) a1 ⟨by omega, hk.2⟩ hsb hperm
          (hG'.of_eq hk.2 fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          (hD'.of_eq hk.2 fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          (hL'.of_eq hk.2 fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          hX1 (hBX'.of_eq hk.2 fun a h1 h2 => hm1' a (by omega) (by unfold xAddr; omega))
          hGbd hDpos hDbd hred
          (fun t ht => by
            by_cases h1 : t = ⟨1, by omega⟩
            · rw [h1]; simpa [x1] using hv1_bd.trans (by decide)
            · simp only [x1, Function.update_of_ne h1]
              rw [htail t (by have := Fin.val_ne_of_ne h1; dsimp at this; omega)]
              exact (hx_hi t (by have := Fin.val_ne_of_ne h1; dsimp at this; omega)).trans (by decide))
          hnum hbx_i ((hr1' .x26).trans h26) ((hr1' .x27).trans h27) ((hr1' .x18).trans h18)
          (by omega) p1 hjC hjT d1 d2 d3 d4
      let a3 := execInstrBr a2 (.ADDI .x21 .x21 1)
      let a4 := execInstrBr a3 (.BGE .x22 .x21 8168)
      have pa3 : a3.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 6)) := (pc_exec_addi_b ..).trans (b_pc_adv a2 (idx + 5) pa2)
      have r_tl := (b_pure (regions := regions) a2 (idx + 5) _ (by omega) pa2 d5).thenDo
        (b_pure (regions := regions) a3 (idx + 6) _ (by omega) pa3 d6)
      have ha3_21 : a3.getReg .x21 = BitVec.ofInt 64 (c1 + 1 - (m : Int)) := by
        have h21_2 : a2.getReg .x21 = BitVec.ofInt 64 v1 := by rw [hr2 .x21 (by simp), hr1' .x21]; exact h21
        have hv : a3.getReg .x21 = BitVec.ofInt 64 v1 + 1#64 := by
          rw [show a3.getReg .x21 = a2.getReg .x21 + signExtend12 1 from gr_pc_eq (by decide), h21_2, bv64_sext_1']
        rw [hv, show (1#64 : Limb) = BitVec.ofInt 64 1 by decide, ← BitVec.ofInt_add]
        congr 1; omega
      have ha3_22 : a3.getReg .x22 = BitVec.ofInt 64 (c1 + 1) := by
        have h22_2 : a2.getReg .x22 = BitVec.ofInt 64 (c1 + 1) := by rw [hr2 .x22 (by simp), hr1' .x22]; exact h22
        rw [getReg_exec_addi_ne_b _ _ _ _ (by decide), h22_2]
      have hge : ¬((a3.getReg .x22).slt (a3.getReg .x21) = true) := by
        simp only [BitVec.slt, ha3_22, ha3_21, decide_eq_true_eq]
        rw [bv64_toInt_ofInt_b _ (by have := abs_le.mp hc1; omega) (by have := abs_le.mp hc1; omega),
          bv64_toInt_ofInt_b _ (by have := abs_le.mp hc1; omega) (by have := abs_le.mp hc1; omega)]
        omega
      have pa4 : a4.pc = BitVec.ofNat 64 (4096 + 4 * idx) := by
        dsimp only [a4, execInstrBr, MachineState.setPC]; rw [ite_eq_left hge, pa3]; exact pc_bge_back_b idx hidx
      have hm_all : ∀ a, a < 2 ^ 64 → (a < sb + 480 ∨ a = sb + 616 ∨ sb + 640 ≤ a) → rdW a4 a = rdW st a := fun a ha ho => by
        rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..), hm2 a ha ho, hm1' a ha (by unfold xAddr; omega)]
      have hbx'_ne : bx' ≠ 0 := by
        rcases hor_bx with h | ⟨hxnz, h, _⟩
        · rw [h]; exact hne
        · rw [h]; exact hxnz
      have hbx'_bd : ∀ j, |bx' j| ≤ 5 := by
        rcases hor_bx with h | ⟨_, _, h⟩
        · rw [h]; exact hbd
        · exact h
      have hcov' : ∀ y : Fin k → Int, y ≠ 0 → (∀ t : Fin k, 2 ≤ t.val → y t = x0 t) →
          c1 - 1 ≤ y ⟨1, by omega⟩ → y ⟨1, by omega⟩ < c1 + 1 - (m : Int) → y ⟨0, by omega⟩ = c0Of G y → qform G bx' ≤ qform G y := by
        intro y hy hyt hyl hyu hyc
        by_cases hlt : y ⟨1, by omega⟩ < v1
        · exact hmono.trans (hcov y hy hyt hyl hlt hyc)
        · have hy1_eq : y ⟨1, by omega⟩ = v1 := by omega
          have hy_eq : y = Function.update x1 ⟨0, by omega⟩ (c0Of G x1) := by
            ext t
            by_cases h0 : t = ⟨0, by omega⟩
            · rw [h0, hyc]; simp only [Function.update_self, c0Of]; congr 2
              refine Finset.sum_congr rfl fun u hu => ?_
              have h0u : 0 < u.val := (Finset.mem_filter.mp hu).2; congr 1
              by_cases h1 : u = ⟨1, by omega⟩
              · rw [h1]; simp [x1, hy1_eq]
              · simp only [x1, Function.update_of_ne h1]
                rw [hyt u (by have := Fin.val_ne_of_ne h1; dsimp at this; omega), htail u (by have := Fin.val_ne_of_ne h1; dsimp at this; omega)]
            · rw [Function.update_of_ne h0]
              by_cases h1 : t = ⟨1, by omega⟩
              · rw [h1]; simp [x1, hy1_eq]
              · simp only [x1, Function.update_of_ne h1]
                rw [hyt t (by have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h1; dsimp at *; omega),
                  htail t (by have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h1; dsimp at *; omega)]
          rw [hy_eq] at hy ⊢; exact hle_x hy
      have hr4 : ∀ r : Reg, r = .x19 ∨ r = .x20 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
          a4.getReg r = s.getReg r := by
        intro r hr
        rw [getReg_exec_bge_b, getReg_exec_addi_ne_b _ _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp), hr1' r]
        exact hreg r hr
      obtain ⟨bx'', x'', st', r_rest, pst', hBf, hGf, hDf, hLf, hXf, hBXf, htf, hnef, hbdf, hlef, h18f, hcovf, hregf, hmemf⟩ :=
        ih a4 bx' (Function.update x1 ⟨0, by omega⟩ (c0Of G x1)) (by omega) pa4
          ((getReg_exec_bge_b ..).trans ha3_21)
          ((getReg_exec_bge_b ..).trans ha3_22)
          (hr4 .x26 (by simp) |>.trans hs10) (hr4 .x27 (by simp) |>.trans hs11)
          (by rw [getReg_exec_bge_b, getReg_exec_addi_ne_b _ _ _ _ (by decide)]; exact h18_2)
          (hB'.of_eq (fun a h1 h2 => hm_all a (by omega) (Or.inl (by omega))))
          (hG2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
          (hD2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
          (hL2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
          (hX2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
          (hBX2.of_eq hk.2 (fun a _ _ => by rw [rdW_of_mem_eq_b (mem_exec_bge_b ..), rdW_of_mem_eq_b (mem_exec_addi_b ..)]))
          (fun t ht => by
            have h0 : t ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have h1 : t ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [x1, Function.update_of_ne h0, Function.update_of_ne h1, htail t ht])
          hbx'_ne hbx'_bd (hmono.trans hle) hcov' hr4 (fun a ha ho => (hm_all a ha ho).trans (hmem a ha ho))
      have htot : GuardedRunsLe regions image st a4 12857 12857 :=
        (((GuardedRunsLe.of_exact rsd).thenDo rstep).thenDo (GuardedRunsLe.of_exact r_tl)).mono
          (by omega) (by simp only [instructionCycles]; omega)
      exact ⟨bx'', x'', st', (htot.thenDo r_rest).mono (by omega) (by omega),
        pst', hBf, hGf, hDf, hLf, hXf, hBXf, htf, hnef, hbdf, hlef, h18f, hcovf, hregf, hmemf⟩
  obtain ⟨bx, x1, s', r, ps', hB', hG', hD', hL', hX', hBX', ht', hne', hbd', hle', h18', hcov', hr', hm'⟩ :=
    hloop 2 s bx0 x0 (by omega) hpc (by rw [show c1 + 1 - ((2 : Nat) : Int) = c1 - 1 by push_cast; ring]; exact hs5) hs6 hs10 hs11 hs2
      hB hG hD hLam hX hBX (fun _ _ => rfl) hbx0_ne hbx0_bd le_rfl (fun _ _ _ h1 h2 _ => by omega)
      (fun _ _ => rfl) (fun _ _ _ => rfl)
  exact ⟨bx, x1, s', r.mono (by omega) (by omega), ps', hB', hG', hD', hL', hX', hBX', ht', hne', hbd', hle', h18', hcov', hr', hm'⟩

end HermiteSVP.Dim4
