import RiscvArtifact
import Submission.Input

namespace HermiteSVP.Dim12

open Riscv RiscvCandidate RiscvZkvm.Rv64

private abbrev word := BitVec.ofNat 64
private def source (k row : Nat) : Nat := DIMENSION_INPUT_BASE + 8 * (1 + k * row)
private def destination (k row : Nat) : Nat := DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * row

private theorem address_bounds {k i j : Nat} (hk : k ≤ 12) (hi : i < k) (hj : j < k) :
    source k i + 8 ≤ destination k j ∧ destination k j + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
  have hsize := Nat.mul_le_mul hk hk
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem read_write_separate {k i j : Nat} (hk : k ≤ 12) (hi : i < k) (hj : j < k) :
    word (source k i) ≠ word (destination k j) := by
  obtain ⟨h, h64⟩ := address_bounds hk hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private structure CopyAccess (k : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < k, regions.permits RiscvArtifact.image (word (source k i)).toNat 8 false = true
  store : ∀ i < k, regions.permits RiscvArtifact.image (word (destination k i)).toNat 8 true = true

private theorem copyAccess {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 12) (S : Nat) :
    CopyAccess k (dimensionRegions p k RiscvArtifact.image S GAMMA_NUM GAMMA_DEN) := by
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp
  have ow : outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := outputLimbs_eq_one hp
  constructor
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source k i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (source k i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination k i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k GAMMA_NUM GAMMA_DEN)
        (destination k i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private structure CopyState (k pcIdx : Nat) (x5val : Word) (done : Nat)
    (input : Fin k → Word) (s : State) : Prop where
  pc : s.pc = word (4096 + 4 * pcIdx)
  r5 : s.getReg .x5 = x5val
  r10 : s.getReg .x10 = word DIMENSION_INPUT_BASE
  r11 : s.getReg .x11 = word (destination k 0)
  r12 : s.getReg .x12 = word k
  r13 : s.getReg .x13 = 1
  inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i
  outputs : ∀ i : Fin k, i.val < done → s.getMem (word (destination k i.val)) = input i

private theorem signExtend12_ofNat_small {m : Nat} (hm : m < 2048) :
    signExtend12 (BitVec.ofNat 12 m) = word m := by
  unfold signExtend12 word
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp [BitVec.toNat_setWidth]; omega
  · rw [BitVec.msb_eq_decide]
    simp [BitVec.toNat_ofNat]
    omega

private theorem step_copy_pair {k pcIdx row : Nat} {x5val : Word} {input : Fin k → Word}
    {s : State} {regions : MemoryRegions}
    (access : CopyAccess k regions) (hk : k ≤ 12) (hr : row < k) (hb : pcIdx < 2 ^ 40 - 2)
    (st : CopyState k pcIdx x5val row input s)
    (hld : (RiscvArtifact.image.code[pcIdx]?).bind decodeInstruction =
      some (.base (.LD .x6 .x10 (BitVec.ofNat 12 (8 + 8 * k * row)))))
    (hsd : (RiscvArtifact.image.code[pcIdx + 1]?).bind decodeInstruction =
      some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (8 * row))))) :
    ∃ next, GuardedRuns regions RiscvArtifact.image s next 2 2 ∧
      CopyState k (pcIdx + 2) x5val (row + 1) input next := by
  let offSrc : BitVec 12 := BitVec.ofNat 12 (8 + 8 * k * row)
  let offDst : BitVec 12 := BitVec.ofNat 12 (8 * row)
  have hSrcSmall : 8 + 8 * k * row < 2048 := by
    have hmul : k * row ≤ 12 * 11 := Nat.mul_le_mul hk (by omega)
    rw [Nat.mul_assoc]
    omega
  have hDstSmall : 8 * row < 2048 := by omega
  let s1 := execInstrBr s (.LD .x6 .x10 offSrc)
  let next := execInstrBr s1 (.SD .x11 .x6 offDst)

  have srcAddr : s.getReg .x10 + signExtend12 offSrc = word (source k row) := by
    rw [st.r10, signExtend12_ofNat_small hSrcSmall, ← BitVec.ofNat_add]
    congr 1; unfold source; ring
  have dstAddr : s1.getReg .x11 + signExtend12 offDst = word (destination k row) := by
    change s.getReg .x11 + signExtend12 offDst = _
    rw [st.r11, signExtend12_ofNat_small hDstSmall, ← BitVec.ofNat_add]
    congr 1

  obtain ⟨_, inMem⟩ := address_bounds hk hr hr
  have srcMem : source k row + 8 ≤ MEMORY_BYTES := by
    have := (address_bounds hk hr hr).1; omega
  have loadOK : accessValid (s.getReg .x10 + signExtend12 offSrc) 8 = true := by
    rw [srcAddr]; exact access_word srcMem (by unfold source DIMENSION_INPUT_BASE; omega)
  have storeOK : accessValid (s1.getReg .x11 + signExtend12 offDst) 8 = true := by
    rw [dstAddr]; exact access_word inMem (by unfold destination DIMENSION_INPUT_BASE; omega)

  have at1 : s1.pc = word (4096 + 4 * (pcIdx + 1)) := by
    change s.pc + 4 = _
    rw [st.pc]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have at2 : next.pc = word (4096 + 4 * (pcIdx + 2)) := by
    change s1.pc + 4 = _
    rw [at1]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1

  have r1 : GuardedRuns regions RiscvArtifact.image s s1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code RiscvArtifact.image s pcIdx (.base (.LD .x6 .x10 offSrc)) (by omega) st.pc hld)
    · change regions.permits RiscvArtifact.image (s.getReg .x10 + signExtend12 offSrc).toNat 8 false = true
      rw [srcAddr]; exact access.load row hr
    change (if accessValid (s.getReg .x10 + signExtend12 offSrc) 8 then some s1 else none) = _
    rw [loadOK]; rfl

  have r2 : GuardedRuns regions RiscvArtifact.image s1 next 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code RiscvArtifact.image s1 (pcIdx + 1) (.base (.SD .x11 .x6 offDst)) (by omega) at1 hsd)
    · change regions.permits RiscvArtifact.image (s1.getReg .x11 + signExtend12 offDst).toNat 8 true = true
      rw [dstAddr]; exact access.store row hr
    change (if accessValid (s1.getReg .x11 + signExtend12 offDst) 8 then some next else none) = _
    rw [storeOK]; rfl

  refine ⟨next, r1.thenDo r2, ?_⟩
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination k row) then input ⟨row, hr⟩ else s.getMem a := by
    change (s.setMem (s1.getReg .x11 + signExtend12 offDst)
      (s.getMem (s.getReg .x10 + signExtend12 offSrc))).getMem a = _
    rw [readMem_writeMem, dstAddr, srcAddr, st.inputs ⟨row, hr⟩]

  refine ⟨at2, st.r5, st.r10, st.r11, st.r12, st.r13, ?_, ?_⟩
  · intro i; rw [nextMem, if_neg (read_write_separate hk i.isLt hr), st.inputs]
  · intro i hi
    by_cases heq : i.val = row
    · subst row; rw [nextMem, if_pos rfl]
    · have hbi := (address_bounds hk hr i.isLt).2
      unfold MEMORY_BYTES at hbi inMem
      have hne : word (destination k i.val) ≠ word (destination k row) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg hne, st.outputs i (by omega)]

private theorem step_copy_range {k baseIdx : Nat} {x5val : Word} {input : Fin k → Word}
    {s : State} {regions : MemoryRegions}
    (access : CopyAccess k regions) (hk : k ≤ 12) (hb : baseIdx < 2 ^ 39)
    (count : Nat) (hcount : 1 + count ≤ k)
    (st : CopyState k baseIdx x5val 1 input s)
    (hcode : ∀ j < count,
      (RiscvArtifact.image.code[baseIdx + 2 * j]?).bind decodeInstruction =
        some (.base (.LD .x6 .x10 (BitVec.ofNat 12 (8 + 8 * k * (1 + j))))) ∧
      (RiscvArtifact.image.code[baseIdx + 2 * j + 1]?).bind decodeInstruction =
        some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (8 * (1 + j)))))) :
    ∃ next, GuardedRuns regions RiscvArtifact.image s next (2 * count) (2 * count) ∧
      CopyState k (baseIdx + 2 * count) x5val (1 + count) input next := by
  induction count with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, st⟩
  | succ m ih =>
    obtain ⟨mid, run1, st1⟩ := ih (by omega) (fun j hj => hcode j (by omega))
    obtain ⟨hld, hsd⟩ := hcode m (by omega)
    obtain ⟨fin, run2, st2⟩ := step_copy_pair access hk (by omega) (by omega) st1 hld hsd
    refine ⟨fin, by simpa only [Nat.mul_succ] using run1.thenDo run2, ?_⟩
    simpa only [Nat.mul_succ, Nat.add_assoc] using st2

private theorem step_addi_x5 {k pcIdx done : Nat} {x5val : Word} {input : Fin k → Word}
    {s : State} {regions : MemoryRegions}
    (rs : Reg) (imm : BitVec 12) (hb : pcIdx < 2 ^ 40 - 1)
    (st : CopyState k pcIdx x5val done input s)
    (hins : (RiscvArtifact.image.code[pcIdx]?).bind decodeInstruction =
      some (.base (.ADDI .x5 rs imm))) :
    ∃ next, GuardedRuns regions RiscvArtifact.image s next 1 1 ∧
      CopyState k (pcIdx + 1) (s.getReg rs + signExtend12 imm) done input next := by
  let next := execInstrBr s (.ADDI .x5 rs imm)
  have at1 : next.pc = word (4096 + 4 * (pcIdx + 1)) := by
    change s.pc + 4 = _
    rw [st.pc]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have r1 : GuardedRuns regions RiscvArtifact.image s next 1 1 :=
    GuardedRuns.ordinary
      (fetch_of_code RiscvArtifact.image s pcIdx (.base (.ADDI .x5 rs imm)) (by omega) st.pc hins)
      rfl rfl
  exact ⟨next, r1, ⟨at1, rfl, st.r10, st.r11, st.r12, st.r13, st.inputs, st.outputs⟩⟩

private theorem step_bne_taken {k pcIdx targetIdx done : Nat} {x5val : Word} {input : Fin k → Word}
    {s : State} {regions : MemoryRegions}
    (rs2 : Reg) (off : BitVec 13) (hb : pcIdx < 2 ^ 40)
    (st : CopyState k pcIdx x5val done input s)
    (hins : (RiscvArtifact.image.code[pcIdx]?).bind decodeInstruction =
      some (.base (.BNE .x5 rs2 off)))
    (hne : s.getReg .x5 ≠ s.getReg rs2)
    (htgt : word (4096 + 4 * pcIdx) + signExtend13 off = word (4096 + 4 * targetIdx)) :
    ∃ next, GuardedRuns regions RiscvArtifact.image s next 1 1 ∧
      CopyState k targetIdx x5val done input next := by
  let next := execInstrBr s (.BNE .x5 rs2 off)
  have r1 : GuardedRuns regions RiscvArtifact.image s next 1 1 :=
    GuardedRuns.ordinary
      (fetch_of_code RiscvArtifact.image s pcIdx (.base (.BNE .x5 rs2 off)) (by omega) st.pc hins)
      rfl rfl
  have hpc : next.pc = word (4096 + 4 * targetIdx) := by
    simp [next, execInstrBr, hne, MachineState.setPC, st.pc, htgt]
  have hregs (r : Reg) : next.getReg r = s.getReg r := by
    simp [next, execInstrBr, hne]
  have hmem (a : Word) : next.getMem a = s.getMem a := by
    simp [next, execInstrBr, hne]
  exact ⟨next, r1, ⟨hpc, by rw [hregs]; exact st.r5, by rw [hregs]; exact st.r10,
    by rw [hregs]; exact st.r11, by rw [hregs]; exact st.r12, by rw [hregs]; exact st.r13,
    fun i => by rw [hmem]; exact st.inputs i, fun i hi => by rw [hmem]; exact st.outputs i hi⟩⟩

private theorem step_bne_not_taken {k pcIdx done : Nat} {x5val : Word} {input : Fin k → Word}
    {s : State} {regions : MemoryRegions}
    (rs2 : Reg) (off : BitVec 13) (hb : pcIdx < 2 ^ 40 - 1)
    (st : CopyState k pcIdx x5val done input s)
    (hins : (RiscvArtifact.image.code[pcIdx]?).bind decodeInstruction =
      some (.base (.BNE .x5 rs2 off)))
    (heq : s.getReg .x5 = s.getReg rs2) :
    ∃ next, GuardedRuns regions RiscvArtifact.image s next 1 1 ∧
      CopyState k (pcIdx + 1) x5val done input next := by
  let next := execInstrBr s (.BNE .x5 rs2 off)
  have r1 : GuardedRuns regions RiscvArtifact.image s next 1 1 :=
    GuardedRuns.ordinary
      (fetch_of_code RiscvArtifact.image s pcIdx (.base (.BNE .x5 rs2 off)) (by omega) st.pc hins)
      rfl rfl
  have hpc : next.pc = word (4096 + 4 * (pcIdx + 1)) := by
    simp [next, execInstrBr, heq, MachineState.setPC, st.pc]
    change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have hregs (r : Reg) : next.getReg r = s.getReg r := by
    simp [next, execInstrBr, heq]
  have hmem (a : Word) : next.getMem a = s.getMem a := by
    simp [next, execInstrBr, heq]
  exact ⟨next, r1, ⟨hpc, by rw [hregs]; exact st.r5, by rw [hregs]; exact st.r10,
    by rw [hregs]; exact st.r11, by rw [hregs]; exact st.r12, by rw [hregs]; exact st.r13,
    fun i => by rw [hmem]; exact st.inputs i, fun i hi => by rw [hmem]; exact st.outputs i hi⟩⟩

private theorem finish_k12_halt {k pcIdx steps : Nat} {input : Fin k → Word}
    {s0 s : State} {regions : MemoryRegions} {fuel : Nat}
    (hb : pcIdx < 2 ^ 40 - 2)
    (hfuel : steps + 2 ≤ fuel)
    (pre : GuardedRuns regions RiscvArtifact.image s0 s steps steps)
    (st : CopyState k pcIdx 1 k input s)
    (hzero : (RiscvArtifact.image.code[pcIdx]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x0 0)))
    (hecall : (RiscvArtifact.image.code[pcIdx + 1]?).bind decodeInstruction =
      some (.base .ECALL)) :
    let res := execute RiscvArtifact.image fuel s0 (some regions)
    res.exit = .success ∧
      (∀ i : Fin k, res.state.getMem (word (destination k i.val)) = input i) ∧
      res.cycles = steps + 2 := by
  let s1 := execInstrBr s (.ADDI .x10 .x0 0)
  have at1 : s1.pc = word (4096 + 4 * (pcIdx + 1)) := by
    change s.pc + 4 = _
    rw [st.pc]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have rZero : GuardedRuns regions RiscvArtifact.image s s1 1 1 :=
    GuardedRuns.ordinary
      (fetch_of_code RiscvArtifact.image s pcIdx (.base (.ADDI .x10 .x0 0)) (by omega) st.pc hzero)
      rfl rfl
  have all := pre.thenDo rZero
  have halted := all.halt_success
    (fetch_of_code RiscvArtifact.image s1 (pcIdx + 1) (.base .ECALL) (by omega) at1 hecall)
    st.r5 rfl (fuel - (steps + 2))
  dsimp only
  rw [show fuel = (steps + 1) + (fuel - (steps + 2) + 1) by omega, halted]
  exact ⟨rfl, fun i => st.outputs i i.isLt, rfl⟩

private theorem finish_general_halt {k pcIdx steps : Nat} {x5val : Word} {input : Fin k → Word}
    {s0 s : State} {regions : MemoryRegions} {fuel : Nat}
    (hb : pcIdx < 2 ^ 40 - 3)
    (hfuel : steps + 3 ≤ fuel)
    (pre : GuardedRuns regions RiscvArtifact.image s0 s steps steps)
    (st : CopyState k pcIdx x5val k input s)
    (hone : (RiscvArtifact.image.code[pcIdx]?).bind decodeInstruction =
      some (.base (.ADDI .x5 .x0 1)))
    (hzero : (RiscvArtifact.image.code[pcIdx + 1]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x0 0)))
    (hecall : (RiscvArtifact.image.code[pcIdx + 2]?).bind decodeInstruction =
      some (.base .ECALL)) :
    let res := execute RiscvArtifact.image fuel s0 (some regions)
    res.exit = .success ∧
      (∀ i : Fin k, res.state.getMem (word (destination k i.val)) = input i) ∧
      res.cycles = steps + 3 := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = word (4096 + 4 * (pcIdx + 1)) := by
    change s.pc + 4 = _
    rw [st.pc]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have at2 : s2.pc = word (4096 + 4 * (pcIdx + 2)) := by
    change s1.pc + 4 = _
    rw [at1]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have rOne : GuardedRuns regions RiscvArtifact.image s s1 1 1 :=
    GuardedRuns.ordinary
      (fetch_of_code RiscvArtifact.image s pcIdx (.base (.ADDI .x5 .x0 1)) (by omega) st.pc hone)
      rfl rfl
  have rZero : GuardedRuns regions RiscvArtifact.image s1 s2 1 1 :=
    GuardedRuns.ordinary
      (fetch_of_code RiscvArtifact.image s1 (pcIdx + 1) (.base (.ADDI .x10 .x0 0)) (by omega) at1 hzero)
      rfl rfl
  have all := pre.thenDo rOne |>.thenDo rZero
  have halted := all.halt_success
    (fetch_of_code RiscvArtifact.image s2 (pcIdx + 2) (.base .ECALL) (by omega) at2 hecall)
    rfl rfl (fuel - (steps + 3))
  dsimp only
  rw [show fuel = (steps + 1 + 1) + (fuel - (steps + 3) + 1) by omega, halted]
  exact ⟨rfl, fun i => st.outputs i i.isLt, rfl⟩

/-- Macro-free helper: take one `addi x5, x5, 1; bne x5, x0, target` hop when `x5 + 1 ≠ 0`. -/
private theorem dispatch_hop {k pcIdx targetIdx : Nat} {x5val : Word} {input : Fin k → Word}
    {s : State} {regions : MemoryRegions}
    (off : BitVec 13) (hb : pcIdx < 2 ^ 40 - 2)
    (st : CopyState k pcIdx x5val 1 input s)
    (hadd : (RiscvArtifact.image.code[pcIdx]?).bind decodeInstruction =
      some (.base (.ADDI .x5 .x5 1)))
    (hbne : (RiscvArtifact.image.code[pcIdx + 1]?).bind decodeInstruction =
      some (.base (.BNE .x5 .x0 off)))
    (hne : x5val + signExtend12 1 ≠ 0)
    (htgt : word (4096 + 4 * (pcIdx + 1)) + signExtend13 off = word (4096 + 4 * targetIdx)) :
    ∃ next, GuardedRuns regions RiscvArtifact.image s next 2 2 ∧
      CopyState k targetIdx (x5val + signExtend12 1) 1 input next := by
  obtain ⟨s1, r1, st1⟩ := step_addi_x5 .x5 1 (by omega) st hadd
  rw [st.r5] at st1
  obtain ⟨s2, r2, st2⟩ := step_bne_taken .x0 off (by omega) st1 hbne
    (by rw [st1.r5]; exact hne) htgt
  exact ⟨s2, r1.thenDo r2, st2⟩

/-- Helper: match `addi x5, x5, 1; bne x5, x0, _` when `x5 + 1 = 0`, then copy rows `1..k-1` and halt. -/
private theorem dispatch_match_and_finish {k pcIdx steps : Nat} {x5val : Word} {input : Fin k → Word}
    {s0 s : State} {regions : MemoryRegions} {fuel : Nat}
    (access : CopyAccess k regions) (hk_pos : 2 ≤ k) (hk_le : k ≤ 12)
    (off : BitVec 13) (hb : pcIdx < 2 ^ 38)
    (hfuel : steps + 2 + 2 * (k - 1) + 3 ≤ fuel)
    (pre : GuardedRuns regions RiscvArtifact.image s0 s steps steps)
    (st : CopyState k pcIdx x5val 1 input s)
    (hadd : (RiscvArtifact.image.code[pcIdx]?).bind decodeInstruction =
      some (.base (.ADDI .x5 .x5 1)))
    (hbne : (RiscvArtifact.image.code[pcIdx + 1]?).bind decodeInstruction =
      some (.base (.BNE .x5 .x0 off)))
    (heq : x5val + signExtend12 1 = 0)
    (hcopy : ∀ j < k - 1,
      (RiscvArtifact.image.code[(pcIdx + 2) + 2 * j]?).bind decodeInstruction =
        some (.base (.LD .x6 .x10 (BitVec.ofNat 12 (8 + 8 * k * (1 + j))))) ∧
      (RiscvArtifact.image.code[(pcIdx + 2) + 2 * j + 1]?).bind decodeInstruction =
        some (.base (.SD .x11 .x6 (BitVec.ofNat 12 (8 * (1 + j))))))
    (hone : (RiscvArtifact.image.code[(pcIdx + 2) + 2 * (k - 1)]?).bind decodeInstruction =
      some (.base (.ADDI .x5 .x0 1)))
    (hzero : (RiscvArtifact.image.code[(pcIdx + 2) + 2 * (k - 1) + 1]?).bind decodeInstruction =
      some (.base (.ADDI .x10 .x0 0)))
    (hecall : (RiscvArtifact.image.code[(pcIdx + 2) + 2 * (k - 1) + 2]?).bind decodeInstruction =
      some (.base .ECALL)) :
    let res := execute RiscvArtifact.image fuel s0 (some regions)
    res.exit = .success ∧
      (∀ i : Fin k, res.state.getMem (word (destination k i.val)) = input i) ∧
      res.cycles = steps + 2 + 2 * (k - 1) + 3 := by
  obtain ⟨s1, r1, st1⟩ := step_addi_x5 .x5 1 (by omega) st hadd
  rw [st.r5] at st1
  obtain ⟨s2, r2, st2⟩ := step_bne_not_taken .x0 off (by omega) st1 hbne (by rw [st1.r5]; exact heq)
  obtain ⟨s3, r3, st3⟩ := step_copy_range access hk_le (by omega) (k - 1) (by omega) st2 hcopy
  have hdone : 1 + (k - 1) = k := by omega
  rw [hdone] at st3
  have pre' := pre.thenDo r1 |>.thenDo r2 |>.thenDo r3
  obtain ⟨hex, hout, hcyc⟩ := finish_general_halt (by omega) (by omega) pre' st3 hone hzero hecall
  exact ⟨hex, hout, by omega⟩

private theorem execute_dispatch {k fuel : Nat} (s0 : State) (input : Fin k → Word)
    {regions : MemoryRegions} (access : CopyAccess k regions) (pos : 0 < k) (hk : k ≤ 12)
    (enough : 28 ≤ fuel)
    (init : CopyState k 0 0 0 input s0) :
    let res := execute RiscvArtifact.image fuel s0 (some regions)
    res.exit = .success ∧
      (∀ i : Fin k, res.state.getMem (word (destination k i.val)) = input i) ∧
      res.cycles ≤ 28 := by
  -- Shared row 0 copy (2 cycles), then addi x5, x12, -11 (1 cycle)
  obtain ⟨s1, r_row0, st1⟩ := step_copy_pair access hk pos (by decide) init rfl rfl
  obtain ⟨s2, r_sub, st2⟩ := step_addi_x5 .x12 (-11) (by decide) st1 rfl
  rw [st1.r12] at st2
  have pre3 := r_row0.thenDo r_sub
  -- Case split on concrete k ∈ {1, ..., 12}
  have hk_cases : k = 12 ∨ k = 11 ∨ k = 10 ∨ k = 9 ∨ k = 8 ∨ k = 7 ∨
                  k = 6 ∨ k = 5 ∨ k = 4 ∨ k = 3 ∨ k = 2 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- k = 12: 2 + 1 + 1 + 22 + 2 = 28 cycles
    obtain ⟨s3, r_bne, st3⟩ := step_bne_not_taken .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide)
    have hx5 : word 12 + signExtend12 (-11) = 1 := by decide
    rw [hx5] at st3
    obtain ⟨s4, r_cp, st4⟩ := step_copy_range access (by omega) (by decide) 11 (by omega) st3
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩)
    obtain ⟨hex, hout, hcyc⟩ := finish_k12_halt (fuel := fuel) (steps := 26) (by decide) (by omega)
      (pre3.thenDo r_bne |>.thenDo r_cp) st4 rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 11: 2 + 1 + 1 + 1 + 20 + 3 = 28 cycles
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_not_taken .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ = 0; decide)
    obtain ⟨s5, r_cp, st5⟩ := step_copy_range access (by omega) (by decide) 10 (by omega) st4
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩)
    obtain ⟨hex, hout, hcyc⟩ := finish_general_halt (fuel := fuel) (steps := 25) (by decide) (by omega)
      (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_cp) st5 rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 10: 4 + 1 + 2 + 18 + 3 = 28 cycles
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := dispatch_match_and_finish (fuel := fuel) access (by omega) (by omega) 88 (by decide)
      (by omega) (pre3.thenDo r_b12 |>.thenDo r_b11) st4 rfl rfl (by decide)
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩) rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 9: 5 + 2 + 2 + 16 + 3 = 28 cycles
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨s5, r_h10, st5⟩ := dispatch_hop (targetIdx := 75) 88 (by decide) st4 rfl rfl
      (by decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := dispatch_match_and_finish (fuel := fuel) access (by omega) (by omega) 80 (by decide)
      (by omega) (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_h10) st5
      rfl rfl (by decide)
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩) rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 8
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨s5, r_h10, st5⟩ := dispatch_hop (targetIdx := 75) 88 (by decide) st4 rfl rfl
      (by decide) (by decide)
    obtain ⟨s6, r_h9, st6⟩ := dispatch_hop (targetIdx := 96) 80 (by decide) st5 rfl rfl
      (by decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := dispatch_match_and_finish (fuel := fuel) access (by omega) (by omega) 72 (by decide)
      (by omega) (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_h10 |>.thenDo r_h9) st6
      rfl rfl (by decide)
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩) rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 7
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨s5, r_h10, st5⟩ := dispatch_hop (targetIdx := 75) 88 (by decide) st4 rfl rfl
      (by decide) (by decide)
    obtain ⟨s6, r_h9, st6⟩ := dispatch_hop (targetIdx := 96) 80 (by decide) st5 rfl rfl
      (by decide) (by decide)
    obtain ⟨s7, r_h8, st7⟩ := dispatch_hop (targetIdx := 115) 72 (by decide) st6 rfl rfl
      (by decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := dispatch_match_and_finish (fuel := fuel) access (by omega) (by omega) 64 (by decide)
      (by omega) (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_h10 |>.thenDo r_h9 |>.thenDo r_h8) st7
      rfl rfl (by decide)
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩) rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 6
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨s5, r_h10, st5⟩ := dispatch_hop (targetIdx := 75) 88 (by decide) st4 rfl rfl
      (by decide) (by decide)
    obtain ⟨s6, r_h9, st6⟩ := dispatch_hop (targetIdx := 96) 80 (by decide) st5 rfl rfl
      (by decide) (by decide)
    obtain ⟨s7, r_h8, st7⟩ := dispatch_hop (targetIdx := 115) 72 (by decide) st6 rfl rfl
      (by decide) (by decide)
    obtain ⟨s8, r_h7, st8⟩ := dispatch_hop (targetIdx := 132) 64 (by decide) st7 rfl rfl
      (by decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := dispatch_match_and_finish (fuel := fuel) access (by omega) (by omega) 56 (by decide)
      (by omega) (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_h10 |>.thenDo r_h9 |>.thenDo r_h8 |>.thenDo r_h7) st8
      rfl rfl (by decide)
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩) rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 5
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨s5, r_h10, st5⟩ := dispatch_hop (targetIdx := 75) 88 (by decide) st4 rfl rfl
      (by decide) (by decide)
    obtain ⟨s6, r_h9, st6⟩ := dispatch_hop (targetIdx := 96) 80 (by decide) st5 rfl rfl
      (by decide) (by decide)
    obtain ⟨s7, r_h8, st7⟩ := dispatch_hop (targetIdx := 115) 72 (by decide) st6 rfl rfl
      (by decide) (by decide)
    obtain ⟨s8, r_h7, st8⟩ := dispatch_hop (targetIdx := 132) 64 (by decide) st7 rfl rfl
      (by decide) (by decide)
    obtain ⟨s9, r_h6, st9⟩ := dispatch_hop (targetIdx := 147) 56 (by decide) st8 rfl rfl
      (by decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := dispatch_match_and_finish (fuel := fuel) access (by omega) (by omega) 48 (by decide)
      (by omega)
      (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_h10 |>.thenDo r_h9 |>.thenDo r_h8 |>.thenDo r_h7 |>.thenDo r_h6)
      st9 rfl rfl (by decide)
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩) rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 4
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨s5, r_h10, st5⟩ := dispatch_hop (targetIdx := 75) 88 (by decide) st4 rfl rfl
      (by decide) (by decide)
    obtain ⟨s6, r_h9, st6⟩ := dispatch_hop (targetIdx := 96) 80 (by decide) st5 rfl rfl
      (by decide) (by decide)
    obtain ⟨s7, r_h8, st7⟩ := dispatch_hop (targetIdx := 115) 72 (by decide) st6 rfl rfl
      (by decide) (by decide)
    obtain ⟨s8, r_h7, st8⟩ := dispatch_hop (targetIdx := 132) 64 (by decide) st7 rfl rfl
      (by decide) (by decide)
    obtain ⟨s9, r_h6, st9⟩ := dispatch_hop (targetIdx := 147) 56 (by decide) st8 rfl rfl
      (by decide) (by decide)
    obtain ⟨s10, r_h5, st10⟩ := dispatch_hop (targetIdx := 160) 48 (by decide) st9 rfl rfl
      (by decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := dispatch_match_and_finish (fuel := fuel) access (by omega) (by omega) 40 (by decide)
      (by omega)
      (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_h10 |>.thenDo r_h9 |>.thenDo r_h8
        |>.thenDo r_h7 |>.thenDo r_h6 |>.thenDo r_h5)
      st10 rfl rfl (by decide)
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩) rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 3
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨s5, r_h10, st5⟩ := dispatch_hop (targetIdx := 75) 88 (by decide) st4 rfl rfl
      (by decide) (by decide)
    obtain ⟨s6, r_h9, st6⟩ := dispatch_hop (targetIdx := 96) 80 (by decide) st5 rfl rfl
      (by decide) (by decide)
    obtain ⟨s7, r_h8, st7⟩ := dispatch_hop (targetIdx := 115) 72 (by decide) st6 rfl rfl
      (by decide) (by decide)
    obtain ⟨s8, r_h7, st8⟩ := dispatch_hop (targetIdx := 132) 64 (by decide) st7 rfl rfl
      (by decide) (by decide)
    obtain ⟨s9, r_h6, st9⟩ := dispatch_hop (targetIdx := 147) 56 (by decide) st8 rfl rfl
      (by decide) (by decide)
    obtain ⟨s10, r_h5, st10⟩ := dispatch_hop (targetIdx := 160) 48 (by decide) st9 rfl rfl
      (by decide) (by decide)
    obtain ⟨s11, r_h4, st11⟩ := dispatch_hop (targetIdx := 171) 40 (by decide) st10 rfl rfl
      (by decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := dispatch_match_and_finish (fuel := fuel) access (by omega) (by omega) 32 (by decide)
      (by omega)
      (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_h10 |>.thenDo r_h9 |>.thenDo r_h8
        |>.thenDo r_h7 |>.thenDo r_h6 |>.thenDo r_h5 |>.thenDo r_h4)
      st11 rfl rfl (by decide)
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩) rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 2
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨s5, r_h10, st5⟩ := dispatch_hop (targetIdx := 75) 88 (by decide) st4 rfl rfl
      (by decide) (by decide)
    obtain ⟨s6, r_h9, st6⟩ := dispatch_hop (targetIdx := 96) 80 (by decide) st5 rfl rfl
      (by decide) (by decide)
    obtain ⟨s7, r_h8, st7⟩ := dispatch_hop (targetIdx := 115) 72 (by decide) st6 rfl rfl
      (by decide) (by decide)
    obtain ⟨s8, r_h7, st8⟩ := dispatch_hop (targetIdx := 132) 64 (by decide) st7 rfl rfl
      (by decide) (by decide)
    obtain ⟨s9, r_h6, st9⟩ := dispatch_hop (targetIdx := 147) 56 (by decide) st8 rfl rfl
      (by decide) (by decide)
    obtain ⟨s10, r_h5, st10⟩ := dispatch_hop (targetIdx := 160) 48 (by decide) st9 rfl rfl
      (by decide) (by decide)
    obtain ⟨s11, r_h4, st11⟩ := dispatch_hop (targetIdx := 171) 40 (by decide) st10 rfl rfl
      (by decide) (by decide)
    obtain ⟨s12, r_h3, st12⟩ := dispatch_hop (targetIdx := 180) 32 (by decide) st11 rfl rfl
      (by decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := dispatch_match_and_finish (fuel := fuel) access (by omega) (by omega) 12 (by decide)
      (by omega)
      (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_h10 |>.thenDo r_h9 |>.thenDo r_h8
        |>.thenDo r_h7 |>.thenDo r_h6 |>.thenDo r_h5 |>.thenDo r_h4 |>.thenDo r_h3)
      st12 rfl rfl (by decide)
      (by intro j hj; interval_cases j <;> exact ⟨rfl, rfl⟩) rfl rfl rfl
    exact ⟨hex, hout, by omega⟩
  · -- k = 1: 26 cycles (jumps straight to shared L_k1_epilogue at idx 184)
    obtain ⟨s3, r_b12, st3⟩ := step_bne_taken (targetIdx := 28) .x13 100 (by decide) st2 rfl
      (by rw [st2.r5, st2.r13]; decide) (by decide)
    obtain ⟨s4, r_b11, st4⟩ := step_bne_taken (targetIdx := 52) .x0 96 (by decide) st3 rfl
      (by rw [st3.r5]; change _ ≠ 0; decide) (by decide)
    obtain ⟨s5, r_h10, st5⟩ := dispatch_hop (targetIdx := 75) 88 (by decide) st4 rfl rfl
      (by decide) (by decide)
    obtain ⟨s6, r_h9, st6⟩ := dispatch_hop (targetIdx := 96) 80 (by decide) st5 rfl rfl
      (by decide) (by decide)
    obtain ⟨s7, r_h8, st7⟩ := dispatch_hop (targetIdx := 115) 72 (by decide) st6 rfl rfl
      (by decide) (by decide)
    obtain ⟨s8, r_h7, st8⟩ := dispatch_hop (targetIdx := 132) 64 (by decide) st7 rfl rfl
      (by decide) (by decide)
    obtain ⟨s9, r_h6, st9⟩ := dispatch_hop (targetIdx := 147) 56 (by decide) st8 rfl rfl
      (by decide) (by decide)
    obtain ⟨s10, r_h5, st10⟩ := dispatch_hop (targetIdx := 160) 48 (by decide) st9 rfl rfl
      (by decide) (by decide)
    obtain ⟨s11, r_h4, st11⟩ := dispatch_hop (targetIdx := 171) 40 (by decide) st10 rfl rfl
      (by decide) (by decide)
    obtain ⟨s12, r_h3, st12⟩ := dispatch_hop (targetIdx := 180) 32 (by decide) st11 rfl rfl
      (by decide) (by decide)
    obtain ⟨s13, r_h2, st13⟩ := dispatch_hop (targetIdx := 184) 12 (by decide) st12 rfl rfl
      (by decide) (by decide)
    obtain ⟨hex, hout, hcyc⟩ := finish_general_halt (fuel := fuel) (steps := 23) (by decide) (by omega)
      (pre3.thenDo r_b12 |>.thenDo r_b11 |>.thenDo r_h10 |>.thenDo r_h9 |>.thenDo r_h8
        |>.thenDo r_h7 |>.thenDo r_h6 |>.thenDo r_h5 |>.thenDo r_h4 |>.thenDo r_h3 |>.thenDo r_h2)
      st13 rfl rfl rfl
    exact ⟨hex, hout, by omega⟩

theorem run {p k W : Nat} (basis : Basis k) (pos : 0 < k) (hkp : k ≤ p) (hp : p ≤ 12)
    (S : Nat) (enough : 28 ≤ W) (input : RiscvDimensionInput p basis) :
    let res := execute RiscvArtifact.image W
      (riscvDimensionInitial p RiscvArtifact.image basis S GAMMA_NUM GAMMA_DEN)
      (some (dimensionRegions p k RiscvArtifact.image S GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN res.state = (fun i : Fin k => basis i ⟨0, pos⟩) ∧
      res.cycles ≤ 28 := by
  let initial := riscvDimensionInitial p RiscvArtifact.image basis S GAMMA_NUM GAMMA_DEN
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp
  have ow : outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := outputLimbs_eq_one hp
  have base : riscvDimensionOutputBase p k = destination k 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have hinit : CopyState k 0 0 0 (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) initial := by
    refine ⟨rfl, rfl, rfl, congrArg word base, rfl, ?_,
      initial_firstColumn RiscvArtifact.image basis hkp hp S, fun _ h => False.elim (by omega)⟩
    change BitVec.ofNat 64 (inputLimbs p) = 1
    rw [iw]; rfl
  obtain ⟨succeeded, outputs, cycles⟩ := execute_dispatch initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hkp hp S) pos (by omega) enough hinit
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, base]
  refine (congrArg BitVec.toInt (outputs i)).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have hbits : riscvDimensionEntryBits p ≤ 19 := entryBits_le_19 hp
  have h2 : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) hbits
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.Dim12
