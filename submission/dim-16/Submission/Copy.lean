import RiscvArtifact
import Submission.Input

namespace HermiteSVP.FastCopy16

open Riscv RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

def image : Image := RiscvArtifact.image
abbrev word := BitVec.ofNat 64

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row
private def srcPtr (n row : Nat) := DIMENSION_INPUT_BASE + 8 * n * row
private def pcAt (idx : Nat) : Word := word (4096 + 4 * idx)

theorem image_code_length : image.code.length = 56 := rfl
theorem image_byteSize : image.byteSize = 224 := rfl
theorem image_dataBase : Riscv.dataBase image = 2 ^ 64 := rfl

private theorem address_bounds {n i j : Nat} (dims : n ≤ 16) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE; omega

private theorem source_aligned (n row : Nat) : source n row % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE; omega

private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hn : n ≤ p) (hp : p ≤ 16) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 4194300 1) := by
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp
  have ow : outputLimbs p 4194300 1 = 1 := outputLimbs_eq_one hp
  constructor
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 4194300 1)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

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

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 16) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem write_separate {n i j : Nat} (dims : n ≤ 16) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    word (destination n i) ≠ word (destination n j) := by
  obtain ⟨_, h64i⟩ := address_bounds dims hi hi
  obtain ⟨_, h64j⟩ := address_bounds dims hj hj
  unfold MEMORY_BYTES at h64i h64j
  exact encoded_ne (by omega) (by omega) (by unfold destination; omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem word_add_eq (a b : Nat) : word a + word b = word (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem srcPtr_add_8 (n i : Nat) : word (srcPtr n i) + 8#64 = word (source n i) := by
  rw [show (8#64 : Word) = word 8 from rfl, word_add_eq]
  congr 1; unfold srcPtr source; ring

private theorem srcPtr_add_stride (n i : Nat) : word (srcPtr n i) + word (8 * n) = word (srcPtr n (i + 1)) := by
  rw [word_add_eq]; congr 1; unfold srcPtr; ring

private theorem pcAt_add4 (idx : Nat) : pcAt idx + 4#64 = pcAt (idx + 1) := by
  unfold pcAt; rw [show (4#64 : Word) = word 4 from rfl, word_add_eq]; congr 1

private theorem exec_jalr_reg (s : State) (rs : Reg) (off : BitVec 12) (r : Reg) :
    (execInstrBr s (.JALR .x0 rs off)).getReg r = s.getReg r := by
  simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]

private theorem exec_jalr_mem (s : State) (rs : Reg) (off : BitVec 12) :
    (execInstrBr s (.JALR .x0 rs off)).mem = s.mem := rfl

private theorem step_one {regions : MemoryRegions} {s : State} {idx : Nat} {instr : Instr}
    (hlt : idx < 2 ^ 40) (hpc : s.pc = pcAt idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base instr))
    (hcyc : instructionCycles (.base instr) = 1)
    (hallow : instructionMemoryAllowed (some regions) image s (.base instr) = true)
    (hstep : ordinaryStep s (.base instr) = some (execInstrBr s instr)) :
    GuardedRuns regions image s (execInstrBr s instr) 1 1 := by
  have hf := fetch_of_code image s idx (.base instr) hlt hpc hdec
  have hr := GuardedRuns.ordinary hf hallow hstep
  rwa [hcyc] at hr

private theorem decode_stage_ld {t : Nat} (ht : t < 16) :
    (image.code[6 + 3 * t]?).bind decodeInstruction = some (.base (.LD .x5 .x10 8)) := by
  interval_cases t <;> rfl

private theorem decode_stage_sd {t : Nat} (ht : t < 16) :
    (image.code[6 + 3 * t + 1]?).bind decodeInstruction =
      some (.base (.SD .x15 .x5 (BitVec.ofInt 12 (8 * (t : Int) - 128)))) := by
  interval_cases t <;> rfl

private theorem decode_stage_add {t : Nat} (ht : t < 15) :
    (image.code[6 + 3 * t + 2]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by
  interval_cases t <;> rfl

private theorem dest_neg_offset {n t i : Nat} (ht : t < 16) (heq : t + n = 16 + i) :
    word (destination n n) + signExtend12 (BitVec.ofInt 12 (8 * (t : Int) - 128)) =
      word (destination n i) := by
  have hsub : destination n n = destination n i + 8 * (16 - t) := by
    unfold destination; omega
  have hsext : signExtend12 (BitVec.ofInt 12 (8 * (t : Int) - 128)) = -word (8 * (16 - t)) := by
    interval_cases t <;> decide
  rw [hsub, ← word_add_eq, hsext]
  bv_omega

private structure StageState (n : Nat) (col : Fin n → Word) (t i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt (6 + 3 * t)
  x6 : s.getReg .x6 = word (8 * n)
  x10 : s.getReg .x10 = word (srcPtr n i)
  x15 : s.getReg .x15 = word (destination n n)
  inputs : ∀ j : Fin n, s.getMem (word (source n j.val)) = col j
  outputs : ∀ j : Fin n, j.val < i → s.getMem (word (destination n j.val)) = col j

private theorem step_stage {regions : MemoryRegions} {n t i : Nat} {col : Fin n → Word}
    (access : CopyAccess n regions) (dims : n ≤ 16) (ht : t < 15) (hti : t + n = 16 + i)
    (s : State) (hs : StageState n col t i s) :
    ∃ s3, GuardedRuns regions image s s3 3 3 ∧ StageState n col (t + 1) (i + 1) s3 := by
  have hi : i < n := by omega
  obtain ⟨hsep, hend⟩ := address_bounds dims hi hi
  have hsrcAddr : s.getReg .x10 + signExtend12 8 = word (source n i) := by
    rw [hs.x10]; exact srcPtr_add_8 n i
  have hloadOK : accessValid (s.getReg .x10 + signExtend12 8) 8 = true := by
    rw [hsrcAddr]; exact access_word (by omega) (source_aligned n i)
  let s1 := execInstrBr s (.LD .x5 .x10 8)
  have h1 : GuardedRuns regions image s s1 1 1 := by
    apply step_one (idx := 6 + 3 * t) (by omega) hs.pc (decode_stage_ld (by omega)) rfl
    · change regions.permits image (s.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [hsrcAddr]; exact access.load i hi
    · change (if accessValid (s.getReg .x10 + signExtend12 8) 8 then some s1 else none) = _
      rw [hloadOK]; rfl
  have hs1_pc : s1.pc = pcAt (6 + 3 * t + 1) := by
    change s.pc + 4#64 = _; rw [hs.pc]; exact pcAt_add4 _
  have hs1_x5 : s1.getReg .x5 = col ⟨i, hi⟩ := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _; rw [hsrcAddr]; exact hs.inputs ⟨i, hi⟩
  let sdOff : BitVec 12 := BitVec.ofInt 12 (8 * (t : Int) - 128)
  have hsdAddr : s1.getReg .x15 + signExtend12 sdOff = word (destination n i) := by
    change s.getReg .x15 + signExtend12 sdOff = _; rw [hs.x15]; exact dest_neg_offset (by omega) hti
  have hstoreOK : accessValid (s1.getReg .x15 + signExtend12 sdOff) 8 = true := by
    rw [hsdAddr]; exact access_word hend (destination_aligned n i)
  let s2 := execInstrBr s1 (.SD .x15 .x5 sdOff)
  have h2 : GuardedRuns regions image s1 s2 1 1 := by
    apply step_one (idx := 6 + 3 * t + 1) (by omega) hs1_pc (decode_stage_sd (by omega)) rfl
    · change regions.permits image (s1.getReg .x15 + signExtend12 sdOff).toNat 8 true = true
      rw [hsdAddr]; exact access.store i hi
    · change (if accessValid (s1.getReg .x15 + signExtend12 sdOff) 8 then some s2 else none) = _
      rw [hstoreOK]; rfl
  have hs2_pc : s2.pc = pcAt (6 + 3 * t + 2) := by
    change s1.pc + 4#64 = _; rw [hs1_pc]; exact pcAt_add4 _
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  have h3 := step_one (regions := regions) (idx := 6 + 3 * t + 2) (by omega) hs2_pc
    (decode_stage_add ht) rfl rfl rfl
  have hmem (a : Word) : s3.getMem a = if a = word (destination n i) then col ⟨i, hi⟩ else s.getMem a := by
    change (s.setMem (s1.getReg .x15 + signExtend12 sdOff) (s1.getReg .x5)).getMem a = _
    rw [readMem_writeMem, hsdAddr, hs1_x5]
  refine ⟨s3, (h1.thenDo h2).thenDo h3, ?_, hs.x6, ?_, hs.x15, ?_, ?_⟩
  · change s2.pc + 4#64 = _
    rw [hs2_pc, pcAt_add4]
    congr 1
  · change s.getReg .x10 + s.getReg .x6 = _; rw [hs.x10, hs.x6]; exact srcPtr_add_stride n i
  · intro j
    rw [hmem, ite_eq_right (read_write_separate dims j.isLt hi)]
    exact hs.inputs j
  · intro j hj
    rw [hmem]
    by_cases heq : j.val = i
    · have hj_eq : j = ⟨i, hi⟩ := Fin.ext heq
      subst hj_eq; simp
    · rw [ite_eq_right (write_separate dims j.isLt hi heq)]
      exact hs.outputs j (by omega)

private theorem run_stages {regions : MemoryRegions} {n : Nat} {col : Fin n → Word}
    (access : CopyAccess n regions) (dims : n ≤ 16) :
    ∀ rem t i s, t + rem = 15 → t + n = 16 + i → StageState n col t i s →
      ∃ sEnd, GuardedRuns regions image s sEnd (3 * rem) (3 * rem) ∧
        StageState n col 15 (n - 1) sEnd := by
  intro rem
  induction rem with
  | zero =>
    intro t i s ht hti hs
    have ht15 : t = 15 := by omega
    have hi : i = n - 1 := by omega
    subst ht15; subst hi
    exact ⟨s, GuardedRuns.zero _ _ _, hs⟩
  | succ rem' ih =>
    intro t i s ht hti hs
    obtain ⟨s3, hstep, hs3⟩ := step_stage access dims (by omega) hti s hs
    obtain ⟨sEnd, hrest, hfin⟩ := ih (t + 1) (i + 1) s3 (by omega) (by omega) hs3
    have hcnt : 3 + 3 * rem' = 3 * (rem' + 1) := by omega
    exact ⟨sEnd, hcnt ▸ hstep.thenDo hrest, hfin⟩

private theorem step_setup_a {regions : MemoryRegions} {n : Nat} {col : Fin n → Word}
    (dims : n ≤ 16) (s0 : State)
    (hpc0 : s0.pc = pcAt 0)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha2 : s0.getReg .x12 = word n)
    (ha5 : s0.getReg .x15 = word (destination n n))
    (hinputs : ∀ i : Fin n, s0.getMem (word (source n i.val)) = col i) :
    ∃ s3, GuardedRuns regions image s0 s3 3 3 ∧
      s3.pc = pcAt 3 ∧
      s3.getReg .x5 = word (12 * n) ∧
      s3.getReg .x6 = word (8 * n) ∧
      s3.getReg .x10 = word (srcPtr n 0) ∧
      s3.getReg .x15 = word (destination n n) ∧
      (∀ j : Fin n, s3.getMem (word (source n j.val)) = col j) := by
  let s1 := execInstrBr s0 (.SLLI .x6 .x12 3)
  have h1 := step_one (regions := regions) (idx := 0) (instr := .SLLI .x6 .x12 3)
    (by decide) hpc0 rfl rfl rfl rfl
  have hs1_pc : s1.pc = pcAt 1 := by change s0.pc + 4#64 = _; rw [hpc0]; exact pcAt_add4 0
  have hs1_x6 : s1.getReg .x6 = word (8 * n) := by
    change s0.getReg .x12 <<< 3 = word (8 * n)
    rw [ha2]; apply BitVec.eq_of_toNat_eq
    simp [word, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  let s2 := execInstrBr s1 (.SLLI .x5 .x12 2)
  have h2 := step_one (regions := regions) (idx := 1) (instr := .SLLI .x5 .x12 2)
    (by decide) hs1_pc rfl rfl rfl rfl
  have hs2_pc : s2.pc = pcAt 2 := by change s1.pc + 4#64 = _; rw [hs1_pc]; exact pcAt_add4 1
  have hs2_x5 : s2.getReg .x5 = word (4 * n) := by
    change s0.getReg .x12 <<< 2 = word (4 * n)
    rw [ha2]; apply BitVec.eq_of_toNat_eq
    simp [word, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  let s3 := execInstrBr s2 (.ADD .x5 .x5 .x6)
  have h3 := step_one (regions := regions) (idx := 2) (instr := .ADD .x5 .x5 .x6)
    (by decide) hs2_pc rfl rfl rfl rfl
  have hs3_pc : s3.pc = pcAt 3 := by change s2.pc + 4#64 = _; rw [hs2_pc]; exact pcAt_add4 2
  have hs3_x5 : s3.getReg .x5 = word (12 * n) := by
    change s2.getReg .x5 + s1.getReg .x6 = _; rw [hs2_x5, hs1_x6, word_add_eq]; congr 1; omega
  have ha0' : s0.getReg .x10 = word (srcPtr n 0) := by simpa [srcPtr] using ha0
  exact ⟨s3, (h1.thenDo h2).thenDo h3, hs3_pc, hs3_x5, hs1_x6, ha0', ha5, hinputs⟩

private theorem jalr_target {n : Nat} (pos : 0 < n) (dims : n ≤ 16) :
    ((pcAt 3 - word (12 * n)) + signExtend12 204) &&& (~~~1#64) = pcAt (6 + 3 * (16 - n)) := by
  interval_cases n <;> decide

private theorem step_setup_b {regions : MemoryRegions} {n : Nat} {col : Fin n → Word}
    (pos : 0 < n) (dims : n ≤ 16) (s3 : State)
    (hpc3 : s3.pc = pcAt 3)
    (hx5 : s3.getReg .x5 = word (12 * n))
    (hx6 : s3.getReg .x6 = word (8 * n))
    (hx10 : s3.getReg .x10 = word (srcPtr n 0))
    (hx15 : s3.getReg .x15 = word (destination n n))
    (hin : ∀ j : Fin n, s3.getMem (word (source n j.val)) = col j) :
    ∃ s6, GuardedRuns regions image s3 s6 3 3 ∧ StageState n col (16 - n) 0 s6 := by
  let s4 := execInstrBr s3 (.AUIPC .x7 0)
  have h4 := step_one (regions := regions) (idx := 3) (instr := .AUIPC .x7 0)
    (by decide) hpc3 rfl rfl rfl rfl
  have hs4_pc : s4.pc = pcAt 4 := by change s3.pc + 4#64 = _; rw [hpc3]; exact pcAt_add4 3
  have hs4_x7 : s4.getReg .x7 = pcAt 3 := by
    change s3.pc + _ = _; rw [hpc3]; simp [pcAt, word]
  let s5 := execInstrBr s4 (.SUB .x7 .x7 .x5)
  have h5 := step_one (regions := regions) (idx := 4) (instr := .SUB .x7 .x7 .x5)
    (by decide) hs4_pc rfl rfl rfl rfl
  have hs5_pc : s5.pc = pcAt 5 := by change s4.pc + 4#64 = _; rw [hs4_pc]; exact pcAt_add4 4
  have hs5_x7 : s5.getReg .x7 = pcAt 3 - word (12 * n) := by
    change s4.getReg .x7 - s3.getReg .x5 = _; rw [hs4_x7, hx5]
  let s6 := execInstrBr s5 (.JALR .x0 .x7 204)
  have h6 := step_one (regions := regions) (idx := 5) (instr := .JALR .x0 .x7 204)
    (by decide) hs5_pc rfl rfl rfl rfl
  have hs6_pc : s6.pc = pcAt (6 + 3 * (16 - n)) := by
    change (s5.getReg .x7 + signExtend12 204) &&& (~~~1#64) = _
    rw [hs5_x7]; exact jalr_target pos dims
  refine ⟨s6, (h4.thenDo h5).thenDo h6, hs6_pc,
    (exec_jalr_reg ..).trans hx6, (exec_jalr_reg ..).trans hx10, (exec_jalr_reg ..).trans hx15,
    ?_, fun j hj => by omega⟩
  intro j; change s6.mem _ = _; rw [exec_jalr_mem]; exact hin j

private theorem step_final_ld_sd {regions : MemoryRegions} {n : Nat} {col : Fin n → Word}
    (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 16)
    (s15 : State) (hs15 : StageState n col 15 (n - 1) s15) :
    ∃ sB, GuardedRuns regions image s15 sB 2 2 ∧
      sB.pc = pcAt 53 ∧
      (∀ j : Fin n, sB.getMem (word (destination n j.val)) = col j) := by
  have hlast_lt : n - 1 < n := by omega
  obtain ⟨hsep, hend⟩ := address_bounds dims hlast_lt hlast_lt
  have hsrcAddr : s15.getReg .x10 + signExtend12 8 = word (source n (n - 1)) := by
    rw [hs15.x10]; exact srcPtr_add_8 n (n - 1)
  have hloadOK : accessValid (s15.getReg .x10 + signExtend12 8) 8 = true := by
    rw [hsrcAddr]; exact access_word (by omega) (source_aligned n (n - 1))
  let sA := execInstrBr s15 (.LD .x5 .x10 8)
  have hA : GuardedRuns regions image s15 sA 1 1 := by
    apply step_one (idx := 51) (by decide) hs15.pc rfl rfl
    · change regions.permits image (s15.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [hsrcAddr]; exact access.load (n - 1) hlast_lt
    · change (if accessValid (s15.getReg .x10 + signExtend12 8) 8 then some sA else none) = _
      rw [hloadOK]; rfl
  have hsA_pc : sA.pc = pcAt 52 := by change s15.pc + 4#64 = _; rw [hs15.pc]; exact pcAt_add4 51
  have hsA_x5 : sA.getReg .x5 = col ⟨n - 1, hlast_lt⟩ := by
    change s15.getMem (s15.getReg .x10 + signExtend12 8) = _
    rw [hsrcAddr]; exact hs15.inputs ⟨n - 1, hlast_lt⟩
  have hsdAddr : sA.getReg .x15 + signExtend12 (-8) = word (destination n (n - 1)) := by
    change s15.getReg .x15 + signExtend12 (-8) = _; rw [hs15.x15]
    exact dest_neg_offset (t := 15) (by decide) (by omega)
  have hstoreOK : accessValid (sA.getReg .x15 + signExtend12 (-8)) 8 = true := by
    rw [hsdAddr]; exact access_word hend (destination_aligned n (n - 1))
  let sB := execInstrBr sA (.SD .x15 .x5 (-8))
  have hB : GuardedRuns regions image sA sB 1 1 := by
    apply step_one (idx := 52) (by decide) hsA_pc rfl rfl
    · change regions.permits image (sA.getReg .x15 + signExtend12 (-8)).toNat 8 true = true
      rw [hsdAddr]; exact access.store (n - 1) hlast_lt
    · change (if accessValid (sA.getReg .x15 + signExtend12 (-8)) 8 then some sB else none) = _
      rw [hstoreOK]; rfl
  refine ⟨sB, hA.thenDo hB, ?_, ?_⟩
  · change sA.pc + 4#64 = _; rw [hsA_pc]; exact pcAt_add4 52
  · intro j
    change (s15.setMem (sA.getReg .x15 + signExtend12 (-8)) (sA.getReg .x5)).getMem _ = _
    rw [readMem_writeMem, hsdAddr, hsA_x5]
    by_cases heq : j.val = n - 1
    · have hj_eq : j = ⟨n - 1, hlast_lt⟩ := Fin.ext heq
      subst hj_eq; simp
    · rw [ite_eq_right (write_separate dims j.isLt hlast_lt heq)]
      exact hs15.outputs j (by omega)

theorem execute_ladder {regions : MemoryRegions} {n W : Nat}
    (s0 : State) (col : Fin n → Word)
    (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 16) (enough : 56 ≤ W)
    (hpc0 : s0.pc = pcAt 0)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha2 : s0.getReg .x12 = word n)
    (ha5 : s0.getReg .x15 = word (destination n n))
    (hinputs : ∀ i : Fin n, s0.getMem (word (source n i.val)) = col i) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = col i) ∧
      result.cycles ≤ 56 := by
  obtain ⟨s3, h03, hpc3, hs3_x5, hs3_x6, hs3_x10, hs3_x15, hs3_in⟩ :=
    step_setup_a dims s0 hpc0 ha0 ha2 ha5 hinputs
  obtain ⟨s6, h36, hs6⟩ := step_setup_b pos dims s3 hpc3 hs3_x5 hs3_x6 hs3_x10 hs3_x15 hs3_in
  obtain ⟨s15, hmid, hs15⟩ := run_stages access dims (n - 1) (16 - n) 0 s6 (by omega) (by omega) hs6
  obtain ⟨sB, hfin, hsB_pc, hsB_out⟩ := step_final_ld_sd access pos dims s15 hs15
  let sC := execInstrBr sB (.ADDI .x5 .x0 1)
  have hC := step_one (regions := regions) (idx := 53) (instr := .ADDI .x5 .x0 1)
    (by decide) hsB_pc rfl rfl rfl rfl
  have hsC_pc : sC.pc = pcAt 54 := by change sB.pc + 4#64 = _; rw [hsB_pc]; exact pcAt_add4 53
  let sD := execInstrBr sC (.ADDI .x10 .x0 0)
  have hD := step_one (regions := regions) (idx := 54) (instr := .ADDI .x10 .x0 0)
    (by decide) hsC_pc rfl rfl rfl rfl
  have hsD_pc : sD.pc = pcAt 55 := by change sC.pc + 4#64 = _; rw [hsC_pc]; exact pcAt_add4 54
  have htot := ((((h03.thenDo h36).thenDo hmid).thenDo hfin).thenDo hC).thenDo hD
  have hhalt := htot.halt_success (fetch_of_code image sD 55 (.base .ECALL) (by decide) hsD_pc rfl)
    rfl rfl (W - (3 + 3 + 3 * (n - 1) + 2 + 1 + 1 + 1))
  have hW : 3 + 3 + 3 * (n - 1) + 2 + 1 + 1 +
      (W - (3 + 3 + 3 * (n - 1) + 2 + 1 + 1 + 1) + 1) = W := by omega
  rw [hW] at hhalt
  dsimp only
  rw [hhalt]
  exact ⟨rfl, hsB_out, by dsimp; omega⟩

/-- Execute the 56-instruction branchless 16-stage Duff's-device program on any dimension `1 ≤ n ≤ 16`
with `S = 21376` and `W = 56`. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 16)
    (enough : 56 ≤ W) (input : RiscvDimensionInput p basis) :
    let S := 21376
    let result := execute image W (riscvDimensionInitial p image basis S 4194300 1)
      (some (dimensionRegions p n image S 4194300 1))
    result.exit = .success ∧ riscvDimensionOutput p n 4194300 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 56 := by
  intro S
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp
  have ow : outputLimbs p 4194300 1 = 1 := outputLimbs_eq_one hp
  have hbase : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have hscratch : (dimensionRegions p n image S 4194300 1).scratch.1 = destination n n := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, destination]
  obtain ⟨succeeded, outputs, cycles⟩ := execute_ladder
    (riscvDimensionInitial p image basis S 4194300 1)
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    (copyAccess hn hp S) pos (by omega) enough
    rfl rfl rfl (congrArg word hscratch)
    (initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, hbase]
  refine (congrArg BitVec.toInt (outputs i)).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have hbits := entryBits_le hp
  have hlt : (basis i ⟨0, pos⟩).natAbs < 2 ^ 20 :=
    lt_of_lt_of_le entry (Nat.pow_le_pow_right (by decide) hbits)
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FastCopy16
