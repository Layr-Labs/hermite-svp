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

theorem image_code_length : image.code.length = 16 := rfl
theorem image_byteSize : image.byteSize = 64 := rfl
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

private theorem dest_add_8 (n i : Nat) : word (destination n i) + 8#64 = word (destination n (i + 1)) := by
  rw [show (8#64 : Word) = word 8 from rfl, word_add_eq]
  congr 1

private theorem dest_add_16 (n i : Nat) : word (destination n i) + 16#64 = word (destination n (i + 2)) := by
  rw [show (16#64 : Word) = word 16 from rfl, word_add_eq]
  congr 1

private theorem dest_minus_8_plus_8 (n : Nat) :
    (word (destination n 0) + signExtend12 (-8)) + 8#64 = word (destination n 0) := by
  change (word (destination n 0) + (-8#64)) + 8#64 = word (destination n 0)
  bv_omega

private theorem dest_minus_8_plus_16 (n : Nat) :
    (word (destination n 0) + signExtend12 (-8)) + 16#64 = word (destination n 1) := by
  have h : (word (destination n 0) + (-8#64)) + 16#64 = word (destination n 0) + 8#64 := by bv_omega
  exact h.trans (dest_add_8 n 0)

private theorem pc_bne_back : pcAt 12 + signExtend13 (BitVec.ofInt 13 (-28)) = pcAt 5 := by
  decide

private theorem pc_beq_even : pcAt 2 + signExtend13 12 = pcAt 5 := by
  decide

private theorem pc_jal_odd : pcAt 4 + signExtend21 16 = pcAt 8 := by
  decide

private theorem pcAt_add4 (idx : Nat) : pcAt idx + 4#64 = pcAt (idx + 1) := by
  unfold pcAt; rw [show (4#64 : Word) = word 4 from rfl, word_add_eq]; congr 1

private theorem exec_bne_reg (s : State) (r1 r2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE r1 r2 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl

private theorem exec_bne_mem (s : State) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 off)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl

private theorem exec_bne_pc (s : State) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 off)).pc =
      if s.getReg r1 ≠ s.getReg r2 then s.pc + signExtend13 off else s.pc + 4 := by
  simp only [execInstrBr, bne_iff_ne]; split <;> rfl

private theorem exec_beq_reg (s : State) (r1 r2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ r1 r2 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl

private theorem exec_beq_mem (s : State) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BEQ r1 r2 off)).mem = s.mem := by
  simp only [execInstrBr]; split <;> rfl

private theorem exec_beq_pc (s : State) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BEQ r1 r2 off)).pc =
      if s.getReg r1 = s.getReg r2 then s.pc + signExtend13 off else s.pc + 4 := by
  simp only [execInstrBr, beq_iff_eq]; split <;> rfl

private theorem exec_jal_reg (s : State) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := by
  simp [execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]

private theorem exec_jal_mem (s : State) (off : BitVec 21) :
    (execInstrBr s (.JAL .x0 off)).mem = s.mem := rfl

private structure LoopState (n : Nat) (col : Fin n → Word) (idx : Nat) (s : State) (i : Nat) : Prop where
  pc : s.pc = pcAt idx
  x6 : s.getReg .x6 = word (8 * n)
  x10 : s.getReg .x10 = word (srcPtr n i)
  x11 : s.getReg .x11 = word (destination n i)
  x15 : s.getReg .x15 = word (destination n n)
  inputs : ∀ j : Fin n, s.getMem (word (source n j.val)) = col j
  outputs : ∀ j : Fin n, j.val < i → s.getMem (word (destination n j.val)) = col j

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

private theorem step_ld_sd_add {regions : MemoryRegions} {n : Nat} {col : Fin n → Word}
    (access : CopyAccess n regions) (dims : n ≤ 16) {i : Nat} (hi : i < n)
    {s : State} {idx : Nat} {sdOff : BitVec 12} {dstAddr : Word}
    (hlt : idx + 2 < 16) (hpc : s.pc = pcAt idx)
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x11 .x7 sdOff)))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)))
    (hx6 : s.getReg .x6 = word (8 * n))
    (hx10 : s.getReg .x10 = word (srcPtr n i))
    (hx11 : s.getReg .x11 = dstAddr)
    (hdst : dstAddr + signExtend12 sdOff = word (destination n i))
    (hx15 : s.getReg .x15 = word (destination n n))
    (hinputs : ∀ j : Fin n, s.getMem (word (source n j.val)) = col j)
    (houtputs : ∀ j : Fin n, j.val < i → s.getMem (word (destination n j.val)) = col j) :
    ∃ t, GuardedRuns regions image s t 3 3 ∧
      t.pc = pcAt (idx + 3) ∧
      t.getReg .x6 = word (8 * n) ∧
      t.getReg .x10 = word (srcPtr n (i + 1)) ∧
      t.getReg .x11 = dstAddr ∧
      t.getReg .x15 = word (destination n n) ∧
      (∀ j : Fin n, t.getMem (word (source n j.val)) = col j) ∧
      (∀ j : Fin n, j.val < i + 1 → t.getMem (word (destination n j.val)) = col j) := by
  obtain ⟨hsep, hend⟩ := address_bounds dims hi hi
  have hsrcAddr : s.getReg .x10 + signExtend12 8 = word (source n i) := by
    rw [hx10]; exact srcPtr_add_8 n i
  have hloadOK : accessValid (s.getReg .x10 + signExtend12 8) 8 = true := by
    rw [hsrcAddr]; exact access_word (by omega) (source_aligned n i)
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  have h1 : GuardedRuns regions image s s1 1 1 := by
    apply step_one (by omega) hpc hdec0 rfl
    · change regions.permits image (s.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [hsrcAddr]; exact access.load i hi
    · change (if accessValid (s.getReg .x10 + signExtend12 8) 8 then some s1 else none) = _
      rw [hloadOK]; rfl
  have hs1_pc : s1.pc = pcAt (idx + 1) := by
    change s.pc + 4#64 = _; rw [hpc]; exact pcAt_add4 idx
  have hs1_x7 : s1.getReg .x7 = col ⟨i, hi⟩ := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [hsrcAddr]; exact hinputs ⟨i, hi⟩
  have hsdAddr : s1.getReg .x11 + signExtend12 sdOff = word (destination n i) := by
    change s.getReg .x11 + signExtend12 sdOff = _; rw [hx11]; exact hdst
  have hstoreOK : accessValid (s1.getReg .x11 + signExtend12 sdOff) 8 = true := by
    rw [hsdAddr]; exact access_word hend (destination_aligned n i)
  let s2 := execInstrBr s1 (.SD .x11 .x7 sdOff)
  have h2 : GuardedRuns regions image s1 s2 1 1 := by
    apply step_one (by omega) hs1_pc hdec1 rfl
    · change regions.permits image (s1.getReg .x11 + signExtend12 sdOff).toNat 8 true = true
      rw [hsdAddr]; exact access.store i hi
    · change (if accessValid (s1.getReg .x11 + signExtend12 sdOff) 8 then some s2 else none) = _
      rw [hstoreOK]; rfl
  have hs2_pc : s2.pc = pcAt (idx + 2) := by
    change s1.pc + 4#64 = _; rw [hs1_pc]; exact pcAt_add4 (idx + 1)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  have h3 := step_one (regions := regions) (by omega) hs2_pc hdec2 rfl rfl rfl
  have hmem (a : Word) : s3.getMem a = if a = word (destination n i) then col ⟨i, hi⟩ else s.getMem a := by
    change (s.setMem (s1.getReg .x11 + signExtend12 sdOff) (s1.getReg .x7)).getMem a = _
    rw [readMem_writeMem, hsdAddr, hs1_x7]
  refine ⟨s3, (h1.thenDo h2).thenDo h3, ?_, hx6, ?_, hx11, hx15, ?_, ?_⟩
  · change s2.pc + 4#64 = _; rw [hs2_pc]; exact pcAt_add4 (idx + 2)
  · change s.getReg .x10 + s.getReg .x6 = _; rw [hx10, hx6]; exact srcPtr_add_stride n i
  · intro j
    rw [hmem, ite_eq_right (read_write_separate dims j.isLt hi)]
    exact hinputs j
  · intro j hj
    rw [hmem]
    by_cases heq : j.val = i
    · have hj_eq : j = ⟨i, hi⟩ := Fin.ext heq
      subst hj_eq; simp
    · rw [ite_eq_right (write_separate dims j.isLt hi heq)]
      exact houtputs j (by omega)

private theorem step_tail_bne {regions : MemoryRegions} {n i : Nat} {col : Fin n → Word}
    (dims : n ≤ 16) (hi : i ≤ n) (s2 : State)
    (hpc2 : s2.pc = pcAt 11)
    (hx6 : s2.getReg .x6 = word (8 * n))
    (hx10 : s2.getReg .x10 = word (srcPtr n i))
    (hx11 : s2.getReg .x11 + signExtend12 16 = word (destination n i))
    (hx15 : s2.getReg .x15 = word (destination n n))
    (hin : ∀ j : Fin n, s2.getMem (word (source n j.val)) = col j)
    (hout : ∀ j : Fin n, j.val < i → s2.getMem (word (destination n j.val)) = col j) :
    ∃ s4, GuardedRuns regions image s2 s4 2 2 ∧
      LoopState n col (if i = n then 13 else 5) s4 i := by
  let s3 := execInstrBr s2 (.ADDI .x11 .x11 16)
  have h3 := step_one (regions := regions) (idx := 11) (instr := .ADDI .x11 .x11 16)
    (by decide) hpc2 rfl rfl rfl rfl
  have hs3_pc : s3.pc = pcAt 12 := by change s2.pc + 4#64 = _; rw [hpc2]; exact pcAt_add4 11
  have hs3_x11 : s3.getReg .x11 = word (destination n i) := hx11
  have hs3_x15 : s3.getReg .x15 = word (destination n n) := hx15
  let s4 := execInstrBr s3 (.BNE .x11 .x15 (BitVec.ofInt 13 (-28)))
  have h4 := step_one (regions := regions) (idx := 12) (instr := .BNE .x11 .x15 (BitVec.ofInt 13 (-28)))
    (by decide) hs3_pc rfl rfl rfl rfl
  have hs4_pc : s4.pc = pcAt (if i = n then 13 else 5) := by
    rw [exec_bne_pc, hs3_x11, hs3_x15, hs3_pc]
    by_cases hdone : i = n
    · subst hdone; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; exact pcAt_add4 12
    · have hlt : destination n n < 2 ^ 64 := by
        have hsize := Nat.mul_le_mul dims dims
        unfold destination DIMENSION_INPUT_BASE; omega
      have hne : word (destination n i) ≠ word (destination n n) :=
        encoded_ne (by unfold destination at *; omega) hlt (by unfold destination; omega)
      simp only [hne, hdone, ne_eq, not_false_eq_true, ↓reduceIte]; exact pc_bne_back
  refine ⟨s4, h3.thenDo h4, ⟨hs4_pc, (exec_bne_reg ..).trans hx6, (exec_bne_reg ..).trans hx10,
    (exec_bne_reg ..).trans hs3_x11, (exec_bne_reg ..).trans hs3_x15, ?_, ?_⟩⟩
  · intro j; change s4.mem _ = _; rw [exec_bne_mem]; exact hin j
  · intro j hj; change s4.mem _ = _; rw [exec_bne_mem]; exact hout j hj

private theorem loop_pairs {regions : MemoryRegions} {n : Nat} {col : Fin n → Word}
    (access : CopyAccess n regions) (dims : n ≤ 16) :
    ∀ rem i s, i + 2 * rem = n → 1 ≤ rem → LoopState n col 5 s i →
      ∃ t, GuardedRuns regions image s t (8 * rem) (8 * rem) ∧ LoopState n col 13 t n := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro i s hsum _ hls
    obtain ⟨s1, hrun1, hpc1, hx6_1, hx10_1, hx11_1, hx15_1, hin1, hout1⟩ :=
      step_ld_sd_add access dims (i := i) (by omega) (idx := 5) (sdOff := 0) (dstAddr := word (destination n i))
        (by decide) hls.pc rfl rfl rfl
        hls.x6 hls.x10 hls.x11 (by simp [signExtend12]) hls.x15 hls.inputs hls.outputs
    obtain ⟨s2, hrun2, hpc2, hx6_2, hx10_2, hx11_2, hx15_2, hin2, hout2⟩ :=
      step_ld_sd_add access dims (i := i + 1) (by omega) (idx := 8) (sdOff := 8) (dstAddr := word (destination n i))
        (by decide) hpc1 rfl rfl rfl
        hx6_1 hx10_1 hx11_1 (by simpa [signExtend12] using dest_add_8 n i) hx15_1 hin1 hout1
    obtain ⟨s4, htail, hls4⟩ :=
      step_tail_bne dims (i := i + 2) (by omega) s2 hpc2 hx6_2 hx10_2
        (by rw [hx11_2]; simpa [signExtend12] using dest_add_16 n i) hx15_2 hin2 hout2
    have h8 := (hrun1.thenDo hrun2).thenDo htail
    cases rem' with
    | zero =>
      have hi2 : i + 2 = n := by omega
      rw [hi2] at hls4
      simp only [↓reduceIte] at hls4
      exact ⟨s4, by simpa using h8, hls4⟩
    | succ r'' =>
      have hne : i + 2 ≠ n := by omega
      rw [ite_eq_right hne] at hls4
      obtain ⟨t, hrest, hfinal⟩ := ih (i + 2) s4 (by omega) (by omega) hls4
      have hcnt : 3 + 3 + 2 + 8 * (r'' + 1) = 8 * (r'' + 1 + 1) := by omega
      exact ⟨t, hcnt ▸ h8.thenDo hrest, hfinal⟩

private theorem finish_from_13 {regions : MemoryRegions} {n W steps : Nat} {col : Fin n → Word}
    {s0 s : State} (hsteps : steps + 3 ≤ 70) (enough : 70 ≤ W)
    (hpre : GuardedRuns regions image s0 s steps steps) (hls : LoopState n col 13 s n) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = col i) ∧
      result.cycles ≤ 70 := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  have h1 := step_one (regions := regions) (idx := 13) (instr := .ADDI .x5 .x0 1)
    (by decide) hls.pc rfl rfl rfl rfl
  have hs1_pc : s1.pc = pcAt 14 := by change s.pc + 4#64 = _; rw [hls.pc]; exact pcAt_add4 13
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have h2 := step_one (regions := regions) (idx := 14) (instr := .ADDI .x10 .x0 0)
    (by decide) hs1_pc rfl rfl rfl rfl
  have hs2_pc : s2.pc = pcAt 15 := by change s1.pc + 4#64 = _; rw [hs1_pc]; exact pcAt_add4 14
  have htot := (hpre.thenDo h1).thenDo h2
  have hhalt := htot.halt_success (fetch_of_code image s2 15 (.base .ECALL) (by decide) hs2_pc rfl)
    rfl rfl (W - (steps + 3))
  have hW : steps + 1 + 1 + (W - (steps + 3) + 1) = W := by omega
  rw [hW] at hhalt
  dsimp only
  rw [hhalt]
  refine ⟨rfl, fun i => hls.outputs i i.isLt, by omega⟩

private theorem getReg_x0 (s : State) : s.getReg .x0 = word 0 := rfl

private theorem step_slli_andi {regions : MemoryRegions} {n : Nat} {col : Fin n → Word}
    (dims : n ≤ 16) (s0 : State)
    (hpc0 : s0.pc = pcAt 0)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word (destination n 0))
    (ha2 : s0.getReg .x12 = word n)
    (ha5 : s0.getReg .x15 = word (destination n n))
    (hinputs : ∀ i : Fin n, s0.getMem (word (source n i.val)) = col i) :
    ∃ s2, GuardedRuns regions image s0 s2 2 2 ∧
      s2.pc = pcAt 2 ∧
      s2.getReg .x6 = word (8 * n) ∧
      s2.getReg .x7 = word (n % 2) ∧
      s2.getReg .x10 = word (srcPtr n 0) ∧
      s2.getReg .x11 = word (destination n 0) ∧
      s2.getReg .x15 = word (destination n n) ∧
      (∀ j : Fin n, s2.getMem (word (source n j.val)) = col j) := by
  let s1 := execInstrBr s0 (.SLLI .x6 .x12 3)
  have h1 := step_one (regions := regions) (idx := 0) (instr := .SLLI .x6 .x12 3)
    (by decide) hpc0 rfl rfl rfl rfl
  have hs1_pc : s1.pc = pcAt 1 := by change s0.pc + 4#64 = _; rw [hpc0]; exact pcAt_add4 0
  have hs1_x6 : s1.getReg .x6 = word (8 * n) := by
    change s0.getReg .x12 <<< 3 = word (8 * n)
    rw [ha2]; apply BitVec.eq_of_toNat_eq
    simp [word, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  let s2 := execInstrBr s1 (.ANDI .x7 .x12 1)
  have h2 := step_one (regions := regions) (idx := 1) (instr := .ANDI .x7 .x12 1)
    (by decide) hs1_pc rfl rfl rfl rfl
  have hs2_pc : s2.pc = pcAt 2 := by change s1.pc + 4#64 = _; rw [hs1_pc]; exact pcAt_add4 1
  have hs2_x7 : s2.getReg .x7 = word (n % 2) := by
    change s0.getReg .x12 &&& signExtend12 1 = word (n % 2)
    rw [ha2]; apply BitVec.eq_of_toNat_eq
    simp [word, signExtend12, BitVec.toNat_and, Nat.and_one_is_mod]; omega
  have ha0' : s0.getReg .x10 = word (srcPtr n 0) := by simpa [srcPtr] using ha0
  exact ⟨s2, h1.thenDo h2, hs2_pc, hs1_x6, hs2_x7, ha0', ha1, ha5, hinputs⟩

private theorem step_setup {regions : MemoryRegions} {n : Nat} {col : Fin n → Word}
    (dims : n ≤ 16) (s0 : State)
    (hpc0 : s0.pc = pcAt 0)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word (destination n 0))
    (ha2 : s0.getReg .x12 = word n)
    (ha5 : s0.getReg .x15 = word (destination n n))
    (hinputs : ∀ i : Fin n, s0.getMem (word (source n i.val)) = col i) :
    ∃ s3, GuardedRuns regions image s0 s3 3 3 ∧
      s3.pc = pcAt (if n % 2 = 0 then 5 else 3) ∧
      s3.getReg .x6 = word (8 * n) ∧
      s3.getReg .x10 = word (srcPtr n 0) ∧
      s3.getReg .x11 = word (destination n 0) ∧
      s3.getReg .x15 = word (destination n n) ∧
      (∀ j : Fin n, s3.getMem (word (source n j.val)) = col j) := by
  obtain ⟨s2, h02, hs2_pc, hs2_x6, hs2_x7, hs2_x10, hs2_x11, hs2_x15, hs2_in⟩ :=
    step_slli_andi dims s0 hpc0 ha0 ha1 ha2 ha5 hinputs
  let s3 := execInstrBr s2 (.BEQ .x7 .x0 12)
  have h3 := step_one (regions := regions) (idx := 2) (instr := .BEQ .x7 .x0 12)
    (by decide) hs2_pc rfl rfl rfl rfl
  have hpc3 : s3.pc = pcAt (if n % 2 = 0 then 5 else 3) := by
    rw [exec_beq_pc, hs2_x7, getReg_x0, hs2_pc]
    by_cases heven : n % 2 = 0
    · rw [heven]; simp only [↓reduceIte]; exact pc_beq_even
    · have hodd : n % 2 = 1 := by omega
      rw [hodd, ite_eq_right (by decide : word 1 ≠ word 0)]
      simp only [Nat.one_ne_zero, ↓reduceIte]; exact pcAt_add4 2
  refine ⟨s3, h02.thenDo h3, hpc3, (exec_beq_reg ..).trans hs2_x6,
    (exec_beq_reg ..).trans hs2_x10, (exec_beq_reg ..).trans hs2_x11, (exec_beq_reg ..).trans hs2_x15, ?_⟩
  intro j; change s3.mem _ = _; rw [exec_beq_mem]; exact hs2_in j

private theorem step_odd_entry {regions : MemoryRegions} {n : Nat} {col : Fin n → Word}
    (s3 : State) (hpc3 : s3.pc = pcAt 3)
    (hx6 : s3.getReg .x6 = word (8 * n))
    (hx10 : s3.getReg .x10 = word (srcPtr n 0))
    (hx11 : s3.getReg .x11 = word (destination n 0))
    (hx15 : s3.getReg .x15 = word (destination n n))
    (hin : ∀ j : Fin n, s3.getMem (word (source n j.val)) = col j) :
    ∃ s5, GuardedRuns regions image s3 s5 2 2 ∧
      s5.pc = pcAt 8 ∧
      s5.getReg .x6 = word (8 * n) ∧
      s5.getReg .x10 = word (srcPtr n 0) ∧
      s5.getReg .x11 = word (destination n 0) + signExtend12 (-8) ∧
      s5.getReg .x15 = word (destination n n) ∧
      (∀ j : Fin n, s5.getMem (word (source n j.val)) = col j) := by
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 (-8))
  have h4 := step_one (regions := regions) (idx := 3) (instr := .ADDI .x11 .x11 (-8))
    (by decide) hpc3 rfl rfl rfl rfl
  have hs4_pc : s4.pc = pcAt 4 := by change s3.pc + 4#64 = _; rw [hpc3]; exact pcAt_add4 3
  have hs4_x11 : s4.getReg .x11 = word (destination n 0) + signExtend12 (-8) := by
    change s3.getReg .x11 + signExtend12 (-8) = _; rw [hx11]
  let s5 := execInstrBr s4 (.JAL .x0 16)
  have h5 := step_one (regions := regions) (idx := 4) (instr := .JAL .x0 16)
    (by decide) hs4_pc rfl rfl rfl rfl
  have hs5_pc : s5.pc = pcAt 8 := by
    change s4.pc + signExtend21 16 = _; rw [hs4_pc]; exact pc_jal_odd
  refine ⟨s5, h4.thenDo h5, hs5_pc, (exec_jal_reg ..).trans hx6, (exec_jal_reg ..).trans hx10,
    (exec_jal_reg ..).trans hs4_x11, (exec_jal_reg ..).trans hx15, ?_⟩
  intro j; change s5.mem _ = _; rw [exec_jal_mem]; exact hin j

theorem execute_loop {regions : MemoryRegions} {n W : Nat}
    (s0 : State) (col : Fin n → Word)
    (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 16) (enough : 70 ≤ W)
    (hpc0 : s0.pc = pcAt 0)
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word (destination n 0))
    (ha2 : s0.getReg .x12 = word n)
    (ha5 : s0.getReg .x15 = word (destination n n))
    (hinputs : ∀ i : Fin n, s0.getMem (word (source n i.val)) = col i) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = col i) ∧
      result.cycles ≤ 70 := by
  obtain ⟨s3, h03, hpc3, hs3_x6, hs3_x10, hs3_x11, hs3_x15, hs3_in⟩ :=
    step_setup dims s0 hpc0 ha0 ha1 ha2 ha5 hinputs
  by_cases heven : n % 2 = 0
  · rw [ite_eq_left heven] at hpc3
    obtain ⟨t, hloop, hls⟩ := loop_pairs access dims (n / 2) 0 s3 (by omega) (by omega)
      ⟨hpc3, hs3_x6, hs3_x10, hs3_x11, hs3_x15, hs3_in, fun j hj => by omega⟩
    exact finish_from_13 (by omega) enough (h03.thenDo hloop) hls
  · rw [ite_eq_right heven] at hpc3
    obtain ⟨s5, h35, hs5_pc, hs5_x6, hs5_x10, hs5_x11, hs5_x15, hs5_in⟩ :=
      step_odd_entry s3 hpc3 hs3_x6 hs3_x10 hs3_x11 hs3_x15 hs3_in
    obtain ⟨s6, hhalf, hpc6, hx6_6, hx10_6, hx11_6, hx15_6, hin6, hout6⟩ :=
      step_ld_sd_add access dims (i := 0) pos (idx := 8) (sdOff := 8)
        (dstAddr := word (destination n 0) + signExtend12 (-8))
        (by decide) hs5_pc rfl rfl rfl
        hs5_x6 hs5_x10 hs5_x11 (by simpa [signExtend12] using dest_minus_8_plus_8 n) hs5_x15 hs5_in (fun j hj => by omega)
    obtain ⟨s8, htail, hls8⟩ :=
      step_tail_bne dims (i := 1) (by omega) s6 hpc6 hx6_6 hx10_6
        (by rw [hx11_6]; simpa [signExtend12] using dest_minus_8_plus_16 n) hx15_6 hin6 hout6
    have h08 := ((h03.thenDo h35).thenDo hhalf).thenDo htail
    by_cases hn1 : n = 1
    · subst hn1
      simp only [↓reduceIte] at hls8
      exact finish_from_13 (by omega) enough h08 hls8
    · rw [ite_eq_right (Ne.symm hn1)] at hls8
      obtain ⟨t, hloop, hls⟩ := loop_pairs access dims ((n - 1) / 2) 1 s8 (by omega) (by omega) hls8
      exact finish_from_13 (by omega) enough (h08.thenDo hloop) hls

/-- Execute the 16-instruction 2x half-entry unrolled loop on any dimension `1 ≤ n ≤ 16`
with `S = 20096` and `W = 70`. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 16)
    (enough : 70 ≤ W) (input : RiscvDimensionInput p basis) :
    let S := 20096
    let result := execute image W (riscvDimensionInitial p image basis S 4194300 1)
      (some (dimensionRegions p n image S 4194300 1))
    result.exit = .success ∧ riscvDimensionOutput p n 4194300 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 70 := by
  intro S
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp
  have ow : outputLimbs p 4194300 1 = 1 := outputLimbs_eq_one hp
  have hbase : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have hscratch : (dimensionRegions p n image S 4194300 1).scratch.1 = destination n n := by
    simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, destination]
  obtain ⟨succeeded, outputs, cycles⟩ := execute_loop
    (riscvDimensionInitial p image basis S 4194300 1)
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    (copyAccess hn hp S) pos (by omega) enough
    rfl rfl (congrArg word hbase) rfl (congrArg word hscratch)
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
