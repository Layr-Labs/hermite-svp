import Submission.Input

namespace HermiteSVP.StraightColumn

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def gammaNum : Nat := 322324057653
def gammaDen : Nat := 1738886

/-- Seven-instruction copy of column 0.
Offsets 8 and 24 are rows 0 and 1 when `k = 2` and `inputLimbs = 1`.
When `k = 1` the second load and store land in the scratch implied by `S = 2784`. -/
def image : Image := ⟨[
  0x00853383, -- ld   x7, 8(a0)
  0x01853403, -- ld   x8, 24(a0)
  0x0075b023, -- sd   x7, 0(a1)
  0x0085b423, -- sd   x8, 8(a1)
  0x00100293, -- addi t0, x0, 1
  0x00000513, -- addi a0, x0, 0
  0x00000073  -- ecall
], []⟩

private abbrev word := BitVec.ofNat 64

private theorem getReg_setMem (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

private theorem read_write (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem word_toNat {addr : Nat} (h : addr < 2 ^ 64) : (word addr).toNat = addr := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem lit8 (base : Nat) (h : base + 8 < 2 ^ 64) :
    word base + 8 = word (base + 8) := by
  apply BitVec.eq_of_toNat_eq
  have hb : base < 2 ^ 64 := by omega
  simp [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide), Nat.mod_eq_of_lt h]

private theorem lit24 (base : Nat) (h : base + 24 < 2 ^ 64) :
    word base + 24 = word (base + 24) := by
  apply BitVec.eq_of_toNat_eq
  have hb : base < 2 ^ 64 := by omega
  simp [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (show 24 < 2 ^ 64 by decide), Nat.mod_eq_of_lt h]

private theorem lit0 (base : Nat) (h : base < 2 ^ 64) : word base + 0 = word base := by
  apply BitVec.eq_of_toNat_eq
  simp [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_zero, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (show (0 : Nat) < 2 ^ 64 by decide)]

private theorem sext8 (base : Nat) (h : base + 8 < 2 ^ 64) :
    word base + signExtend12 8 = word (base + 8) := by
  rw [signExtend12_8]
  exact lit8 base h

private theorem sext0 (base : Nat) : word base + signExtend12 0 = word base := by
  rw [signExtend12_0]
  exact BitVec.add_zero _

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem getMem_load (s : State) (rd rs : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.LD rd rs imm)).getMem a = s.getMem a := by
  dsimp [execInstrBr]
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem getReg_load_ne (s : State) (rd rs r : Reg) (imm : BitVec 12) (h : r ≠ rd) :
    (execInstrBr s (.LD rd rs imm)).getReg r = s.getReg r := by
  dsimp [execInstrBr]
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne (h := h.symm)]

private theorem getReg_load_eq (s : State) (rd rs : Reg) (imm : BitVec 12) (h : rd ≠ .x0) :
    (execInstrBr s (.LD rd rs imm)).getReg rd =
      s.getMem (s.getReg rs + signExtend12 imm) := by
  dsimp [execInstrBr]
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]

private theorem getMem_store (s : State) (rs1 rs2 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.SD rs1 rs2 imm)).getMem a =
      if a = s.getReg rs1 + signExtend12 imm then s.getReg rs2 else s.getMem a := by
  dsimp [execInstrBr]
  rw [MachineState.getMem_setPC, read_write]

private theorem getReg_store (s : State) (rs1 rs2 r : Reg) (imm : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 imm)).getReg r = s.getReg r := by
  dsimp [execInstrBr]
  rw [MachineState.getReg_setPC, getReg_setMem]

private theorem getMem_addi (s : State) (rd rs : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.ADDI rd rs imm)).getMem a = s.getMem a := by
  dsimp [execInstrBr]
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem pc_ld (s : State) (rd rs : Reg) (imm : BitVec 12) :
    (execInstrBr s (.LD rd rs imm)).pc = s.pc + 4 := by
  dsimp [execInstrBr, MachineState.setPC]

private theorem pc_sd (s : State) (rs1 rs2 : Reg) (imm : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 imm)).pc = s.pc + 4 := by
  dsimp [execInstrBr, MachineState.setPC]

private theorem pc_addi (s : State) (rd rs : Reg) (imm : BitVec 12) :
    (execInstrBr s (.ADDI rd rs imm)).pc = s.pc + 4 := by
  dsimp [execInstrBr, MachineState.setPC]

/-- The four doubleword addresses touched by the straight-line copy. -/
private structure ColumnAccess (p k : Nat) (regions : MemoryRegions) : Prop where
  load0 : regions.permits image (DIMENSION_INPUT_BASE + 8) 8 false = true
  load1 : regions.permits image (DIMENSION_INPUT_BASE + 24) 8 false = true
  store0 : regions.permits image (riscvDimensionOutputBase p k) 8 true = true
  store1 : regions.permits image (riscvDimensionOutputBase p k + 8) 8 true = true

/-- `k = 2` reads and writes the input and output buffers.
`k = 1` reads `B₀₀` from the input and writes coordinate 0; the second `ld`/`sd`
falls in the 32 scratch bytes left by `S = 2784` (`fixed = 2528`). -/
private theorem columnAccess {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2) :
    ColumnAccess p k (dimensionRegions p k image 2784 gammaNum gammaDen) := by
  have hp' : p = 1 ∨ p = 2 := by omega
  have hk' : k = 1 ∨ k = 2 := by omega
  rcases hp' with rfl | rfl
  · rcases hk' with rfl | rfl
    · exact ⟨by decide, by decide, by decide, by decide⟩
    · omega
  · rcases hk' with rfl | rfl
    · exact ⟨by decide, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide⟩

private theorem input_aligned :
    accessValid (word (DIMENSION_INPUT_BASE + 8)) 8 = true ∧
    accessValid (word (DIMENSION_INPUT_BASE + 24)) 8 = true := by
  constructor <;> decide

private theorem output_aligned {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2) :
    accessValid (word (riscvDimensionOutputBase p k)) 8 = true ∧
    accessValid (word (riscvDimensionOutputBase p k + 8)) 8 = true := by
  have hp' : p = 1 ∨ p = 2 := by omega
  have hk' : k = 1 ∨ k = 2 := by omega
  rcases hp' with rfl | rfl
  · rcases hk' with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · omega
  · rcases hk' with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

private theorem out_room (p k : Nat) (hp : p ≤ 2) (hk : k ≤ 2) :
    riscvDimensionOutputBase p k + 16 < 2 ^ 64 := by
  interval_cases p <;> interval_cases k <;> decide

private theorem dst_separated {p k : Nat} (hp : p ≤ 2) (hk : k ≤ 2) :
    word (riscvDimensionOutputBase p k) ≠ word (riscvDimensionOutputBase p k + 8) := by
  have h := out_room p k hp hk
  refine encoded_ne ?_ ?_ (by omega)
  · omega
  · omega

/-- Copy column 0 and halt. Worst-case cost is 7, with no branch and no multiply. -/
theorem run {p k : Nat} (basis : Basis k) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2)
    (input : RiscvDimensionInput p basis) :
    let result := execute image 7 (riscvDimensionInitial p image basis 2784 gammaNum gammaDen)
      (some (dimensionRegions p k image 2784 gammaNum gammaDen))
    result.exit = .success ∧
      riscvDimensionOutput p k gammaNum gammaDen result.state =
        (fun i : Fin k => basis i ⟨0, hk⟩) ∧
      result.cycles = 7 := by
  let regions := dimensionRegions p k image 2784 gammaNum gammaDen
  let s0 := riscvDimensionInitial p image basis 2784 gammaNum gammaDen
  have access := columnAccess hk hkp hp
  have aligned := output_aligned hk hkp hp
  have pc0 : s0.pc = BitVec.ofNat 64 4096 := rfl
  have a0_0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have a1_0 : s0.getReg .x11 = word (riscvDimensionOutputBase p k) := rfl
  let s1 := execInstrBr s0 (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.LD .x8 .x10 24)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SD .x11 .x8 8)
  let s5 := execInstrBr s4 (.ADDI .x5 .x0 1)
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4) := by
    rw [pc_ld]; rw [pc0]; rfl
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2) := by
    rw [pc_ld, pc1]; rfl
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 3) := by
    rw [pc_sd, pc2]; rfl
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 4) := by
    rw [pc_sd, pc3]; rfl
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 5) := by
    rw [pc_addi, pc4]; rfl
  have pc6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 6) := by
    rw [pc_addi, pc5]; rfl
  have a0_1 : s1.getReg .x10 = s0.getReg .x10 :=
    getReg_load_ne s0 .x7 .x10 .x10 8 (by decide)
  have a0_2 : s2.getReg .x10 = s0.getReg .x10 := by
    rw [getReg_load_ne s1 .x8 .x10 .x10 24 (by decide), a0_1]
  have a1_1 : s1.getReg .x11 = s0.getReg .x11 :=
    getReg_load_ne s0 .x7 .x10 .x11 8 (by decide)
  have a1_2 : s2.getReg .x11 = s0.getReg .x11 := by
    rw [getReg_load_ne s1 .x8 .x10 .x11 24 (by decide), a1_1]
  have a1_3 : s3.getReg .x11 = s0.getReg .x11 := by
    rw [getReg_store s2 .x11 .x7 .x11 0, a1_2]
  have x7_1 : s1.getReg .x7 = s0.getMem (s0.getReg .x10 + 8) :=
    getReg_load_eq s0 .x7 .x10 8 (by decide)
  have x7_2 : s2.getReg .x7 = s1.getReg .x7 :=
    getReg_load_ne s1 .x8 .x10 .x7 24 (by decide)
  have x7_3 : s3.getReg .x7 = s2.getReg .x7 :=
    getReg_store s2 .x11 .x7 .x7 0
  have x8_2 : s2.getReg .x8 = s1.getMem (s1.getReg .x10 + 24) :=
    getReg_load_eq s1 .x8 .x10 24 (by decide)
  have x8_3 : s3.getReg .x8 = s2.getReg .x8 :=
    getReg_store s2 .x11 .x7 .x8 0
  have mem1 (a : Word) : s1.getMem a = s0.getMem a := getMem_load s0 .x7 .x10 8 a
  have mem2 (a : Word) : s2.getMem a = s0.getMem a := by
    rw [getMem_load s1 .x8 .x10 24, mem1]
  have in8 : DIMENSION_INPUT_BASE + 8 < 2 ^ 64 := by decide
  have in24 : DIMENSION_INPUT_BASE + 24 < 2 ^ 64 := by decide
  have perm0 : regions.permits image (s0.getReg .x10 + 8).toNat 8 false = true := by
    rw [a0_0, lit8 DIMENSION_INPUT_BASE in8, word_toNat in8]
    exact access.load0
  have perm1 : regions.permits image (s1.getReg .x10 + 24).toNat 8 false = true := by
    rw [a0_1, a0_0, lit24 DIMENSION_INPUT_BASE in24, word_toNat in24]
    exact access.load1
  have ok0 : accessValid (s0.getReg .x10 + 8) 8 = true := by
    rw [a0_0, lit8 DIMENSION_INPUT_BASE in8]
    exact input_aligned.1
  have ok1 : accessValid (s1.getReg .x10 + 24) 8 = true := by
    rw [a0_1, a0_0, lit24 DIMENSION_INPUT_BASE in24]
    exact input_aligned.2
  have out0_lt : riscvDimensionOutputBase p k < 2 ^ 64 := by
    have h := out_room p k (by omega) (by omega)
    omega
  have out1_lt : riscvDimensionOutputBase p k + 8 < 2 ^ 64 := by
    have h := out_room p k (by omega) (by omega)
    omega
  have perm2 : regions.permits image (s2.getReg .x11 + 0).toNat 8 true = true := by
    rw [a1_2, a1_0, lit0 (riscvDimensionOutputBase p k) out0_lt, word_toNat out0_lt]
    exact access.store0
  have perm3 : regions.permits image (s3.getReg .x11 + 8).toNat 8 true = true := by
    rw [a1_3, a1_0, lit8 (riscvDimensionOutputBase p k) out1_lt, word_toNat out1_lt]
    exact access.store1
  have ok2 : accessValid (s2.getReg .x11 + 0) 8 = true := by
    rw [a1_2, a1_0, lit0 (riscvDimensionOutputBase p k) out0_lt]
    exact aligned.1
  have ok3 : accessValid (s3.getReg .x11 + 8) 8 = true := by
    rw [a1_3, a1_0, lit8 (riscvDimensionOutputBase p k) out1_lt]
    exact aligned.2
  have load0 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x7 .x10 8)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8).toNat 8 false = true
      exact perm0
    change (if accessValid (s0.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [ok0]; simp
  have load1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x8 .x10 24)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + 24).toNat 8 false = true
      exact perm1
    change (if accessValid (s1.getReg .x10 + 24) 8 then some s2 else none) = _
    rw [ok1]; simp
  have store0 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.SD .x11 .x7 0)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0).toNat 8 true = true
      exact perm2
    change (if accessValid (s2.getReg .x11 + 0) 8 then some s3 else none) = _
    rw [ok2]; simp
  have store1 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.SD .x11 .x8 8)) (by decide) pc3 rfl)
    · change regions.permits image (s3.getReg .x11 + 8).toNat 8 true = true
      exact perm3
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [ok3]; simp
  have setHalt : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 4 (.base (.ADDI .x5 .x0 1)) (by decide) pc4 rfl) rfl rfl
  have setStatus : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 5 (.base (.ADDI .x10 .x0 0)) (by decide) pc5 rfl) rfl rfl
  have steps := load0.thenDo load1 |>.thenDo store0 |>.thenDo store1 |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image s6 6 (.base .ECALL) (by decide) pc6 rfl) rfl rfl 0
  have src0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) =
      BitVec.ofInt 64 (basis ⟨0, hk⟩ ⟨0, hk⟩) := by
    have hidx : DIMENSION_INPUT_BASE + 8 * (1 + k * 0) = DIMENSION_INPUT_BASE + 8 := by omega
    simpa [hidx] using initial_column0 image basis hk hkp hp 2784 gammaNum gammaDen ⟨0, hk⟩
  have col0 : s6.getMem (word (riscvDimensionOutputBase p k)) =
      BitVec.ofInt 64 (basis ⟨0, hk⟩ ⟨0, hk⟩) := by
    have mem6 := getMem_addi s5 .x10 .x0 0 (word (riscvDimensionOutputBase p k))
    have mem5 := getMem_addi s4 .x5 .x0 1 (word (riscvDimensionOutputBase p k))
    rw [mem6, mem5]
    have split4 := getMem_store s3 .x11 .x8 8 (word (riscvDimensionOutputBase p k))
    have ne := dst_separated (p := p) (k := k) (by omega) (by omega)
    rw [a1_3, a1_0, sext8 _ out1_lt] at split4
    rw [split4, if_neg ne]
    have split3 := getMem_store s2 .x11 .x7 0 (word (riscvDimensionOutputBase p k))
    rw [a1_2, a1_0, sext0] at split3
    rw [split3, if_pos rfl, x7_2, x7_1, a0_0, lit8 DIMENSION_INPUT_BASE in8]
    exact src0
  have col1_addr (a : Word) : s4.getMem a =
      if a = word (riscvDimensionOutputBase p k + 8) then
        s0.getMem (word (DIMENSION_INPUT_BASE + 24)) else s3.getMem a := by
    have split4 := getMem_store s3 .x11 .x8 8 a
    rw [a1_3, a1_0, sext8 _ out1_lt, x8_3, x8_2, a0_1, a0_0,
      lit24 DIMENSION_INPUT_BASE in24, mem1] at split4
    exact split4
  dsimp only
  rw [halted]
  refine ⟨rfl, ?_, rfl⟩
  funext i
  have ow : outputLimbs p gammaNum gammaDen = 1 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  have bits : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
  have round (x : Int) (habs : x.natAbs < 2 ^ 17) :
      (BitVec.ofInt 64 x).toInt = x := by
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, hk⟩ := Fin.ext h0
    have hidx : riscvDimensionOutputBase p k + 8 * i.val = riscvDimensionOutputBase p k := by
      simp [hi, Nat.mul_zero, Nat.add_zero]
    rw [hidx, col0, hi]
    exact round _ (bits ▸ input.2 ⟨0, hk⟩ ⟨0, hk⟩)
  · have h1 : i.val = 1 := by have := i.isLt; omega
    have hk2 : k = 2 := by have := i.isLt; omega
    have hidx : riscvDimensionOutputBase p k + 8 * i.val = riscvDimensionOutputBase p k + 8 := by
      rw [h1]
    have src1 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) =
        BitVec.ofInt 64 (basis i ⟨0, hk⟩) := by
      have hshift : DIMENSION_INPUT_BASE + 8 * (1 + k * i.val) = DIMENSION_INPUT_BASE + 24 := by
        rw [h1, hk2]
      simpa [hshift] using initial_column0 image basis hk hkp hp 2784 gammaNum gammaDen i
    have habs : (basis i ⟨0, hk⟩).natAbs < 2 ^ 17 := by
      simpa [bits] using input.2 i ⟨0, hk⟩
    have mem6 := getMem_addi s5 .x10 .x0 0 (word (riscvDimensionOutputBase p k + 8))
    have mem5 := getMem_addi s4 .x5 .x0 1 (word (riscvDimensionOutputBase p k + 8))
    rw [hidx, mem6, mem5, col1_addr, if_pos rfl, src1]
    exact round _ habs

end HermiteSVP.StraightColumn
