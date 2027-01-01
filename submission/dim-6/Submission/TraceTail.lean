import Submission.Column
import Submission.Math

namespace HermiteSVP.RiscvChallenge

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem bne_getReg (s : State) (rs1 rs2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE rs1 rs2 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]
  split <;> exact MachineState.getReg_setPC

private theorem bne_mem (s : State) (rs1 rs2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE rs1 rs2 off)).mem = s.mem := by
  simp only [execInstrBr]
  split <;> rfl

private structure OutputAccess (p k : Nat) (S : Nat) : Prop where
  store : (dimensionRegions p k image S 69241 1).permits image
    (word (riscvDimensionOutputBase p k)).toNat 8 true = true

private theorem outputAccess {p k : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 6) (S : Nat) :
    OutputAccess p k S := by
  have ow : outputLimbs p 69241 1 = 1 := by interval_cases p <;> decide
  constructor
  have hb : riscvDimensionOutputBase p k < 2^64 := by
    simp [riscvDimensionOutputBase, inputBytes, outputLimbs, DIMENSION_INPUT_BASE]
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    simp [iw]
    have hk2 : k * k ≤ 36 := Nat.mul_le_mul (show k ≤ 6 by omega) (show k ≤ 6 by omega)
    omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  simp [MemoryRegions.permits, dimensionRegions, regionContains, outputBytes, ow]
  omega

/-- Two checked instructions reach the column loop on a non-64-bit determinant. -/
private theorem columnEarly {p k : Nat} (basis : Basis k) (S : Nat) (s : State)
    (regions : MemoryRegions) (pc : s.pc = 0x1750)
    (hh : s.getReg .x29 ≠ (s.getReg .x28).sshiftRight 63)
    (base : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (out : s.getReg .x11 = word (riscvDimensionOutputBase p k))
    (dim : s.getReg .x12 = word k)
    (mem : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem) :
    ∃ t, GuardedRuns regions image s t 2 2 ∧ t.pc = 0x1778 ∧
      t.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      t.getReg .x11 = word (riscvDimensionOutputBase p k) ∧
      t.getReg .x12 = word k ∧
      t.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
  let a := execInstrBr s (.SRAI .x1 .x28 63)
  have pca : a.pc = 0x1754 := by change s.pc + 4 = _; rw [pc]; rfl
  have ha : a.getReg .x1 = (s.getReg .x28).sshiftRight 63 := by rfl
  let b := execInstrBr a (.BNE .x29 .x1 36)
  have pcb : b.pc = 0x1778 := by
    have hn : a.getReg .x29 ≠ a.getReg .x1 := by
      rw [ha, show a.getReg .x29 = s.getReg .x29 from rfl]
      exact hh
    simp [b, execInstrBr, hn, pca, MachineState.setPC] <;> rfl
  have ra : GuardedRuns regions image s a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 468 (.base (.SRAI .x1 .x28 63)) (by decide) pc rfl) rfl rfl
  have rb : GuardedRuns regions image a b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a 469 (.base (.BNE .x29 .x1 36)) (by decide) pca rfl) rfl rfl
  refine ⟨b, ra.thenDo rb, pcb, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp [b, execInstrBr]
    split <;> simp [a, execInstrBr, MachineState.getReg_setReg_ne, base, out, dim, mem]
  all_goals exact mem

/-- Eight checked instructions reach the column loop on a large signed-64 determinant. -/
private theorem columnLate {p k : Nat} (basis : Basis k) (S : Nat) (s : State)
    (regions : MemoryRegions) (pc : s.pc = 0x1750)
    (hh : s.getReg .x29 = (s.getReg .x28).sshiftRight 63)
    (hflag : BitVec.ult (word 642116)
      ((((s.getReg .x28).sshiftRight 63) ^^^ s.getReg .x28) - (s.getReg .x28).sshiftRight 63) = true)
    (base : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (out : s.getReg .x11 = word (riscvDimensionOutputBase p k))
    (dim : s.getReg .x12 = word k)
    (mem : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem) :
    ∃ t, GuardedRuns regions image s t 8 8 ∧ t.pc = 0x1778 ∧
      t.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      t.getReg .x11 = word (riscvDimensionOutputBase p k) ∧
      t.getReg .x12 = word k ∧
      t.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
  let a := execInstrBr s (.SRAI .x1 .x28 63)
  have pca : a.pc = 0x1754 := by change s.pc + 4 = _; rw [pc]; rfl
  have ha : a.getReg .x1 = (s.getReg .x28).sshiftRight 63 := by rfl
  let b := execInstrBr a (.BNE .x29 .x1 36)
  have pcb : b.pc = 0x1758 := by
    have he : a.getReg .x29 = a.getReg .x1 := by
      rw [ha, show a.getReg .x29 = s.getReg .x29 from rfl]
      exact hh
    simp [b, execInstrBr, he, pca, MachineState.setPC] <;> rfl
  let c := execInstrBr b (.XOR .x30 .x1 .x28)
  have pcc : c.pc = 0x175c := by change b.pc + 4 = _; rw [pcb]; rfl
  let d := execInstrBr c (.SUB .x30 .x30 .x1)
  have pcd : d.pc = 0x1760 := by change c.pc + 4 = _; rw [pcc]; rfl
  let e := execInstrBr d (.LUI .x31 0x9d)
  have pce : e.pc = 0x1764 := by change d.pc + 4 = _; rw [pcd]; rfl
  let f := execInstrBr e (.ADDI .x31 .x31 (-956))
  have pcf : f.pc = 0x1768 := by change e.pc + 4 = _; rw [pce]; rfl
  let g := execInstrBr f (.SLTU .x15 .x31 .x30)
  have pcg : g.pc = 0x176c := by change f.pc + 4 = _; rw [pcf]; rfl
  let h := execInstrBr g (.BNE .x15 .x0 12)
  have pch : h.pc = 0x1778 := by
    have hv : g.getReg .x15 = 1 := by
      change (if BitVec.ult (f.getReg .x31) (f.getReg .x30) then 1 else 0) = 1
      have hz : f.getReg .x31 = word 642116 := by change word 643072 + signExtend12 (-956) = word 642116; decide
      have hm : f.getReg .x30 = (((s.getReg .x28).sshiftRight 63) ^^^ s.getReg .x28) - (s.getReg .x28).sshiftRight 63 := by
        have hb1 : b.getReg .x1 = a.getReg .x1 := bne_getReg a .x29 .x1 36 .x1
        have hb28 : b.getReg .x28 = a.getReg .x28 := bne_getReg a .x29 .x1 36 .x28
        change (b.getReg .x1 ^^^ b.getReg .x28) - b.getReg .x1 = _
        rw [hb1, hb28, ha, show a.getReg .x28 = s.getReg .x28 from rfl]
      rw [hz, hm, hflag]; rfl
    simp [h, execInstrBr, hv, pcg, MachineState.setPC] <;> rfl
  have ra : GuardedRuns regions image s a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 468 (.base (.SRAI .x1 .x28 63)) (by decide) pc rfl) rfl rfl
  have rb : GuardedRuns regions image a b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a 469 (.base (.BNE .x29 .x1 36)) (by decide) pca rfl) rfl rfl
  have rc : GuardedRuns regions image b c 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b 470 (.base (.XOR .x30 .x1 .x28)) (by decide) pcb rfl) rfl rfl
  have rd : GuardedRuns regions image c d 1 1 := GuardedRuns.ordinary
    (fetch_of_code image c 471 (.base (.SUB .x30 .x30 .x1)) (by decide) pcc rfl) rfl rfl
  have re : GuardedRuns regions image d e 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d 472 (.base (.LUI .x31 0x9d)) (by decide) pcd rfl) rfl rfl
  have rf : GuardedRuns regions image e f 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e 473 (.base (.ADDI .x31 .x31 (-956))) (by decide) pce rfl) rfl rfl
  have rg : GuardedRuns regions image f g 1 1 := GuardedRuns.ordinary
    (fetch_of_code image f 474 (.base (.SLTU .x15 .x31 .x30)) (by decide) pcf rfl) rfl rfl
  have rh : GuardedRuns regions image g h 1 1 := GuardedRuns.ordinary
    (fetch_of_code image g 475 (.base (.BNE .x15 .x0 12)) (by decide) pcg rfl) rfl rfl
  have runs := ((((((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re).thenDo rf).thenDo rg).thenDo rh
  have hb (r : Reg) : b.getReg r = a.getReg r := bne_getReg a .x29 .x1 36 r
  have hbm : b.mem = a.mem := bne_mem a .x29 .x1 36
  have hhreg (r : Reg) : h.getReg r = g.getReg r := bne_getReg g .x15 .x0 12 r
  have hhm : h.mem = g.mem := bne_mem g .x15 .x0 12
  refine ⟨h, runs, pch, ?_, ?_, ?_, ?_⟩
  · rw [hhreg]
    change b.getReg .x10 = _
    rw [hb]
    exact base
  · rw [hhreg]
    change b.getReg .x11 = _
    rw [hb]
    exact out
  · rw [hhreg]
    change b.getReg .x12 = _
    rw [hb]
    exact dim
  · rw [hhm]
    change b.mem = _
    rw [hbm]
    exact mem

/-- Small determinants take ten instructions to the common HALT block. -/
private theorem smallRun {p k : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 6)
    (basis : Basis k) (S : Nat) (s : State)
    (hk6 : k ≤ 6) (pc : s.pc = 0x1750)
    (hh : s.getReg .x29 = (s.getReg .x28).sshiftRight 63)
    (hflag : BitVec.ult (word 642116)
      ((((s.getReg .x28).sshiftRight 63) ^^^ s.getReg .x28) - (s.getReg .x28).sshiftRight 63) = false)
    (out : s.getReg .x11 = word (riscvDimensionOutputBase p k))
    (mem : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem) :
    ∃ t, GuardedRuns (dimensionRegions p k image S 69241 1) image s t 12 12 ∧
      t.pc = 0x179c ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
      t.mem = ((riscvDimensionInitial p image basis S 69241 1).setMem
        (word (riscvDimensionOutputBase p k)) (s.getReg .x28)).mem := by
  let a := execInstrBr s (.SRAI .x1 .x28 63)
  have pca : a.pc = 0x1754 := by change s.pc + 4 = _; rw [pc]; rfl
  have ha : a.getReg .x1 = (s.getReg .x28).sshiftRight 63 := by rfl
  let b := execInstrBr a (.BNE .x29 .x1 36)
  have pcb : b.pc = 0x1758 := by
    have he : a.getReg .x29 = a.getReg .x1 := by
      rw [ha, show a.getReg .x29 = s.getReg .x29 from rfl]
      exact hh
    simp [b, execInstrBr, he, pca, MachineState.setPC] <;> rfl
  let c := execInstrBr b (.XOR .x30 .x1 .x28)
  have pcc : c.pc = 0x175c := by change b.pc + 4 = _; rw [pcb]; rfl
  let d := execInstrBr c (.SUB .x30 .x30 .x1)
  have pcd : d.pc = 0x1760 := by change c.pc + 4 = _; rw [pcc]; rfl
  let e := execInstrBr d (.LUI .x31 0x9d)
  have pce : e.pc = 0x1764 := by change d.pc + 4 = _; rw [pcd]; rfl
  let f := execInstrBr e (.ADDI .x31 .x31 (-956))
  have pcf : f.pc = 0x1768 := by change e.pc + 4 = _; rw [pce]; rfl
  let g := execInstrBr f (.SLTU .x15 .x31 .x30)
  have pcg : g.pc = 0x176c := by change f.pc + 4 = _; rw [pcf]; rfl
  let h := execInstrBr g (.BNE .x15 .x0 12)
  have pch : h.pc = 0x1770 := by
    have hv : g.getReg .x15 = 0 := by
      change (if BitVec.ult (f.getReg .x31) (f.getReg .x30) then 1 else 0) = 0
      have hz : f.getReg .x31 = word 642116 := by change word 643072 + signExtend12 (-956) = word 642116; decide
      have hm : f.getReg .x30 = (((s.getReg .x28).sshiftRight 63) ^^^ s.getReg .x28) - (s.getReg .x28).sshiftRight 63 := by
        have hb1 : b.getReg .x1 = a.getReg .x1 := bne_getReg a .x29 .x1 36 .x1
        have hb28 : b.getReg .x28 = a.getReg .x28 := bne_getReg a .x29 .x1 36 .x28
        change (b.getReg .x1 ^^^ b.getReg .x28) - b.getReg .x1 = _
        rw [hb1, hb28, ha, show a.getReg .x28 = s.getReg .x28 from rfl]
      rw [hz, hm, hflag]; rfl
    simp [h, execInstrBr, hv, pcg, MachineState.setPC] <;> rfl
  have outh : h.getReg .x11 = word (riscvDimensionOutputBase p k) := by
    have hb11 : b.getReg .x11 = a.getReg .x11 := bne_getReg a .x29 .x1 36 .x11
    have hhreg : h.getReg .x11 = g.getReg .x11 := bne_getReg g .x15 .x0 12 .x11
    rw [hhreg]
    change b.getReg .x11 = _
    rw [hb11]
    exact out
  have hm : h.mem = s.mem := by
    have hbm : b.mem = a.mem := bne_mem a .x29 .x1 36
    have hhm : h.mem = g.mem := bne_mem g .x15 .x0 12
    rw [hhm]
    change b.mem = _
    rw [hbm]
    rfl
  let i := execInstrBr h (.SD .x11 .x28 0)
  have pci : i.pc = 0x1774 := by change h.pc + 4 = _; rw [pch]; rfl
  let j := execInstrBr i (.JAL .x0 32)
  have pcj : j.pc = 0x1794 := by change i.pc + signExtend21 32 = _; rw [pci]; rfl
  let l := execInstrBr j (.ADDI .x5 .x0 1)
  have pcl : l.pc = 0x1798 := by change j.pc + 4 = _; rw [pcj]; rfl
  let m := execInstrBr l (.ADDI .x10 .x0 0)
  have pcm : m.pc = 0x179c := by change l.pc + 4 = _; rw [pcl]; rfl
  have ra : GuardedRuns (dimensionRegions p k image S 69241 1) image s a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 468 (.base (.SRAI .x1 .x28 63)) (by decide) pc rfl) rfl rfl
  have rb : GuardedRuns (dimensionRegions p k image S 69241 1) image a b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a 469 (.base (.BNE .x29 .x1 36)) (by decide) pca rfl) rfl rfl
  have rc : GuardedRuns (dimensionRegions p k image S 69241 1) image b c 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b 470 (.base (.XOR .x30 .x1 .x28)) (by decide) pcb rfl) rfl rfl
  have rd : GuardedRuns (dimensionRegions p k image S 69241 1) image c d 1 1 := GuardedRuns.ordinary
    (fetch_of_code image c 471 (.base (.SUB .x30 .x30 .x1)) (by decide) pcc rfl) rfl rfl
  have re : GuardedRuns (dimensionRegions p k image S 69241 1) image d e 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d 472 (.base (.LUI .x31 0x9d)) (by decide) pcd rfl) rfl rfl
  have rf : GuardedRuns (dimensionRegions p k image S 69241 1) image e f 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e 473 (.base (.ADDI .x31 .x31 (-956))) (by decide) pce rfl) rfl rfl
  have rg : GuardedRuns (dimensionRegions p k image S 69241 1) image f g 1 1 := GuardedRuns.ordinary
    (fetch_of_code image f 474 (.base (.SLTU .x15 .x31 .x30)) (by decide) pcf rfl) rfl rfl
  have rh : GuardedRuns (dimensionRegions p k image S 69241 1) image g h 1 1 := GuardedRuns.ordinary
    (fetch_of_code image g 475 (.base (.BNE .x15 .x0 12)) (by decide) pcg rfl) rfl rfl
  have ri : GuardedRuns (dimensionRegions p k image S 69241 1) image h i 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image h 476 (.base (.SD .x11 .x28 0)) (by decide) pch rfl)
    · change (dimensionRegions p k image S 69241 1).permits image (h.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, outh]
      exact (outputAccess hk0 hkp hp S).store
    · change (if accessValid (h.getReg .x11 + 0#64) 8 then some i else none) = some i
      rw [BitVec.add_zero, outh]
      have hb : riscvDimensionOutputBase p k < 2^64 := by
        have iw : inputLimbs p = 1 := by interval_cases p <;> decide
        simp [riscvDimensionOutputBase, inputBytes, iw, DIMENSION_INPUT_BASE]
        have hk2 : k * k ≤ 36 := Nat.mul_le_mul hk6 hk6
        omega
      have hb8 : riscvDimensionOutputBase p k + 8 < 2^64 := by
        have iw : inputLimbs p = 1 := by interval_cases p <;> decide
        simp [riscvDimensionOutputBase, inputBytes, iw, DIMENSION_INPUT_BASE]
        have hk2 : k * k ≤ 36 := Nat.mul_le_mul hk6 hk6
        omega
      rw [access_word (Nat.le_of_lt hb8) (by
        have iw : inputLimbs p = 1 := by interval_cases p <;> decide
        simp [riscvDimensionOutputBase, inputBytes, iw, DIMENSION_INPUT_BASE])]; rfl
  have rj : GuardedRuns (dimensionRegions p k image S 69241 1) image i j 1 1 := GuardedRuns.ordinary
    (fetch_of_code image i 477 (.base (.JAL .x0 32)) (by decide) pci rfl) rfl rfl
  have rl : GuardedRuns (dimensionRegions p k image S 69241 1) image j l 1 1 := GuardedRuns.ordinary
    (fetch_of_code image j 485 (.base (.ADDI .x5 .x0 1)) (by decide) pcj rfl) rfl rfl
  have rm : GuardedRuns (dimensionRegions p k image S 69241 1) image l m 1 1 := GuardedRuns.ordinary
    (fetch_of_code image l 486 (.base (.ADDI .x10 .x0 0)) (by decide) pcl rfl) rfl rfl
  have runs := ((((((((((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re).thenDo rf).thenDo rg).thenDo rh).thenDo ri).thenDo rj).thenDo rl).thenDo rm
  refine ⟨m, runs, pcm, by rfl, by rfl, ?_⟩
  change (h.setMem (h.getReg .x11 + signExtend12 0) (h.getReg .x28)).mem = _
  rw [outh]
  have hz : signExtend12 (0 : BitVec 12) = (0 : BitVec 64) := by rfl
  have haddr : word (riscvDimensionOutputBase p k) + signExtend12 (0 : BitVec 12) =
      word (riscvDimensionOutputBase p k) := by
    rw [hz]
    exact BitVec.add_zero _
  have hval : h.getReg .x28 = s.getReg .x28 := by
    rw [bne_getReg g .x15 .x0 12 .x28]
    change b.getReg .x28 = s.getReg .x28
    rw [bne_getReg a .x29 .x1 36 .x28]
    change (s.setReg .x1 ((s.getReg .x28).sshiftRight 63)).getReg .x28 = _
    exact MachineState.getReg_setReg_ne _ _ _ _ (by decide)
  rw [haddr, hval]
  change (h.setMem (word (riscvDimensionOutputBase p k)) (s.getReg .x28)).mem = _
  simp only [MachineState.setMem]
  rw [hm, mem]


private theorem initial_output_zero {p k : Nat} (hkp : k ≤ p) (hp : p ≤ 6)
    (basis : Basis k) (S : Nat) (i : Nat) (hi : i < k) :
    (riscvDimensionInitial p image basis S 69241 1).getMem
      (word (riscvDimensionOutputBase p k + 8 * i)) = 0 := by
  change (riscvDimensionInitial p image basis S 69241 1).mem _ = 0
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have hdata : dataBase image = 2^64 := by rfl
  have hout : riscvDimensionOutputBase p k + 8 * i < 2^64 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, DIMENSION_INPUT_BASE]
    have hk2 : k * k ≤ 36 := Nat.mul_le_mul (show k ≤ 6 by omega) (show k ≤ 6 by omega)
    omega
  have hout' : DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * i < 2^64 := by
    simpa [riscvDimensionOutputBase, inputBytes, iw] using hout
  simp [riscvDimensionInitial, MachineState.setReg, hdata, riscvDimensionOutputBase,
    inputBytes, iw, word, BitVec.toNat_ofNat]
  have hmod : (DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * i) % 18446744073709551616 =
      DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * i := Nat.mod_eq_of_lt hout'
  rw [hmod]
  rw [if_neg (by omega), if_neg (by omega)]

/-- Complete execution of the small-determinant branch. -/
theorem executeSmall {p k W : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hk6 : k ≤ 6)
    (hp : p ≤ 6) (basis : Basis k) (input : RiscvDimensionInput p basis)
    (S : Nat) (enough : 13 ≤ W) (s : State) (pc : s.pc = 0x1750)
    (out : s.getReg .x11 = word (riscvDimensionOutputBase p k))
    (mem : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (d : Int) (hd : d = basis.det) (db : -(2:Int)^127 ≤ d ∧ d < 2^127)
    (ds : d.natAbs ≤ 642116)
    (packs : pack (s.getReg .x28) (s.getReg .x29) = BitVec.ofInt 128 d) :
    let result := execute image W s (some (dimensionRegions p k image S 69241 1))
    result.exit = .success ∧ result.cycles = 13 ∧
      riscvDimensionOutput p k 69241 1 result.state = detAxis hk0 basis := by
  obtain ⟨hh, hf⟩ := small_conditions basis input d hd (s.getReg .x28) (s.getReg .x29) db packs ds
  obtain ⟨t, runs, pct, h5, h10, mt⟩ := smallRun hk0 hkp hp basis S s hk6 pc hh hf out mem
  have halted := runs.halt_success
    (fetch_of_code image t 487 (.base .ECALL) (by decide) pct rfl) h5 h10 (W - 13)
  have hlo : (s.getReg .x28).toInt = d := toInt_of_pack_sign _ _ hh db packs
  dsimp only
  rw [show W = 12 + (W - 13 + 1) by omega, halted]
  refine ⟨rfl, by rfl, ?_⟩
  have hm (a : Word) : t.getMem a = if a = word (riscvDimensionOutputBase p k)
      then s.getReg .x28 else (riscvDimensionInitial p image basis S 69241 1).getMem a := by
    have hf : t.mem = ((riscvDimensionInitial p image basis S 69241 1).setMem
      (word (riscvDimensionOutputBase p k)) (s.getReg .x28)).mem := mt
    change t.mem a = _
    rw [hf]
    exact readMem_writeMem _ _ _ _
  have ow : outputLimbs p 69241 1 = 1 := by interval_cases p <;> decide
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero]
  by_cases hi : i = ⟨0, hk0⟩
  · subst i
    simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, mul_zero, add_zero, detAxis, if_true, hd]
    rw [hm, if_pos rfl]
    exact hlo.trans hd
  · have hiv : i.val ≠ 0 := by
      intro hz
      apply hi
      exact Fin.ext hz
    have hne : word (riscvDimensionOutputBase p k + 8 * i.val) ≠ word (riscvDimensionOutputBase p k) := by
      intro he
      have ht := congrArg BitVec.toNat he
      have hb : riscvDimensionOutputBase p k + 8 * i < 2^64 := by
        have iw : inputLimbs p = 1 := by interval_cases p <;> decide
        have ile : i.val ≤ 6 := by omega
        simp [riscvDimensionOutputBase, inputBytes, iw, DIMENSION_INPUT_BASE]
        have hk2 : k * k ≤ 36 := Nat.mul_le_mul hk6 hk6
        omega
      have hb0 : riscvDimensionOutputBase p k < 2^64 := by omega
      simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb0] at ht
      omega
    rw [show riscvDimensionOutputBase p k + 8 * i.val = riscvDimensionOutputBase p k + 8 * i.val from rfl]
    rw [hm, if_neg hne]
    rw [initial_output_zero hkp hp basis S i.val i.isLt]
    simp [detAxis, hi]

theorem inputs_at_column {p k : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 6)
    (basis : Basis k) (S : Nat) (s : State)
    (mem : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem) (i : Fin k) :
    s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * i.val))) =
      BitVec.ofInt 64 (basis i ⟨0, hk0⟩) := by
  have hm : s.getMem (word (source k i.val 0)) =
      (riscvDimensionInitial p image basis S 69241 1).getMem (word (source k i.val 0)) := by
    change s.mem (word (source k i.val 0)) =
      (riscvDimensionInitial p image basis S 69241 1).mem (word (source k i.val 0))
    rw [mem]
  change s.getMem (word (source k i.val 0)) = _
  rw [hm]
  exact initial_entry hkp hp basis S i ⟨0, hk0⟩

/-- Complete execution for a determinant which is not signed-64-bit. -/
theorem executeColumnEarly {p k W : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hk6 : k ≤ 6)
    (hp : p ≤ 6) (basis : Basis k) (input : RiscvDimensionInput p basis)
    (S : Nat) (enough : 6 * k + 6 ≤ W) (s : State) (pc : s.pc = 0x1750)
    (hh : s.getReg .x29 ≠ (s.getReg .x28).sshiftRight 63)
    (base : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (out : s.getReg .x11 = word (riscvDimensionOutputBase p k))
    (dim : s.getReg .x12 = word k)
    (mem : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem) :
    let result := execute image W s (some (dimensionRegions p k image S 69241 1))
    result.exit = .success ∧ result.cycles = 6 * k + 6 ∧
      riscvDimensionOutput p k 69241 1 result.state = fun i => basis i ⟨0, hk0⟩ := by
  obtain ⟨t, run, pct, bt, ot, dt, mt⟩ := columnEarly basis S s (dimensionRegions p k image S 69241 1) pc hh base out dim mem
  obtain ⟨halted, outputs, cycles⟩ := TraceColumn.run (W := W - 2) basis hk0 hkp hp S (by omega) input t
    pct bt ot dt (inputs_at_column hk0 hkp hp basis S t mt)
  dsimp only
  rw [show W = 2 + (W - 2) by omega, run (W - 2)]
  simp only [TraceColumn.image] at halted outputs cycles
  simp [Execution.charge, halted, outputs, cycles, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  ring

/-- Complete execution for a large signed-64-bit determinant. -/
theorem executeColumnLate {p k W : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hk6 : k ≤ 6)
    (hp : p ≤ 6) (basis : Basis k) (input : RiscvDimensionInput p basis)
    (S : Nat) (enough : 6 * k + 12 ≤ W) (s : State) (pc : s.pc = 0x1750)
    (db : -(2:Int)^127 ≤ basis.det ∧ basis.det < 2^127)
    (packs : pack (s.getReg .x28) (s.getReg .x29) = BitVec.ofInt 128 basis.det)
    (large : ¬ basis.det.natAbs ≤ 642116)
    (hh : s.getReg .x29 = (s.getReg .x28).sshiftRight 63)
    (base : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (out : s.getReg .x11 = word (riscvDimensionOutputBase p k))
    (dim : s.getReg .x12 = word k)
    (mem : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem) :
    let result := execute image W s (some (dimensionRegions p k image S 69241 1))
    result.exit = .success ∧ result.cycles = 6 * k + 12 ∧
      riscvDimensionOutput p k 69241 1 result.state = fun i => basis i ⟨0, hk0⟩ := by
  have hf : BitVec.ult (word 642116)
      ((((s.getReg .x28).sshiftRight 63) ^^^ s.getReg .x28) - (s.getReg .x28).sshiftRight 63) = true := by
    have hlo : (s.getReg .x28).toInt = basis.det := toInt_of_pack_sign _ _ hh db packs
    cases hq : BitVec.ult (word 642116)
      ((((s.getReg .x28).sshiftRight 63) ^^^ s.getReg .x28) - (s.getReg .x28).sshiftRight 63)
    · have hb := abs_le_of_threshold_false hq
      rw [hlo] at hb
      exact False.elim (large hb)
    · rfl
  obtain ⟨t, run, pct, bt, ot, dt, mt⟩ := columnLate basis S s (dimensionRegions p k image S 69241 1) pc hh hf base out dim mem
  obtain ⟨halted, outputs, cycles⟩ := TraceColumn.run (W := W - 8) basis hk0 hkp hp S (by omega) input t
    pct bt ot dt (inputs_at_column hk0 hkp hp basis S t mt)
  dsimp only
  rw [show W = 8 + (W - 8) by omega, run (W - 8)]
  simp only [TraceColumn.image] at halted outputs cycles
  simp [Execution.charge, halted, outputs, cycles, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  ring

end HermiteSVP.RiscvChallenge
