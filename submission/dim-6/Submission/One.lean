import Submission.TraceTail

namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 1000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option maxHeartbeats 2000000

private abbrev word1 (n : Nat) := BitVec.ofNat 64 n

private theorem dispatchOnePrefix {p : Nat} (hp0 : 0 < p) (hp : p ≤ 6)
    (basis : Basis 1) (S : Nat) :
    let s := riscvDimensionInitial p image basis S 69241 1
    ∃ t, GuardedRuns (dimensionRegions p 1 image S 69241 1) image s t 9 9 ∧
      t.pc = 0x17a0 ∧ t.getReg .x10 = word1 DIMENSION_INPUT_BASE ∧
      t.getReg .x11 = word1 (riscvDimensionOutputBase p 1) ∧
      t.getReg .x12 = word1 1 ∧ t.mem = s.mem := by
  let s := riscvDimensionInitial p image basis S 69241 1
  have pc : s.pc = 0x1000 := by rfl
  have base : s.getReg .x10 = word1 DIMENSION_INPUT_BASE := by rfl
  have out : s.getReg .x11 = word1 (riscvDimensionOutputBase p 1) := by rfl
  have dim : s.getReg .x12 = word1 1 := by rfl
  let a := execInstrBr s (.ADDI .x5 .x0 5)
  have pca : a.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  let b := execInstrBr a (.BEQ .x12 .x5 684)
  have pcb : b.pc = 0x1008 := by simp [b, execInstrBr, pca, dim, word1]; rfl
  let c := execInstrBr b (.ADDI .x5 .x0 4)
  have pcc : c.pc = 0x100c := by change b.pc + 4 = _; rw [pcb]; rfl
  let d := execInstrBr c (.BEQ .x12 .x5 160)
  have pcd : d.pc = 0x1010 := by simp [d, execInstrBr, pcc]; rfl
  let e := execInstrBr d (.ADDI .x5 .x0 3)
  have pce : e.pc = 0x1014 := by change d.pc + 4 = _; rw [pcd]; rfl
  let f := execInstrBr e (.BEQ .x12 .x5 52)
  have pcf : f.pc = 0x1018 := by simp [f, execInstrBr, pce]; rfl
  let g := execInstrBr f (.ADDI .x5 .x0 2)
  have pcg : g.pc = 0x101c := by change f.pc + 4 = _; rw [pcf]; rfl
  let h := execInstrBr g (.BEQ .x12 .x5 8)
  have pch : h.pc = 0x1020 := by simp [h, execInstrBr, pcg]; rfl
  let i := execInstrBr h (.JAL .x0 1920)
  have pci : i.pc = 0x17a0 := by change h.pc + signExtend21 1920 = _; rw [pch]; rfl
  have ra : GuardedRuns (dimensionRegions p 1 image S 69241 1) image s a 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x5 .x0 5)) (by decide) pc rfl) rfl rfl
  have rb : GuardedRuns (dimensionRegions p 1 image S 69241 1) image a b 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a 1 (.base (.BEQ .x12 .x5 684)) (by decide) pca rfl) rfl rfl
  have rc : GuardedRuns (dimensionRegions p 1 image S 69241 1) image b c 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b 2 (.base (.ADDI .x5 .x0 4)) (by decide) pcb rfl) rfl rfl
  have rd : GuardedRuns (dimensionRegions p 1 image S 69241 1) image c d 1 1 := GuardedRuns.ordinary
    (fetch_of_code image c 3 (.base (.BEQ .x12 .x5 160)) (by decide) pcc rfl) rfl rfl
  have re : GuardedRuns (dimensionRegions p 1 image S 69241 1) image d e 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d 4 (.base (.ADDI .x5 .x0 3)) (by decide) pcd rfl) rfl rfl
  have rf : GuardedRuns (dimensionRegions p 1 image S 69241 1) image e f 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e 5 (.base (.BEQ .x12 .x5 52)) (by decide) pce rfl) rfl rfl
  have rg : GuardedRuns (dimensionRegions p 1 image S 69241 1) image f g 1 1 := GuardedRuns.ordinary
    (fetch_of_code image f 6 (.base (.ADDI .x5 .x0 2)) (by decide) pcf rfl) rfl rfl
  have rh : GuardedRuns (dimensionRegions p 1 image S 69241 1) image g h 1 1 := GuardedRuns.ordinary
    (fetch_of_code image g 7 (.base (.BEQ .x12 .x5 8)) (by decide) pcg rfl) rfl rfl
  have ri : GuardedRuns (dimensionRegions p 1 image S 69241 1) image h i 1 1 := GuardedRuns.ordinary
    (fetch_of_code image h 8 (.base (.JAL .x0 1920)) (by decide) pch rfl) rfl rfl
  have runs := ((((((((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re).thenDo rf).thenDo rg).thenDo rh).thenDo ri)
  exact ⟨i, runs, pci, base, out, dim, by rfl⟩


/-- The three new dispatch instructions shared with dimension six. -/
private theorem dispatchOneSuffix {p : Nat} (hp0 : 0 < p) (hp : p ≤ 6)
    (basis : Basis 1) (S : Nat) (s : State)
    (pc : s.pc = 0x17a0) (base : s.getReg .x10 = word1 DIMENSION_INPUT_BASE)
    (out : s.getReg .x11 = word1 (riscvDimensionOutputBase p 1))
    (dim : s.getReg .x12 = word1 1)
    (mem : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem) :
    ∃ t, GuardedRuns (dimensionRegions p 1 image S 69241 1) image s t 3 3 ∧
      t.pc = 0x1778 ∧ t.getReg .x10 = word1 DIMENSION_INPUT_BASE ∧
      t.getReg .x11 = word1 (riscvDimensionOutputBase p 1) ∧
      t.getReg .x12 = word1 1 ∧
      t.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
  let j := execInstrBr s (.ADDI .x5 .x0 6)
  have pcj : j.pc = 0x17a4 := by change s.pc + 4 = _; rw [pc]; rfl
  have h5 : j.getReg .x5 = word1 6 := by rfl
  have h12 : j.getReg .x12 = word1 1 := by change s.getReg .x12 = _; exact dim
  let k := execInstrBr j (.BEQ .x12 .x5 8)
  have pck : k.pc = 0x17a8 := by simp [k, execInstrBr, pcj, h12, h5, word1]; rfl
  let l := execInstrBr k (.JAL .x0 (-48))
  have pcl : l.pc = 0x1778 := by change k.pc + signExtend21 (-48) = _; rw [pck]; rfl
  have rj : GuardedRuns (dimensionRegions p 1 image S 69241 1) image s j 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 488 (.base (.ADDI .x5 .x0 6)) (by decide) pc rfl) rfl rfl
  have rk : GuardedRuns (dimensionRegions p 1 image S 69241 1) image j k 1 1 := GuardedRuns.ordinary
    (fetch_of_code image j 489 (.base (.BEQ .x12 .x5 8)) (by decide) pcj rfl) rfl rfl
  have rl : GuardedRuns (dimensionRegions p 1 image S 69241 1) image k l 1 1 := GuardedRuns.ordinary
    (fetch_of_code image k 490 (.base (.JAL .x0 (-48))) (by decide) pck rfl) rfl rfl
  have bj : j.getReg .x10 = word1 DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact base
  have oj : j.getReg .x11 = word1 (riscvDimensionOutputBase p 1) := by change s.getReg .x11 = _; exact out
  have dj : j.getReg .x12 = word1 1 := by change s.getReg .x12 = _; exact dim
  have bk : k.getReg .x10 = word1 DIMENSION_INPUT_BASE := by dsimp [k, execInstrBr]; split <;> simp [bj]
  have ok : k.getReg .x11 = word1 (riscvDimensionOutputBase p 1) := by dsimp [k, execInstrBr]; split <;> simp [oj]
  have dk : k.getReg .x12 = word1 1 := by dsimp [k, execInstrBr]; split <;> simp [dj]
  have bl : l.getReg .x10 = word1 DIMENSION_INPUT_BASE := by simp [l, execInstrBr, bk, MachineState.getReg_setReg_ne]
  have ol : l.getReg .x11 = word1 (riscvDimensionOutputBase p 1) := by simp [l, execInstrBr, ok, MachineState.getReg_setReg_ne]
  have dl : l.getReg .x12 = word1 1 := by simp [l, execInstrBr, dk, MachineState.getReg_setReg_ne]
  have mk : k.mem = j.mem := by dsimp [k, execInstrBr]; split <;> rfl
  have mj : j.mem = s.mem := by rfl
  have mlk : l.mem = k.mem := by
    simp [l, execInstrBr, MachineState.setReg, MachineState.setPC]
  have ml : l.mem = s.mem := mlk.trans (mk.trans mj)
  refine ⟨l, (rj.thenDo rk).thenDo rl, pcl, bl, ol, dl, ?_⟩
  exact ml.trans mem

/-- Complete dimension-one execution. -/
theorem executeOne {p W : Nat} (hp0 : 0 < p) (hp : p ≤ 6)
    (basis : Basis 1) (input : RiscvDimensionInput p basis)
    (S : Nat) (enough : 22 ≤ W) :
    let result := execute image W (riscvDimensionInitial p image basis S 69241 1)
      (some (dimensionRegions p 1 image S 69241 1))
    result.exit = .success ∧ result.cycles = 22 ∧
      riscvDimensionOutput p 1 69241 1 result.state = fun i => basis i ⟨0, by decide⟩ := by
  let initial := riscvDimensionInitial p image basis S 69241 1
  obtain ⟨middle, run0, pcm, bm, om, dm, mm⟩ := dispatchOnePrefix hp0 hp basis S
  obtain ⟨t, run1, pct, bt, ot, dt, mt⟩ := dispatchOneSuffix hp0 hp basis S middle pcm bm om dm mm
  obtain ⟨halted, outputs, cycles⟩ := TraceColumn.run (W := W - 12) basis (by decide) hp0 hp S (by omega) input t
    pct bt ot dt (inputs_at_column (by decide) hp0 hp basis S t mt)
  dsimp only
  rw [show W = (9 + 3) + (W - 12) by omega, (run0.thenDo run1) (W - 12)]
  simp only [TraceColumn.image] at halted outputs cycles
  simp only [Execution.charge, halted, outputs, cycles, and_self, and_true]

end HermiteSVP.RiscvChallenge
