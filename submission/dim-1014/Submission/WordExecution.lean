import Submission.WordArithmetic
import RiscvCandidate.Execution

/-! Exact bytecode and continuation execution for the LLL word primitives. -/

namespace HermiteSVP.Lll.WordArithmetic

open RiscvZkvm.Rv64 Riscv RiscvCandidate

def mulImage : Image := { code := [0x02b506b3, 0x02b53733], data := [] }
def addImage : Image := { code := [0x00b506b3, 0x00a6b733], data := [] }

private theorem step_add (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (rd rs1 rs2 : Reg)
    (hfetch : fetch image s = some (.base (.ADD rd rs1 rs2))) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.ADD rd rs1 rs2)) regions).charge 1 := by
  rw [execute, hfetch]
  cases regions <;> rfl

private theorem step_sub (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (rd rs1 rs2 : Reg)
    (hfetch : fetch image s = some (.base (.SUB rd rs1 rs2))) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.SUB rd rs1 rs2)) regions).charge 1 := by
  rw [execute, hfetch]
  cases regions <;> rfl

private theorem step_sltu (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (rd rs1 rs2 : Reg)
    (hfetch : fetch image s = some (.base (.SLTU rd rs1 rs2))) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.SLTU rd rs1 rs2)) regions).charge 1 := by
  rw [execute, hfetch]
  cases regions <;> rfl

theorem mulImage_decode :
    mulImage.code.map decodeInstruction =
      [some (.base (.MUL .x13 .x10 .x11)), some (.base (.MULHU .x14 .x10 .x11))] := by
  rfl

theorem addImage_decode :
    addImage.code.map decodeInstruction =
      [some (.base (.ADD .x13 .x10 .x11)), some (.base (.SLTU .x14 .x13 .x10))] := by
  rfl

private theorem step_mul (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions)
    (hfetch : fetch image s = some (.base (.MUL .x13 .x10 .x11))) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.MUL .x13 .x10 .x11)) regions).charge 2 := by
  rw [execute, hfetch]
  cases regions <;> rfl

private theorem step_mulhu (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions)
    (hfetch : fetch image s = some (.base (.MULHU .x14 .x10 .x11))) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s (.MULHU .x14 .x10 .x11)) regions).charge 2 := by
  rw [execute, hfetch]
  cases regions <;> rfl

theorem mulImage_run (s : State) (hpc : s.pc = 4096) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute mulImage (2+fuel) s regions =
      (execute mulImage fuel (runBlock mulBlock s) regions).charge 4 := by
  have h0 : fetch mulImage s = some (.base (.MUL .x13 .x10 .x11)) :=
    fetch_of_code mulImage s 0 _ (by decide) hpc (by rfl)
  let s1 := execInstrBr s (.MUL .x13 .x10 .x11)
  have hpc1 : s1.pc = BitVec.ofNat 64 (4096+4*1) := by
    simp [s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h1 : fetch mulImage s1 = some (.base (.MULHU .x14 .x10 .x11)) :=
    fetch_of_code mulImage s1 1 _ (by decide) hpc1 (by rfl)
  rw [show 2+fuel = (fuel+1)+1 by omega, step_mul _ _ _ _ h0]
  change (execute mulImage (fuel+1) s1 regions).charge 2 = _
  rw [step_mulhu _ _ _ _ h1, charge_add]
  rfl

theorem mulImage_exact (s : State) (hpc : s.pc = 4096)
    (regions : Option MemoryRegions) :
    let result := execute mulImage 2 s regions
    (result.state.getReg .x13).toNat + (result.state.getReg .x14).toNat*radix =
      (s.getReg .x10).toNat*(s.getReg .x11).toNat ∧ result.cycles = 4 := by
  have h := mulImage_run s hpc 0 regions
  simp only [Nat.add_zero] at h
  dsimp
  rw [h]
  change ((runBlock mulBlock s).getReg .x13).toNat +
    ((runBlock mulBlock s).getReg .x14).toNat*radix =
      (s.getReg .x10).toNat*(s.getReg .x11).toNat ∧ 4+0=4
  exact ⟨mulBlock_exact s, rfl⟩

theorem addImage_run (s : State) (hpc : s.pc = 4096) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute addImage (2+fuel) s regions =
      (execute addImage fuel (runBlock addBlock s) regions).charge 2 := by
  have h0 : fetch addImage s = some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code addImage s 0 _ (by decide) hpc (by rfl)
  let s1 := execInstrBr s (.ADD .x13 .x10 .x11)
  have hpc1 : s1.pc = BitVec.ofNat 64 (4096+4*1) := by
    simp [s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h1 : fetch addImage s1 = some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code addImage s1 1 _ (by decide) hpc1 (by rfl)
  rw [show 2+fuel = (fuel+1)+1 by omega, step_add _ _ _ _ _ _ _ h0]
  change (execute addImage (fuel+1) s1 regions).charge 1 = _
  rw [step_sltu _ _ _ _ _ _ _ h1]
  simp only [charge_add]
  rfl


def adcImage : Image := { code := [0xb506b3, 0xa6b733, 0xc687b3, 0xd7b833, 0x1070733], data := [] }


theorem adcImage_run (s : State) (hpc : s.pc = 4096) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute adcImage (5+fuel) s regions =
      (execute adcImage fuel (runBlock adcBlock s) regions).charge 5 := by
  have h0 : fetch adcImage s = some (.base (.ADD .x13 .x10 .x11)) :=
    fetch_of_code adcImage s 0 _ (by decide) hpc (by rfl)
  let s1 := execInstrBr s (.ADD .x13 .x10 .x11)
  have hpc1 : s1.pc = BitVec.ofNat 64 (4096+4*1) := by
    simp [s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h1 : fetch adcImage s1 = some (.base (.SLTU .x14 .x13 .x10)) :=
    fetch_of_code adcImage s1 1 _ (by decide) hpc1 (by rfl)
  let s2 := execInstrBr s1 (.SLTU .x14 .x13 .x10)
  have hpc2 : s2.pc = BitVec.ofNat 64 (4096+4*2) := by
    simp [s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h2 : fetch adcImage s2 = some (.base (.ADD .x15 .x13 .x12)) :=
    fetch_of_code adcImage s2 2 _ (by decide) hpc2 (by rfl)
  let s3 := execInstrBr s2 (.ADD .x15 .x13 .x12)
  have hpc3 : s3.pc = BitVec.ofNat 64 (4096+4*3) := by
    simp [s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h3 : fetch adcImage s3 = some (.base (.SLTU .x16 .x15 .x13)) :=
    fetch_of_code adcImage s3 3 _ (by decide) hpc3 (by rfl)
  let s4 := execInstrBr s3 (.SLTU .x16 .x15 .x13)
  have hpc4 : s4.pc = BitVec.ofNat 64 (4096+4*4) := by
    simp [s4, s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h4 : fetch adcImage s4 = some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code adcImage s4 4 _ (by decide) hpc4 (by rfl)
  rw [show 5+fuel = (fuel+4)+1 by omega, step_add _ _ _ _ _ _ _ h0]
  change (execute adcImage (fuel+4) s1 regions).charge 1 = _
  rw [show fuel+4 = (fuel+3)+1 by omega, step_sltu _ _ _ _ _ _ _ h1]
  change ((execute adcImage (fuel+3) s2 regions).charge 1).charge 1 = _
  rw [show fuel+3 = (fuel+2)+1 by omega, step_add _ _ _ _ _ _ _ h2]
  change (((execute adcImage (fuel+2) s3 regions).charge 1).charge 1).charge 1 = _
  rw [show fuel+2 = (fuel+1)+1 by omega, step_sltu _ _ _ _ _ _ _ h3]
  change ((((execute adcImage (fuel+1) s4 regions).charge 1).charge 1).charge 1).charge 1 = _
  rw [step_add _ _ _ _ _ _ _ h4]
  simp only [charge_add]
  rfl


def sbcImage : Image := { code := [0x40b506b3, 0xb53733, 0x40c687b3, 0xc6b833, 0x1070733], data := [] }


theorem sbcImage_run (s : State) (hpc : s.pc = 4096) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute sbcImage (5+fuel) s regions =
      (execute sbcImage fuel (runBlock sbcBlock s) regions).charge 5 := by
  have h0 : fetch sbcImage s = some (.base (.SUB .x13 .x10 .x11)) :=
    fetch_of_code sbcImage s 0 _ (by decide) hpc (by rfl)
  let s1 := execInstrBr s (.SUB .x13 .x10 .x11)
  have hpc1 : s1.pc = BitVec.ofNat 64 (4096+4*1) := by
    simp [s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h1 : fetch sbcImage s1 = some (.base (.SLTU .x14 .x10 .x11)) :=
    fetch_of_code sbcImage s1 1 _ (by decide) hpc1 (by rfl)
  let s2 := execInstrBr s1 (.SLTU .x14 .x10 .x11)
  have hpc2 : s2.pc = BitVec.ofNat 64 (4096+4*2) := by
    simp [s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h2 : fetch sbcImage s2 = some (.base (.SUB .x15 .x13 .x12)) :=
    fetch_of_code sbcImage s2 2 _ (by decide) hpc2 (by rfl)
  let s3 := execInstrBr s2 (.SUB .x15 .x13 .x12)
  have hpc3 : s3.pc = BitVec.ofNat 64 (4096+4*3) := by
    simp [s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h3 : fetch sbcImage s3 = some (.base (.SLTU .x16 .x13 .x12)) :=
    fetch_of_code sbcImage s3 3 _ (by decide) hpc3 (by rfl)
  let s4 := execInstrBr s3 (.SLTU .x16 .x13 .x12)
  have hpc4 : s4.pc = BitVec.ofNat 64 (4096+4*4) := by
    simp [s4, s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC, hpc]
  have h4 : fetch sbcImage s4 = some (.base (.ADD .x14 .x14 .x16)) :=
    fetch_of_code sbcImage s4 4 _ (by decide) hpc4 (by rfl)
  rw [show 5+fuel = (fuel+4)+1 by omega, step_sub _ _ _ _ _ _ _ h0]
  change (execute sbcImage (fuel+4) s1 regions).charge 1 = _
  rw [show fuel+4 = (fuel+3)+1 by omega, step_sltu _ _ _ _ _ _ _ h1]
  change ((execute sbcImage (fuel+3) s2 regions).charge 1).charge 1 = _
  rw [show fuel+3 = (fuel+2)+1 by omega, step_sub _ _ _ _ _ _ _ h2]
  change (((execute sbcImage (fuel+2) s3 regions).charge 1).charge 1).charge 1 = _
  rw [show fuel+2 = (fuel+1)+1 by omega, step_sltu _ _ _ _ _ _ _ h3]
  change ((((execute sbcImage (fuel+1) s4 regions).charge 1).charge 1).charge 1).charge 1 = _
  rw [step_add _ _ _ _ _ _ _ h4]
  simp only [charge_add]
  rfl


theorem addImage_exact (s : State) (hpc : s.pc = 4096)
    (regions : Option MemoryRegions) :
    let result := execute addImage 2 s regions
    (result.state.getReg .x13).toNat + (result.state.getReg .x14).toNat*radix =
      (s.getReg .x10).toNat+(s.getReg .x11).toNat ∧ result.cycles = 2 := by
  have h := addImage_run s hpc 0 regions
  simp only [Nat.add_zero] at h
  dsimp
  rw [h]
  exact ⟨addBlock_exact s, rfl⟩

theorem adcImage_exact (s : State) (hpc : s.pc = 4096)
    (regions : Option MemoryRegions) :
    let result := execute adcImage 5 s regions
    (result.state.getReg .x15).toNat + (result.state.getReg .x14).toNat*radix =
      (s.getReg .x10).toNat+(s.getReg .x11).toNat+(s.getReg .x12).toNat ∧ result.cycles = 5 := by
  have h := adcImage_run s hpc 0 regions
  simp only [Nat.add_zero] at h
  dsimp
  rw [h]
  exact ⟨adcBlock_exact s, rfl⟩

theorem sbcImage_exact (s : State) (hpc : s.pc = 4096)
    (regions : Option MemoryRegions) :
    let result := execute sbcImage 5 s regions
    (result.state.getReg .x15).toNat+(s.getReg .x11).toNat+(s.getReg .x12).toNat =
      (s.getReg .x10).toNat+(result.state.getReg .x14).toNat*radix ∧ result.cycles = 5 := by
  have h := sbcImage_run s hpc 0 regions
  simp only [Nat.add_zero] at h
  dsimp
  rw [h]
  exact ⟨sbcBlock_exact s, rfl⟩

end HermiteSVP.Lll.WordArithmetic

#print axioms HermiteSVP.Lll.WordArithmetic.mulImage_exact

#print axioms HermiteSVP.Lll.WordArithmetic.adcImage_exact
#print axioms HermiteSVP.Lll.WordArithmetic.sbcImage_exact
