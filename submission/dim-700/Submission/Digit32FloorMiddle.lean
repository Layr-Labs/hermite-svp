import Submission.Digit32FloorShift
import Submission.Digit32FloorOr
import Submission.Digit32FloorZero
import Submission.Digit32TrimCell

namespace HermiteSVP.Lll.Digit32Floor.Middle
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory LimbArithmetic
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def Read (whole : Image) (regions : Option MemoryRegions) (address : Word) : Prop :=
  MemoryCopy.allows regions whole address false=true ∧ accessValid address 8=true

def Write (whole : Image) (regions : Option MemoryRegions) (address : Word) : Prop :=
  MemoryCopy.allows regions whole address true=true ∧ accessValid address 8=true

private theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (rd rs : Reg) (offset : BitVec 12) (access : Read whole regions (s.getReg rs+signExtend12 offset)) :
    instructionMemoryAllowed regions whole s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact access.1
  · change (if accessValid _ 8 then some _ else none)=_
    rw [access.2];rfl

private theorem store_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (rs rt : Reg) (offset : BitVec 12) (access : Write whole regions (s.getReg rs+signExtend12 offset)) :
    instructionMemoryAllowed regions whole s (.base (.SD rs rt offset))=true ∧
    ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
  constructor
  · cases regions <;> exact access.1
  · change (if accessValid _ 8 then some _ else none)=_
    rw [access.2];rfl

def afterUBlock : List Instr := [.SD .x20 .x11 0,.LD .x18 .x17 8,.ADDI .x20 .x25 0,.ADDI .x21 .x23 0,.ADDI .x11 .x0 0]
def afterU (s : State) : State := runBlock afterUBlock s
theorem afterU_pc (s : State) : (afterU s).pc=s.pc+20 :=
  block_pc afterUBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem afterU_register (s : State) (r : Reg) (apart : r∉[.x11,.x18,.x20,.x21]) :
    (afterU s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem afterU_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (out : Write whole regions (s.getReg .x20)) (input : Read whole regions (s.getReg .x17+8))
    : Safe whole regions afterUBlock s := by
  have h0 := store_ok whole regions s .x20 .x11 0 (by simpa [signExtend12] using out)
  let s1 := execInstrBr s (.SD .x20 .x11 0)
  have p1 : s1.getReg .x17=s.getReg .x17 := rfl
  have h1 := load_ok whole regions s1 .x18 .x17 8 (by rw [p1];simpa [signExtend12] using input)
  let s2 := execInstrBr s1 (.LD .x18 .x17 8)
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADDI .x20 .x25 0) rfl
  let s3 := execInstrBr s2 (.ADDI .x20 .x25 0)
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.ADDI .x21 .x23 0) rfl
  let s4 := execInstrBr s3 (.ADDI .x21 .x23 0)
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.ADDI .x11 .x0 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,True.intro⟩
theorem afterU_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+74))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe whole regions afterUBlock s) :
    execute whole (5+fuel) s regions=(execute whole fuel (afterU s) regions).charge 5 := by
  apply block_at afterUBlock (SignedControl.advances_of_all _ (by rfl)) whole (offset+74) (by change offset+74+5<2^40;omega)
  · intro j hj;change j<5 at hj;rw [Nat.add_assoc,placed (74+j) (by omega)];interval_cases j <;> rfl
  · exact pc
  · exact safe

def afterVBlock : List Instr := [.SUB .x31 .x22 .x23,.ADDI .x31 .x31 1,.SD .x17 .x31 88,.ADDI .x21 .x31 0,.ADDI .x20 .x26 0]
def afterV (s : State) : State := runBlock afterVBlock s
theorem afterV_pc (s : State) : (afterV s).pc=s.pc+20 :=
  block_pc afterVBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem afterV_register (s : State) (r : Reg) (apart : r∉[.x20,.x21,.x31]) :
    (afterV s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem afterV_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (save : Write whole regions (s.getReg .x17+88))
    : Safe whole regions afterVBlock s := by
  have h0 := FixedMemorySafety.pure_ok whole regions s (.SUB .x31 .x22 .x23) rfl
  let s1 := execInstrBr s (.SUB .x31 .x22 .x23)
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x31 .x31 1) rfl
  let s2 := execInstrBr s1 (.ADDI .x31 .x31 1)
  have p2 : s2.getReg .x17=s.getReg .x17 := rfl
  have h2 := store_ok whole regions s2 .x17 .x31 88 (by rw [p2];simpa [signExtend12] using save)
  let s3 := execInstrBr s2 (.SD .x17 .x31 88)
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.ADDI .x21 .x31 0) rfl
  let s4 := execInstrBr s3 (.ADDI .x21 .x31 0)
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.ADDI .x20 .x26 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,True.intro⟩
theorem afterV_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+90))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe whole regions afterVBlock s) :
    execute whole (5+fuel) s regions=(execute whole fuel (afterV s) regions).charge 5 := by
  apply block_at afterVBlock (SignedControl.advances_of_all _ (by rfl)) whole (offset+90) (by change offset+90+5<2^40;omega)
  · intro j hj;change j<5 at hj;rw [Nat.add_assoc,placed (90+j) (by omega)];interval_cases j <;> rfl
  · exact pc
  · exact safe

def coreSetupBlock : List Instr := [.ADDI .x18 .x24 0,.ADDI .x19 .x25 0,.ADDI .x20 .x26 0,.ADDI .x21 .x22 0,.ADDI .x22 .x23 0]
def coreSetup (s : State) : State := runBlock coreSetupBlock s
theorem coreSetup_pc (s : State) : (coreSetup s).pc=s.pc+20 :=
  block_pc coreSetupBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem coreSetup_register (s : State) (r : Reg) (apart : r∉[.x18,.x19,.x20,.x21,.x22]) :
    (coreSetup s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem coreSetup_memory (s : State) : (coreSetup s).mem=s.mem := rfl
theorem coreSetup_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    : Safe whole regions coreSetupBlock s := by
  have h0 := FixedMemorySafety.pure_ok whole regions s (.ADDI .x18 .x24 0) rfl
  let s1 := execInstrBr s (.ADDI .x18 .x24 0)
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x19 .x25 0) rfl
  let s2 := execInstrBr s1 (.ADDI .x19 .x25 0)
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADDI .x20 .x26 0) rfl
  let s3 := execInstrBr s2 (.ADDI .x20 .x26 0)
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.ADDI .x21 .x22 0) rfl
  let s4 := execInstrBr s3 (.ADDI .x21 .x22 0)
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.ADDI .x22 .x23 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,True.intro⟩
theorem coreSetup_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+99))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe whole regions coreSetupBlock s) :
    execute whole (5+fuel) s regions=(execute whole fuel (coreSetup s) regions).charge 5 := by
  apply block_at coreSetupBlock (SignedControl.advances_of_all _ (by rfl)) whole (offset+99) (by change offset+99+5<2^40;omega)
  · intro j hj;change j<5 at hj;rw [Nat.add_assoc,placed (99+j) (by omega)];interval_cases j <;> rfl
  · exact pc
  · exact safe

theorem afterU_memory (s : State) : (afterU s).mem=(s.setMem (s.getReg .x20) (s.getReg .x11)).mem := by
  simp [afterU,afterUBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setMem,MachineState.setPC,signExtend12]

theorem afterU_fields (s : State) :
    (afterU s).getReg .x18=(s.setMem (s.getReg .x20) (s.getReg .x11)).getMem (s.getReg .x17+8) ∧
    (afterU s).getReg .x20=s.getReg .x25 ∧ (afterU s).getReg .x21=s.getReg .x23 ∧ (afterU s).getReg .x11=0 := by
  simp [afterU,afterUBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setMem,MachineState.getMem,MachineState.setPC,signExtend12]
  rfl

theorem afterV_memory (s : State) : (afterV s).mem=(s.setMem (s.getReg .x17+88) (s.getReg .x22-s.getReg .x23+1)).mem := by
  simp [afterV,afterVBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setMem,MachineState.setPC,signExtend12]

theorem afterV_fields (s : State) :
    (afterV s).getReg .x21=s.getReg .x22-s.getReg .x23+1 ∧
    (afterV s).getReg .x31=s.getReg .x22-s.getReg .x23+1 ∧ (afterV s).getReg .x20=s.getReg .x26 := by
  simp [afterV,afterVBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setMem,MachineState.setPC,signExtend12]

theorem coreSetup_fields (s : State) :
    (coreSetup s).getReg .x18=s.getReg .x24 ∧ (coreSetup s).getReg .x19=s.getReg .x25 ∧
    (coreSetup s).getReg .x20=s.getReg .x26 ∧ (coreSetup s).getReg .x21=s.getReg .x22 ∧
    (coreSetup s).getReg .x22=s.getReg .x23 := by
  simp [coreSetup,coreSetupBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

end HermiteSVP.Lll.Digit32Floor.Middle
