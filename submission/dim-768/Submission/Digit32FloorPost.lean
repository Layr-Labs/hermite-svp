import Submission.Digit32FloorOr
import Submission.Digit32FloorZero
import Submission.Digit32TrimCell

namespace HermiteSVP.Lll.Digit32Floor.Post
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

def orSetupBlock : List Instr := [.LD .x18 .x17 64,.LD .x21 .x17 32,.ADDI .x12 .x0 0]
def orSetup (s : State) : State := runBlock orSetupBlock s
theorem orSetup_pc (s : State) : (orSetup s).pc=s.pc+12 :=
  block_pc orSetupBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem orSetup_register (s : State) (r : Reg) (apart : r∉[.x12,.x18,.x21]) :
    (orSetup s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem orSetup_memory (s : State) : (orSetup s).mem=s.mem := rfl
theorem orSetup_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (read64 : Read whole regions (s.getReg .x17+64))
    (read32 : Read whole regions (s.getReg .x17+32))
    : Safe whole regions orSetupBlock s := by
  have p0 : s.getReg .x17=s.getReg .x17 := rfl
  have h0 := load_ok whole regions s .x18 .x17 64 (by rw [p0];simpa [signExtend12] using read64)
  let s1 := execInstrBr s (.LD .x18 .x17 64)
  have p1 : s1.getReg .x17=s.getReg .x17 := rfl
  have h1 := load_ok whole regions s1 .x21 .x17 32 (by rw [p1];simpa [signExtend12] using read32)
  let s2 := execInstrBr s1 (.LD .x21 .x17 32)
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADDI .x12 .x0 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,True.intro⟩
theorem orSetup_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe whole regions orSetupBlock s) :
    execute whole (3+fuel) s regions=(execute whole fuel (orSetup s) regions).charge 3 := by
  apply block_at orSetupBlock (SignedControl.advances_of_all _ (by rfl)) whole (offset+205) (by change offset+205+3<2^40;omega)
  · intro j hj;change j<3 at hj;rw [Nat.add_assoc,placed (205+j) (by omega)];interval_cases j <;> rfl
  · exact pc
  · exact safe

def incrementSetupBlock : List Instr := [.LD .x28 .x17 40,.SLTU .x11 .x0 .x12,.AND .x11 .x11 .x28,.LD .x18 .x17 80,.LD .x20 .x17 16,.LD .x21 .x17 88,.ADDI .x31 .x21 0,.ADDI .x19 .x20 0]
def incrementSetup (s : State) : State := runBlock incrementSetupBlock s
theorem incrementSetup_pc (s : State) : (incrementSetup s).pc=s.pc+32 :=
  block_pc incrementSetupBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem incrementSetup_register (s : State) (r : Reg) (apart : r∉[.x11,.x18,.x19,.x20,.x21,.x28,.x31]) :
    (incrementSetup s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem incrementSetup_memory (s : State) : (incrementSetup s).mem=s.mem := rfl
theorem incrementSetup_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (read40 : Read whole regions (s.getReg .x17+40))
    (read80 : Read whole regions (s.getReg .x17+80))
    (read16 : Read whole regions (s.getReg .x17+16))
    (read88 : Read whole regions (s.getReg .x17+88))
    : Safe whole regions incrementSetupBlock s := by
  have p0 : s.getReg .x17=s.getReg .x17 := rfl
  have h0 := load_ok whole regions s .x28 .x17 40 (by rw [p0];simpa [signExtend12] using read40)
  let s1 := execInstrBr s (.LD .x28 .x17 40)
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.SLTU .x11 .x0 .x12) rfl
  let s2 := execInstrBr s1 (.SLTU .x11 .x0 .x12)
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.AND .x11 .x11 .x28) rfl
  let s3 := execInstrBr s2 (.AND .x11 .x11 .x28)
  have p3 : s3.getReg .x17=s.getReg .x17 := rfl
  have h3 := load_ok whole regions s3 .x18 .x17 80 (by rw [p3];simpa [signExtend12] using read80)
  let s4 := execInstrBr s3 (.LD .x18 .x17 80)
  have p4 : s4.getReg .x17=s.getReg .x17 := rfl
  have h4 := load_ok whole regions s4 .x20 .x17 16 (by rw [p4];simpa [signExtend12] using read16)
  let s5 := execInstrBr s4 (.LD .x20 .x17 16)
  have p5 : s5.getReg .x17=s.getReg .x17 := rfl
  have h5 := load_ok whole regions s5 .x21 .x17 88 (by rw [p5];simpa [signExtend12] using read88)
  let s6 := execInstrBr s5 (.LD .x21 .x17 88)
  have h6 := FixedMemorySafety.pure_ok whole regions s6 (.ADDI .x31 .x21 0) rfl
  let s7 := execInstrBr s6 (.ADDI .x31 .x21 0)
  have h7 := FixedMemorySafety.pure_ok whole regions s7 (.ADDI .x19 .x20 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,True.intro⟩
theorem incrementSetup_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+213))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe whole regions incrementSetupBlock s) :
    execute whole (8+fuel) s regions=(execute whole fuel (incrementSetup s) regions).charge 8 := by
  apply block_at incrementSetupBlock (SignedControl.advances_of_all _ (by rfl)) whole (offset+213) (by change offset+213+8<2^40;omega)
  · intro j hj;change j<8 at hj;rw [Nat.add_assoc,placed (213+j) (by omega)];interval_cases j <;> rfl
  · exact pc
  · exact safe

def restoreBlock : List Instr := [.LD .x19 .x17 16]
def restore (s : State) : State := runBlock restoreBlock s
theorem restore_pc (s : State) : (restore s).pc=s.pc+4 :=
  block_pc restoreBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem restore_register (s : State) (r : Reg) (apart : r∉[.x19]) :
    (restore s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem restore_memory (s : State) : (restore s).mem=s.mem := rfl
theorem restore_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (read16 : Read whole regions (s.getReg .x17+16))
    : Safe whole regions restoreBlock s := by
  have p0 : s.getReg .x17=s.getReg .x17 := rfl
  have h0 := load_ok whole regions s .x19 .x17 16 (by rw [p0];simpa [signExtend12] using read16)
  exact ⟨h0.1,h0.2,True.intro⟩
theorem restore_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+232))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe whole regions restoreBlock s) :
    execute whole (1+fuel) s regions=(execute whole fuel (restore s) regions).charge 1 := by
  apply block_at restoreBlock (SignedControl.advances_of_all _ (by rfl)) whole (offset+232) (by change offset+232+1<2^40;omega)
  · intro j hj;change j<1 at hj;rw [Nat.add_assoc,placed (232+j) (by omega)];interval_cases j <;> rfl
  · exact pc
  · exact safe

def appendBlock : List Instr := [.SD .x20 .x11 0,.ADDI .x31 .x31 1,.ADDI .x20 .x20 8]
def append (s : State) : State := runBlock appendBlock s
theorem append_pc (s : State) : (append s).pc=s.pc+12 :=
  block_pc appendBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem append_register (s : State) (r : Reg) (apart : r∉[.x20,.x31]) :
    (append s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem append_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (writeOut : Write whole regions (s.getReg .x20))
    : Safe whole regions appendBlock s := by
  have h0 := store_ok whole regions s .x20 .x11 0 (by simpa [signExtend12] using writeOut)
  let s1 := execInstrBr s (.SD .x20 .x11 0)
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x31 .x31 1) rfl
  let s2 := execInstrBr s1 (.ADDI .x31 .x31 1)
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADDI .x20 .x20 8) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,True.intro⟩
theorem append_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+234))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe whole regions appendBlock s) :
    execute whole (3+fuel) s regions=(execute whole fuel (append s) regions).charge 3 := by
  apply block_at appendBlock (SignedControl.advances_of_all _ (by rfl)) whole (offset+234) (by change offset+234+3<2^40;omega)
  · intro j hj;change j<3 at hj;rw [Nat.add_assoc,placed (234+j) (by omega)];interval_cases j <;> rfl
  · exact pc
  · exact safe

def prepareBlock : List Instr := [.ADDI .x20 .x20 (-8)]
def prepare (s : State) : State := runBlock prepareBlock s
theorem prepare_pc (s : State) : (prepare s).pc=s.pc+4 :=
  block_pc prepareBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem prepare_register (s : State) (r : Reg) (apart : r∉[.x20]) :
    (prepare s).getReg r=s.getReg r := by
  cases r <;> simp at apart <;> rfl
theorem prepare_memory (s : State) : (prepare s).mem=s.mem := rfl
theorem prepare_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    : Safe whole regions prepareBlock s := by
  have h0 := FixedMemorySafety.pure_ok whole regions s (.ADDI .x20 .x20 (-8)) rfl
  exact ⟨h0.1,h0.2,True.intro⟩
theorem prepare_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+237))) (fuel : Nat)
    (regions : Option MemoryRegions) (safe : Safe whole regions prepareBlock s) :
    execute whole (1+fuel) s regions=(execute whole fuel (prepare s) regions).charge 1 := by
  apply block_at prepareBlock (SignedControl.advances_of_all _ (by rfl)) whole (offset+237) (by change offset+237+1<2^40;omega)
  · intro j hj;change j<1 at hj;rw [Nat.add_assoc,placed (237+j) (by omega)];interval_cases j <;> rfl
  · exact pc
  · exact safe

theorem orSetup_fields (s : State) :
    (orSetup s).getReg .x18=s.getMem (s.getReg .x17+64) ∧
    (orSetup s).getReg .x21=s.getMem (s.getReg .x17+32) ∧
    (orSetup s).getReg .x12=0 := by
  simp [orSetup,orSetupBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.getMem,MachineState.setPC,signExtend12]

def classified (w : Word) : Word := if (0 : Word).ult w then 1 else 0

theorem classify (w : Word) : classified w=bitWord (w != 0) := by
  by_cases zero : w=0
  · subst w;rfl
  · have positive : (0 : Word).ult w=true := by
      have nonzero : w.toNat≠0 := by intro h;exact zero (BitVec.eq_of_toNat_eq h)
      change decide (0<w.toNat)=true
      simp only [decide_eq_true_eq];omega
    have flag : (w != 0)=true := bne_iff_ne.mpr zero
    rw [classified,positive,flag];rfl

theorem incrementSetup_fields (s : State) :
    (incrementSetup s).getReg .x28=s.getMem (s.getReg .x17+40) ∧
    (incrementSetup s).getReg .x11=classified (s.getReg .x12) &&& s.getMem (s.getReg .x17+40) ∧
    (incrementSetup s).getReg .x18=s.getMem (s.getReg .x17+80) ∧
    (incrementSetup s).getReg .x20=s.getMem (s.getReg .x17+16) ∧
    (incrementSetup s).getReg .x21=s.getMem (s.getReg .x17+88) ∧
    (incrementSetup s).getReg .x31=s.getMem (s.getReg .x17+88) ∧
    (incrementSetup s).getReg .x19=s.getMem (s.getReg .x17+16) := by
  simp [incrementSetup,incrementSetupBlock,runBlock,classified,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.getMem,MachineState.setPC,signExtend12]
  rfl

theorem restore_pointer (s : State) : (restore s).getReg .x19=s.getMem (s.getReg .x17+16) := by
  simp [restore,restoreBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.getMem,MachineState.setPC,signExtend12]

theorem append_memory (s : State) : (append s).mem=(s.setMem (s.getReg .x20) (s.getReg .x11)).mem := by
  simp [append,appendBlock,runBlock,execInstrBr,MachineState.setMem,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

theorem append_fields (s : State) :
    (append s).getReg .x31=s.getReg .x31+1 ∧ (append s).getReg .x20=s.getReg .x20+8 := by
  simp [append,appendBlock,runBlock,execInstrBr,MachineState.setMem,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

theorem prepare_pointer (s : State) : (prepare s).getReg .x20=s.getReg .x20-8 := by
  change s.getReg .x20+signExtend12 (-8)=s.getReg .x20-8
  rw [BitVec.sub_eq_add_neg];rfl

end HermiteSVP.Lll.Digit32Floor.Post
