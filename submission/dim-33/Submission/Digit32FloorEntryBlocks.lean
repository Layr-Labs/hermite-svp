import Submission.Digit32FloorEntryBase

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

def headerBlock : List Instr := [.LD .x22 .x18 (-16),.LD .x23 .x19 (-16),.LD .x28 .x18 (-8),.SLTU .x28 .x0 .x28,.SD .x17 .x18 0,.SD .x17 .x19 8,.SD .x17 .x20 16,.SD .x17 .x22 24,.SD .x17 .x23 32,.SD .x17 .x28 40]
def headerState (s : State) : State := runBlock headerBlock s

theorem header_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 0) :
    (headerState s).pc=pcAt start 10 :=
  block_index headerBlock (SignedControl.advances_of_all _ (by rfl)) s start 0 pc

theorem header_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 0) (safe : Safe whole regions headerBlock s) :
    Cps whole regions s (headerState s) 10 :=
  block_cps whole start bounded placed 0 headerBlock (by decide)
    (by intro j hj;change j<10 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions s pc safe

def compareSetupBlock : List Instr := [.SLLI .x4 .x22 3,.ADD .x5 .x18 .x4,.ADD .x6 .x19 .x4,.ADDI .x5 .x5 (-8),.ADDI .x6 .x6 (-8),.ADDI .x7 .x22 0]
def compareSetupState (s : State) : State := runBlock compareSetupBlock s

theorem compareSetup_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 12) :
    (compareSetupState s).pc=pcAt start 18 :=
  block_index compareSetupBlock (SignedControl.advances_of_all _ (by rfl)) s start 12 pc

theorem compareSetup_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 12) (safe : Safe whole regions compareSetupBlock s) :
    Cps whole regions s (compareSetupState s) 6 :=
  block_cps whole start bounded placed 12 compareSetupBlock (by decide)
    (by intro j hj;change j<6 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions s pc safe

def equalBlock : List Instr := [.ADDI .x2 .x0 1]
def equalState (s : State) : State := runBlock equalBlock s

theorem equal_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 26) :
    (equalState s).pc=pcAt start 27 :=
  block_index equalBlock (SignedControl.advances_of_all _ (by rfl)) s start 26 pc

theorem equal_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 26) (safe : Safe whole regions equalBlock s) :
    Cps whole regions s (equalState s) 1 :=
  block_cps whole start bounded placed 26 equalBlock (by decide)
    (by intro j hj;change j<1 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions s pc safe

def smallBlock : List Instr := [.SLLI .x4 .x22 3,.ADD .x5 .x18 .x4,.LD .x2 .x5 (-8),.SLTU .x2 .x0 .x2,.AND .x2 .x2 .x28]
def smallState (s : State) : State := runBlock smallBlock s

theorem small_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 28) :
    (smallState s).pc=pcAt start 33 :=
  block_index smallBlock (SignedControl.advances_of_all _ (by rfl)) s start 28 pc

theorem small_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 28) (safe : Safe whole regions smallBlock s) :
    Cps whole regions s (smallState s) 5 :=
  block_cps whole start bounded placed 28 smallBlock (by decide)
    (by intro j hj;change j<5 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions s pc safe

def directBlock : List Instr := [.SD .x20 .x2 0,.ADDI .x31 .x0 1,.ADDI .x19 .x20 0]
def directState (s : State) : State := runBlock directBlock s

theorem direct_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 33) :
    (directState s).pc=pcAt start 36 :=
  block_index directBlock (SignedControl.advances_of_all _ (by rfl)) s start 33 pc

theorem direct_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 33) (safe : Safe whole regions directBlock s) :
    Cps whole regions s (directState s) 3 :=
  block_cps whole start bounded placed 33 directBlock (by decide)
    (by intro j hj;change j<3 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions s pc safe

def normalizeBlock : List Instr := [.ADDI .x24 .x17 128,.SD .x17 .x24 64,.ADDI .x25 .x0 337,.SLLI .x25 .x25 12,.ADD .x25 .x25 .x17,.ADDI .x25 .x25 (1544),.SD .x17 .x25 72,.ADDI .x26 .x0 675,.SLLI .x26 .x26 12,.ADD .x26 .x26 .x17,.ADDI .x26 .x26 (-1144),.SD .x17 .x26 80,.SLLI .x4 .x23 3,.ADD .x5 .x19 .x4,.LD .x3 .x5 (-8),.ADDI .x4 .x0 1,.SLLI .x4 .x4 31,.ADDI .x10 .x0 0]
def normalizeState (s : State) : State := runBlock normalizeBlock s

theorem normalize_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 37) :
    (normalizeState s).pc=pcAt start 55 :=
  block_index normalizeBlock (SignedControl.advances_of_all _ (by rfl)) s start 37 pc

theorem normalize_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 37) (safe : Safe whole regions normalizeBlock s) :
    Cps whole regions s (normalizeState s) 18 :=
  block_cps whole start bounded placed 37 normalizeBlock (by decide)
    (by intro j hj;change j<18 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions s pc safe

def readyBlock : List Instr := [.SD .x17 .x10 48,.ADDI .x11 .x0 0,.ADDI .x20 .x24 0,.ADDI .x21 .x22 0]
def readyState (s : State) : State := runBlock readyBlock s

theorem ready_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 59) :
    (readyState s).pc=pcAt start 63 :=
  block_index readyBlock (SignedControl.advances_of_all _ (by rfl)) s start 59 pc

theorem ready_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 59) (safe : Safe whole regions readyBlock s) :
    Cps whole regions s (readyState s) 4 :=
  block_cps whole start bounded placed 59 readyBlock (by decide)
    (by intro j hj;change j<4 at hj;interval_cases j <;> rfl)
    (SignedControl.advances_of_all _ (by rfl)) rfl regions s pc safe

def lengthLess (s : State) : State := execInstrBr s (.BLTU .x22 .x23 72)
def lengthGreater (s : State) : State := execInstrBr s (.BLTU .x23 .x22 104)
def equalJump (s : State) : State := jump (equalState s) 24
def directJump (s : State) : State := jump (directState s) 808

theorem lengthLess_data (s : State) : MachineData.DataEq (lengthLess s) s := bltu_data s _ _ _
theorem lengthGreater_data (s : State) : MachineData.DataEq (lengthGreater s) s := bltu_data s _ _ _

theorem equalJump_memory (s : State) : (equalJump s).mem=s.mem := jump_memory (equalState s) _
theorem equalJump_register (s : State) (r : Reg) (apart : r≠.x2) : (equalJump s).getReg r=s.getReg r := by
  rw [equalJump,jump_register]
  cases r <;> simp_all [equalState,equalBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
theorem equalJump_one (s : State) : (equalJump s).getReg .x2=1 := by
  rw [equalJump,jump_register]
  rfl

theorem equalJump_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 26) :
    (equalJump s).pc=pcAt start 33 := by
  change (equalState s).pc+signExtend21 24=_
  rw [equal_pc s start pc]
  exact pcAt_add start 27 6

theorem equalJump_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 26) : Cps whole regions s (equalJump s) 2 := by
  have allowed := FixedMemorySafety.pure_ok whole regions s (.ADDI .x2 .x0 1) rfl
  have prepared := equal_cps whole start bounded placed regions s pc ⟨allowed.1,allowed.2,True.intro⟩
  have jumped := instruction_cps whole start bounded placed 27 (by decide) (.JAL .x0 24) rfl rfl
    regions (equalState s) (equal_pc s start pc) (by cases regions <;> rfl) (by rfl)
  exact prepared.trans jumped

theorem directJump_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 33) :
    (directJump s).pc=pcAt start 238 := by
  change (directState s).pc+signExtend21 808=_
  rw [direct_pc s start pc]
  exact pcAt_add start 36 202

theorem directJump_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 33) (safe : Safe whole regions directBlock s) :
    Cps whole regions s (directJump s) 4 := by
  have prepared := direct_cps whole start bounded placed regions s pc safe
  have jumped := instruction_cps whole start bounded placed 36 (by decide) (.JAL .x0 808) rfl rfl
    regions (directState s) (direct_pc s start pc) (by cases regions <;> rfl) (by rfl)
  exact prepared.trans jumped

end HermiteSVP.Lll.Digit32FloorEntry
