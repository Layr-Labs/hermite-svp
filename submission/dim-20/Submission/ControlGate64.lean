import Submission.ControlLoop64Execution

/-! The literal assembler's two-word long conditional jump. A satisfied short
condition skips the JAL; otherwise the JAL transfers to the distant target. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.ControlGate64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64

inductive Condition where
  | equal | different | less
  deriving DecidableEq

def Condition.instruction (condition : Condition) (left right : Reg) : Instr := match condition with
  | .equal => .BEQ left right 8
  | .different => .BNE left right 8
  | .less => .BLTU left right 8

def Condition.test (condition : Condition) (left right : Reg) (s : State) : Bool := match condition with
  | .equal => s.getReg left == s.getReg right
  | .different => !(s.getReg left == s.getReg right)
  | .less => (s.getReg left).ult (s.getReg right)

def branch (condition : Condition) (left right : Reg) (s : State) : State :=
  execInstrBr s (condition.instruction left right)
def state (condition : Condition) (left right : Reg) (offset : BitVec 21) (s : State) : State :=
  if condition.test left right s then branch condition left right s
  else Digit32FloorEntry.jump (branch condition left right s) offset
def cost (condition : Condition) (left right : Reg) (s : State) : Nat :=
  if condition.test left right s then 1 else 2

structure Code (whole : Image) (start target : Nat) (condition : Condition) (left right : Reg)
    (offset : BitVec 21) : Prop where
  small : start+2<2^40
  branch : (whole.code[start]?).bind decodeInstruction=some (.base (condition.instruction left right))
  jump : (whole.code[start+1]?).bind decodeInstruction=some (.base (.JAL .x0 offset))
  target : pcAt (start+1)+signExtend21 offset=pcAt target

theorem branch_memory (condition : Condition) (left right : Reg) (s : State) :
    (branch condition left right s).mem=s.mem := by
  cases condition <;> simp only [branch,Condition.instruction,execInstrBr] <;> split <;> rfl

theorem branch_register (condition : Condition) (left right : Reg) (s : State) (r : Reg) :
    (branch condition left right s).getReg r=s.getReg r := by
  cases condition <;> simp only [branch,Condition.instruction,execInstrBr] <;> split <;> rfl

theorem branch_pc (condition : Condition) (left right : Reg) (s : State) :
    (branch condition left right s).pc=if condition.test left right s then s.pc+8 else s.pc+4 := by
  cases condition <;> simp [branch,Condition.instruction,Condition.test,execInstrBr,MachineState.setPC] <;> split <;> simp_all [signExtend13]

theorem state_memory (condition : Condition) (left right : Reg) (offset : BitVec 21) (s : State) :
    (state condition left right offset s).mem=s.mem := by
  unfold state
  split
  · exact branch_memory condition left right s
  · exact (Digit32FloorEntry.jump_memory _ _).trans (branch_memory condition left right s)

theorem state_register (condition : Condition) (left right : Reg) (offset : BitVec 21) (s : State) (r : Reg) :
    (state condition left right offset s).getReg r=s.getReg r := by
  unfold state
  split
  · exact branch_register condition left right s r
  · exact (Digit32FloorEntry.jump_register _ _ r).trans (branch_register condition left right s r)

theorem state_pc {whole : Image} {start target : Nat} {condition : Condition} {left right : Reg}
    {offset : BitVec 21} (code : Code whole start target condition left right offset)
    (s : State) (pc : s.pc=pcAt start) :
    (state condition left right offset s).pc=pcAt (if condition.test left right s then start+2 else target) := by
  by_cases take : condition.test left right s=true
  · simp only [state,take,ite_true]
    rw [branch_pc,ite_eq_left take,pc]
    exact pc_add start 2
  · simp only [state,take,Bool.false_eq_true,ite_false]
    change (branch condition left right s).pc+signExtend21 offset=_
    rw [branch_pc,ite_eq_right take,pc,show pcAt start+4=pcAt (start+1) from pc_add start 1,code.target]

theorem branch_at {whole : Image} {regions : Option MemoryRegions} {start target : Nat}
    {condition : Condition} {left right : Reg} {offset : BitVec 21}
    (code : Code whole start target condition left right offset) (s : State) (pc : s.pc=pcAt start) :
    Cps whole regions s (branch condition left right s) 1 1 := by
  apply instruction_at whole regions start (by have := code.small;omega)
    (condition.instruction left right) code.branch
  · cases condition <;> rfl
  · exact pc
  · cases condition <;> cases regions <;> rfl
  · cases condition <;> rfl

theorem run_at {whole : Image} {regions : Option MemoryRegions} {start target : Nat}
    {condition : Condition} {left right : Reg} {offset : BitVec 21}
    (code : Code whole start target condition left right offset) (s : State) (pc : s.pc=pcAt start) :
    Cps whole regions s (state condition left right offset s)
      (cost condition left right s) (cost condition left right s) := by
  have first := branch_at (regions:=regions) code s pc
  by_cases take : condition.test left right s=true
  · simpa only [state,cost,take,ite_true] using first
  · have nextPC : (branch condition left right s).pc=pcAt (start+1) := by
      rw [branch_pc,if_neg take,pc]
      exact pc_add start 1
    have second := instruction_at whole regions (start+1) (by have := code.small;omega)
      (.JAL .x0 offset) code.jump rfl (branch condition left right s) nextPC
      (by cases regions <;> rfl) (by rfl)
    simpa only [state,cost,take,Bool.false_eq_true,ite_false,Digit32FloorEntry.jump,Nat.reduceAdd] using first.trans second

end HermiteSVP.Lll.ControlGate64
