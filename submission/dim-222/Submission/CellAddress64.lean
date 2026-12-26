import Submission.CellLayout64
import Submission.SignedControl

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace HermiteSVP.Lll.CellAddress64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64

inductive Argument where
  | left | right | destination
  deriving DecidableEq
def Argument.reg : Argument → Reg
  | .left => .x18 | .right => .x19 | .destination => .x20

/-- Three positive eleven-bit chunks avoid any signed-immediate ambiguity. -/
def constantBlock (reg : Reg) (value : Nat) : List Instr :=
  [.ADDI reg .x0 (BitVec.ofNat 12 (value/(if value < 8589934592 then 4194304 else 1073741824))),.SLLI reg reg 11,
   .ADDI reg reg (BitVec.ofNat 12 (value/(if value < 8589934592 then 2048 else 524288)%2048)),.SLLI reg reg (if value < 8589934592 then 11 else 19),
   .ADDI reg reg (BitVec.ofNat 12 (value%2048))]
def strideBlock (kind : Kind) : List Instr :=
  [.ADDI .x31 .x0 (BitVec.ofNat 12 (kind.stride/(if kind.stride < 2097152 then 1024 else 131072))),.SLLI .x31 .x31 (if kind.stride < 2097152 then 10 else 17),
   .ADDI .x31 .x31 (BitVec.ofNat 12 (kind.stride%1024))]
def block (kind : Kind) (arg : Argument) : List Instr :=
  constantBlock arg.reg (kind.base+16) ++ strideBlock kind ++
    [.MUL .x31 .x21 .x31,.ADD .x31 .x29 .x31,.ADD arg.reg arg.reg .x31]
def state (kind : Kind) (arg : Argument) (s : State) : State := runBlock (block kind arg) s

theorem length (kind : Kind) (arg : Argument) : (block kind arg).length=11 := rfl
theorem cycles (kind : Kind) (arg : Argument) :
    ((block kind arg).map (fun i => instructionCycles (.base i))).sum=12 := rfl
theorem pure (kind : Kind) (arg : Argument) : ∀ i∈block kind arg,pureRegister i=true := by
  simp [block,constantBlock,strideBlock,pureRegister]
theorem state_memory (kind : Kind) (arg : Argument) (s : State) : (state kind arg s).mem=s.mem := by
  cases arg <;> rfl
theorem state_register (kind : Kind) (arg : Argument) (s : State) (r : Reg)
    (apart : r≠arg.reg ∧ r≠.x31) : (state kind arg s).getReg r=s.getReg r := by
  cases arg <;> cases r <;> simp [Argument.reg] at apart <;> rfl
theorem state_pc (kind : Kind) (arg : Argument) (s : State) : (state kind arg s).pc=s.pc+44 :=
  StraightExecution.block_pc (block kind arg) (fun i hi => pureRegister_pc i (pure kind arg i hi)) s

private theorem add_left (a b c : Word) : a+(b+c)=b+(a+c) := by
  rw [← BitVec.add_assoc,BitVec.add_comm a b,BitVec.add_assoc]

theorem state_value (kind : Kind) (arg : Argument) (s : State) :
    (state kind arg s).getReg arg.reg=
      s.getReg .x29+BitVec.ofNat 64 (kind.base+16)+s.getReg .x21*BitVec.ofNat 64 kind.stride := by
  cases kind <;> cases arg <;>
    simp [state,block,constantBlock,strideBlock,Argument.reg,Kind.base,Kind.stride,Kind.capacity,
      runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12,
      BitVec.add_assoc,BitVec.add_comm,add_left]

theorem cell_pointer (kind : Kind) (arg : Argument) (s : State) (heap index : Nat)
    (base : s.getReg .x29=BitVec.ofNat 64 heap) (cell : s.getReg .x21=BitVec.ofNat 64 index) :
    (state kind arg s).getReg arg.reg=(Cell.mk kind index).pointer heap := by
  rw [state_value,base,cell,← BitVec.ofNat_mul,← BitVec.ofNat_add,← BitVec.ofNat_add]
  unfold Cell.pointer Cell.offset
  apply congrArg (BitVec.ofNat 64)
  dsimp only
  rw [Nat.mul_comm index kind.stride]
  omega

theorem run_at (kind : Kind) (arg : Argument) (whole : Image) (start : Nat)
    (bounded : start+11<2^40)
    (placed : ∀ i (hi : i<(block kind arg).length),
      (whole.code[start+i]?).bind decodeInstruction=some (.base (block kind arg)[i]))
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions) :
    execute whole (11+fuel) s regions=(execute whole fuel (state kind arg s) regions).charge 12 :=
  registerBlock_at (block kind arg) (pure kind arg) whole start bounded placed s pc fuel regions

end HermiteSVP.Lll.CellAddress64
