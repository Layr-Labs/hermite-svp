import RiscvCandidate.MainGramCell
import RiscvCandidate.MainInputLoop

/-! Actual row/column successor branches for the initial Gram computation. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gramTailInstructions (moreCols moreRows : Bool) : List Instr :=
  [.ADDI .x20 .x20 1,.BLTU .x20 .x18 (-128)] ++
  (if moreCols then [] else [.ADDI .x19 .x19 1,.BLTU .x19 .x18 (-140)] ++
    if moreRows then [.ADDI .x20 .x0 0] else [])
def gramTailPositions (moreCols moreRows : Bool) : List Nat :=
  [74,75] ++ (if moreCols then [] else [76,77] ++ if moreRows then [42] else [])
def gramTailEnd (state : State) (moreCols moreRows : Bool) : State :=
  (gramTailInstructions moreCols moreRows).foldl execInstrBr state

private theorem ult_successor (value n : Nat) (hv : value<8) (hn : n≤8) :
    (BitVec.ofNat 64 value+1#64).ult (BitVec.ofNat 64 n)=decide (value+1<n) := by
  change (BitVec.ofNat 64 value+BitVec.ofNat 64 1).ult (BitVec.ofNat 64 n)=_
  rw [←BitVec.ofNat_add]
  simp only [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : value+1<2^64),
    Nat.mod_eq_of_lt (by omega : n<2^64)]

theorem run_gramTail (state : State) (n row col : Nat) (moreCols moreRows : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*74))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col)
    (hn : n≤8) (hr : row<n) (hc : col<n)
    (cols : decide (col+1<n)=moreCols) (rows : decide (row+1<n)=moreRows) :
    Runs Program.image state (gramTailEnd state moreCols moreRows)
      (gramTailInstructions moreCols moreRows).length (gramTailInstructions moreCols moreRows).length := by
  have colTest : (BitVec.ofNat 64 col+signExtend12 (1#12)).ult (BitVec.ofNat 64 n)=moreCols := by
    exact (ult_successor col n (by omega) hn).trans cols
  have rowTest : (BitVec.ofNat 64 row+signExtend12 (1#12)).ult (BitVec.ofNat 64 n)=moreRows := by
    exact (ult_successor row n (by omega) hn).trans rows
  have dimRaw : state.regs .x18=BitVec.ofNat 64 n := dimension
  have rowRaw : state.regs .x19=BitVec.ofNat 64 row := rowReg
  have colRaw : state.regs .x20=BitVec.ofNat 64 col := colReg
  apply run_path (gramTailInstructions moreCols moreRows) (gramTailPositions moreCols moreRows) state
    (by cases moreCols <;> cases moreRows <;> rfl)
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;> rfl
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;>
      simp [gramTailInstructions,gramTailPositions,execInstrBr,MachineState.getReg,
        MachineState.setReg,MachineState.setPC,pc,dimRaw,rowRaw,colRaw,colTest,rowTest] <;> rfl
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;> simp [gramTailPositions]
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;> rfl
  · intro i;cases moreCols <;> cases moreRows <;> fin_cases i <;> rfl

theorem gramTailEnd_fields (state : State) (n row col : Nat) (moreCols moreRows : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*74))
    (dimension : state.getReg .x18=BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19=BitVec.ofNat 64 row)
    (colReg : state.getReg .x20=BitVec.ofNat 64 col)
    (hn : n≤8) (hr : row<n) (hc : col<n)
    (cols : decide (col+1<n)=moreCols) (rows : decide (row+1<n)=moreRows) :
    (gramTailEnd state moreCols moreRows).pc=
      BitVec.ofNat 64 (4096+4*(if moreCols || moreRows then 43 else 78)) ∧
    (gramTailEnd state moreCols moreRows).getReg .x19=
      BitVec.ofNat 64 (if moreCols then row else row+1) ∧
    (gramTailEnd state moreCols moreRows).getReg .x20=
      BitVec.ofNat 64 (if !moreCols && moreRows then 0 else col+1) ∧
    (∀ address,(gramTailEnd state moreCols moreRows).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x19 → reg≠.x20 →
      (gramTailEnd state moreCols moreRows).getReg reg=state.getReg reg) := by
  have colTest : (BitVec.ofNat 64 col+signExtend12 (1#12)).ult (BitVec.ofNat 64 n)=moreCols := by
    exact (ult_successor col n (by omega) hn).trans cols
  have rowTest : (BitVec.ofNat 64 row+signExtend12 (1#12)).ult (BitVec.ofNat 64 n)=moreRows := by
    exact (ult_successor row n (by omega) hn).trans rows
  have dimRaw : state.regs .x18=BitVec.ofNat 64 n := dimension
  have rowRaw : state.regs .x19=BitVec.ofNat 64 row := rowReg
  have colRaw : state.regs .x20=BitVec.ofNat 64 col := colReg
  cases moreCols <;> cases moreRows <;>
    simp [gramTailEnd,gramTailInstructions,execInstrBr,MachineState.getReg,
      MachineState.setReg,MachineState.setPC,MachineState.getMem,pc,
      dimRaw,rowRaw,colRaw,colTest,rowTest,BitVec.ofNat_add] <;>
    repeat' constructor
  all_goals first | rfl | (intro reg h19 h20;cases reg <;> simp_all)



theorem gramTailEnd_memory (state : State) (moreCols moreRows : Bool) (address : BitVec 64) :
    (gramTailEnd state moreCols moreRows).getMem address = state.getMem address := by
  cases moreCols <;> cases moreRows <;>
    simp [gramTailEnd, gramTailInstructions, execInstrBr, MachineState.setReg, MachineState.getReg,
      MachineState.setPC, MachineState.getMem] <;> split_ifs <;> rfl

attribute [irreducible] gramTailEnd
end HermiteSVP.RiscvCandidate.MainExecution
