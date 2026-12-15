import Submission.CellIndex64Scalar

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellIndex64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution CellControl64

inductive Index where
  | scalar (value : Scalar)
  | matrix (row col : Scalar)
  deriving DecidableEq

def Index.evalWord (value : Index) (s : State) : Word := match value with
  | .scalar atom => atom.evalWord s
  | .matrix row col => (row.evalWord s <<< 10)+col.evalWord s
def Index.block (value : Index) : List Instr := match value with
  | .scalar atom => atom.block .x21
  | .matrix row col => row.block .x21++[.SLLI .x21 .x21 10]++col.block .x31++[.ADD .x21 .x21 .x31]
def Index.state (value : Index) (s : State) : State := runBlock value.block s
def Index.Reads (value : Index) (image : Image) (regions : Option MemoryRegions) (heap : Nat) : Prop := match value with
  | .scalar atom => atom.Reads image regions heap
  | .matrix row col => row.Reads image regions heap ∧ col.Reads image regions heap

def shiftedRow (row : Scalar) (s : State) : State := execInstrBr (row.state .x21 s) (.SLLI .x21 .x21 10)
def withColumn (row col : Scalar) (s : State) : State := col.state .x31 (shiftedRow row s)

theorem matrix_state (row col : Scalar) (s : State) :
    (Index.matrix row col).state s=execInstrBr (withColumn row col s) (.ADD .x21 .x21 .x31) := by
  simp only [Index.state,Index.block,append_state]
  rfl

theorem shiftedRow_memory (row : Scalar) (s : State) : (shiftedRow row s).mem=s.mem :=
  row.state_memory .x21 s
theorem shiftedRow_register (row : Scalar) (s : State) (r : Reg) (apart : r≠.x21) :
    (shiftedRow row s).getReg r=s.getReg r := by
  have shift : (shiftedRow row s).getReg r=(row.state .x21 s).getReg r := by
    cases r <;> simp at apart <;> rfl
  exact shift.trans (row.state_register .x21 s r apart)
theorem shiftedRow_value (row : Scalar) (s : State) :
    (shiftedRow row s).getReg .x21=row.evalWord s <<< 10 := by
  change (row.state .x21 s).getReg .x21 <<< 10=_
  rw [row.state_value .x21 (by decide)]

theorem withColumn_memory (row col : Scalar) (s : State) : (withColumn row col s).mem=s.mem :=
  (col.state_memory .x31 _).trans (shiftedRow_memory row s)
theorem withColumn_register (row col : Scalar) (s : State) (r : Reg) (apart : r≠.x21 ∧ r≠.x31) :
    (withColumn row col s).getReg r=s.getReg r :=
  (col.state_register .x31 _ r apart.2).trans (shiftedRow_register row s r apart.1)
theorem withColumn_values (row col : Scalar) (s : State) :
    (withColumn row col s).getReg .x21=row.evalWord s <<< 10 ∧
    (withColumn row col s).getReg .x31=col.evalWord s := by
  refine ⟨(col.state_register .x31 _ .x21 (by decide)).trans (shiftedRow_value row s),?_⟩
  change (col.state .x31 (shiftedRow row s)).getReg .x31=_
  rw [col.state_value .x31 (by decide)]
  exact col.evalWord_of_memory s (shiftedRow row s) (shiftedRow_memory row s)
    (shiftedRow_register row s .x29 (by decide))

theorem Index.state_memory (value : Index) (s : State) : (value.state s).mem=s.mem := by
  cases value with
  | scalar scalar => exact scalar.state_memory .x21 s
  | matrix row col => rw [matrix_state];exact withColumn_memory row col s

theorem Index.state_register (value : Index) (s : State) (r : Reg) (apart : r≠.x21 ∧ r≠.x31) :
    (value.state s).getReg r=s.getReg r := by
  cases value with
  | scalar scalar => exact scalar.state_register .x21 s r apart.1
  | matrix row col =>
    rw [matrix_state]
    have last : (execInstrBr (withColumn row col s) (.ADD .x21 .x21 .x31)).getReg r=(withColumn row col s).getReg r := by
      cases r <;> simp at apart <;> rfl
    exact last.trans (withColumn_register row col s r apart)

theorem Index.state_value (value : Index) (s : State) : (value.state s).getReg .x21=value.evalWord s := by
  cases value with
  | scalar scalar => exact scalar.state_value .x21 (by decide) s
  | matrix row col =>
    rw [matrix_state]
    change (withColumn row col s).getReg .x21+(withColumn row col s).getReg .x31=_
    rw [(withColumn_values row col s).1,(withColumn_values row col s).2]
    rfl

theorem Index.matrix_nat (row col : Scalar) (s : State) (r c : Nat)
    (rowValue : row.evalWord s=BitVec.ofNat 64 r) (colValue : col.evalWord s=BitVec.ofNat 64 c) :
    (Index.matrix row col).evalWord s=BitVec.ofNat 64 (1024*r+c) := by
  rw [evalWord,rowValue,colValue,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 r*BitVec.ofNat 64 1024+BitVec.ofNat 64 c=_
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,Nat.mul_comm r 1024]

theorem Index.advances (value : Index) : ∀ i∈value.block,Advances i := by
  intro i member
  cases value with
  | scalar scalar => exact scalar.advances .x21 i member
  | matrix row col =>
    simp only [block,List.mem_append,List.mem_singleton] at member
    rcases member with ((h|rfl)|h)|rfl
    · exact row.advances .x21 i h
    · intro s;rfl
    · exact col.advances .x31 i h
    · intro s;rfl

theorem Index.cycles (value : Index) :
    (value.block.map (fun instr => instructionCycles (.base instr))).sum=value.block.length := by
  cases value with
  | scalar scalar => exact scalar.cycles .x21
  | matrix row col => simp only [block,List.map_append,List.sum_append,List.length_append,row.cycles .x21,col.cycles .x31];rfl

theorem Index.state_pc (value : Index) (s : State) :
    (value.state s).pc=s.pc+BitVec.ofNat 64 (4*value.block.length) := block_pc value.block value.advances s

theorem Index.safe (value : Index) (image : Image) (regions : Option MemoryRegions)
    (heap : Nat) (s : State) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (reads : value.Reads image regions heap) : Safe image regions value.block s := by
  cases value with
  | scalar scalar => exact scalar.safe .x21 image regions heap s base reads
  | matrix row col =>
    apply FixedMemorySafety.safe_append image regions s _ _
    · apply FixedMemorySafety.safe_append image regions s _ _
      · apply FixedMemorySafety.safe_append image regions s _ _
        · exact row.safe .x21 image regions heap s base reads.1
        · exact FixedMemorySafety.pure_safe image regions _ _ rfl
      · rw [append_state]
        change Safe image regions (col.block .x31) (shiftedRow row s)
        exact col.safe .x31 image regions heap _ ((shiftedRow_register row s .x29 (by decide)).trans base) reads.2
    · exact FixedMemorySafety.pure_safe image regions _ _ rfl

theorem Index.run_at (value : Index) (image : Image) (regions : Option MemoryRegions)
    (start heap : Nat) (bounded : start+value.block.length<2^40)
    (placed : ∀ i (hi : i<value.block.length),
      (image.code[start+i]?).bind decodeInstruction=some (.base value.block[i]))
    (s : State) (pc : s.pc=ControlLoop64.pcAt start) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (reads : value.Reads image regions heap) :
    ControlLoop64.Cps image regions s (value.state s) value.block.length value.block.length := by
  intro fuel
  have result := block_at value.block value.advances image start bounded placed s pc fuel regions
    (value.safe image regions heap s base reads)
  simpa only [value.cycles,Index.state] using result

end HermiteSVP.Lll.CellIndex64
