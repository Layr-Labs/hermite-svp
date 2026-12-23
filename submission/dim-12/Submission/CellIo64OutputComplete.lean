import Submission.CellIo64OutputLoop
import Submission.CellControlAssign64

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64

structure OutputLoopsCode (whole : Image) (start leaf : Nat) (offset exitOffset back : BitVec 21) : Prop where
  bounded : start+30<2^40
  loop : Code whole (start+2) (start+26) 7 2 exitOffset back
  coordinate : OutputCode whole (start+6) leaf offset
  zeroColumn : ∀i (inside : i<2),(whole.code[start+i]?).bind decodeInstruction=
    some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal 0))[i])

def outputInitial (s : State) : State := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) s
def outputLoopsState (n : Nat) (exitOffset back offset : BitVec 21) (s : State) : State :=
  outputLoopState n exitOffset back offset (outputInitial s)
def outputSteps (n : Nat) (back offset : BitVec 21) (s : State) : Nat := 2+outputLoopSteps n back offset (outputInitial s)
def outputCyclesTotal (n : Nat) (back offset : BitVec 21) (s : State) : Nat := 2+outputLoopCycles n back offset (outputInitial s)

theorem output_loops_at {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData whole regions origin heap base n) (start leaf : Nat) (offset exitOffset back : BitVec 21)
    (code : OutputLoopsCode whole start leaf offset exitOffset back) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt start) :
    Cps whole regions origin (outputLoopsState n exitOffset back offset origin)
      (outputSteps n back offset origin) (outputCyclesTotal n back offset origin) ∧
    (outputLoopsState n exitOffset back offset origin).pc=pcAt (start+30) ∧
    Input (outputLoopsState n exitOffset back offset origin) heap 7 2 n n ∧
    OutputInvariant origin (outputLoopsState n exitOffset back offset origin) heap base n values := by
  have initialized := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) whole regions start heap
    (by change start+2<2^40;have bound:=code.bounded;omega) code.zeroColumn origin pc data.global
    values realizes data.space data.access
  have initialInput : Input (outputInitial origin) heap 7 2 0 n :=
    ⟨(initialized.persistent.registers .x29 (Or.inl rfl)).trans data.global,initialized.assigned,
      (initialized.persistent.controls 2 (by decide) (by simp)).trans data.dimension⟩
  have initialInvariant : OutputInvariant origin (outputInitial origin) heap base 0 values :=
    ⟨initialized.persistent,initialized.realizes,initialized.external⟩
  have result := output_loop_at data (start+2) leaf offset exitOffset back code.loop code.coordinate values
    (outputInitial origin) initialInput initialInvariant initialized.pc
  exact ⟨initialized.execution.trans result.1,result.2.1,result.2.2.1,result.2.2.2⟩

theorem output_total_bounds (n : Nat) (back offset : BitVec 21) (s : State) :
    outputSteps n back offset s≤39*n+6 ∧ outputCyclesTotal n back offset s≤40*n+6 := by
  have steps := output_steps_bound n back offset (outputInitial s)
  have cycles := output_cycles_bound n back offset (outputInitial s)
  unfold outputSteps outputCyclesTotal
  omega

theorem OutputInvariant.word {whole : Image} {regions : Option MemoryRegions} {origin s : State} {heap base n : Nat}
    (data : OutputData whole regions origin heap base n) {values : Heap}
    (invariant : OutputInvariant origin s heap base n values) (j : Fin n) :
    s.getMem (outputAddress base j.val)=BitVec.ofInt 64 (values (CellStaging64.basis 0 j.val)) := by
  rw [invariant.written _ (data.external j.val j.isLt)]
  exact outputPrefix_firstRow origin.mem base n values data.outputSpace j

theorem OutputInvariant.integer {whole : Image} {regions : Option MemoryRegions} {origin s : State} {heap base n : Nat}
    (data : OutputData whole regions origin heap base n) {values : Heap}
    (invariant : OutputInvariant origin s heap base n values) (j : Fin n)
    (bounded : |values (CellStaging64.basis 0 j.val)|<(2:Int)^38) :
    (s.getMem (outputAddress base j.val)).toInt=values (CellStaging64.basis 0 j.val) := by
  rw [invariant.written _ (data.external j.val j.isLt)]
  exact outputPrefix_firstRow_toInt origin.mem base n values data.outputSpace j bounded

theorem OutputInvariant.frame {origin s : State} {heap base n : Nat} {values : Heap}
    (invariant : OutputInvariant origin s heap base n values) (address : Word) (external : External heap address)
    (outside : ∀j<n,address≠outputAddress base j) : s.getMem address=origin.getMem address := by
  rw [invariant.written address external,outputPrefix_frame origin.mem base n _ address outside]
  rfl

end HermiteSVP.Lll.CellIo64.Loops
