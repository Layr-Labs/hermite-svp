import Submission.CellIo64OutputLoop
import Submission.CellControlAssign64

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64

structure OutputLoopsCode (whole : Image) (start leaf : Nat) (offset exitOffset back : BitVec 21) : Prop where
  bounded : start+30<2^40
  loop : Code whole (start+2) (start+26) 7 2 exitOffset back
  coordinate : OutputCode whole (start+6) leaf offset
  zeroColumn : ∀i (inside : i<2),(whole.code[start+i]?).bind decodeInstruction=
    some (.base (CellControlAssign64.block ⟨7,by decide⟩ (.literal 0))[i])

def outputInitial (s : State) : State := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0) s

theorem output_loops_at {whole : Image} {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : OutputData whole regions origin heap base n limbs) (start leaf : Nat) (offset exitOffset back : BitVec 21)
    (code : OutputLoopsCode whole start leaf offset exitOffset back) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt start) :
    ∃t steps cycles,Cps whole regions origin t steps cycles ∧ t.pc=pcAt (start+30) ∧
      OutputInvariant origin t heap base limbs n values ∧
      steps≤n*(41+16*limbs)+6 ∧ cycles≤n*(46+16*limbs)+6 := by
  have initialized := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0) whole regions start heap
    (by change start+2<2^40;have bound:=code.bounded;omega) code.zeroColumn origin pc data.global
    values realizes data.space data.access
  have initialInput : Input (outputInitial origin) heap 7 2 0 n :=
    ⟨(initialized.persistent.registers .x29 (Or.inl rfl)).trans data.global,initialized.assigned,
      (initialized.persistent.controls 2 (by decide) (by simp)).trans data.dimension⟩
  have initialInvariant : OutputInvariant origin (outputInitial origin) heap base limbs 0 values :=
    ⟨initialized.persistent,initialized.realizes,by intro j hj;omega⟩
  obtain ⟨t,steps,cycles,run,finish,_,invariant,stepsBound,cyclesBound⟩ :=
    exists_at code.loop (ports whole regions heap 7 2 data.access data.space (by decide) (by decide) (by decide))
      (output_body data (start+2) leaf offset exitOffset back code.coordinate values)
      (by have small:=data.cutoff;omega) n 0 (by omega) (outputInitial origin) initialInput initialInvariant initialized.pc
  refine ⟨t,2+steps,2+cycles,initialized.execution.trans run,finish,invariant,?_,?_⟩
  · rw [show 34+16*limbs+7=41+16*limbs by omega] at stepsBound
    omega
  · rw [show 39+16*limbs+7=46+16*limbs by omega] at cyclesBound
    omega

end HermiteSVP.Lll.CellIo64.Loops
