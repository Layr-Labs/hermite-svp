import Submission.WideOutputComplete
import Submission.CellIo64Prefix
import Submission.CellCall64
import SignedEncoding

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 CellStaging64

structure OutputCode (whole : Image) (start leaf : Nat) (offset : BitVec 21) : Prop where
  bounded : start+20<2^40
  leafBounded : leaf+29<2^40
  setup : ∀i (inside : i<19),(whole.code[start+i]?).bind decodeInstruction=some (.base outputPrefixBlock[i])
  call : (whole.code[start+19]?).bind decodeInstruction=some (.base (.JAL .x1 offset))
  ret : (whole.code[leaf+29]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0))
  body : WideOutput.Placed whole leaf
  lands : ControlLoop64.pcAt (start+19)+signExtend21 offset=ControlLoop64.pcAt leaf

theorem output_coordinate_at (whole : Image) (regions : Option MemoryRegions) (start leaf heap base n limbs j : Nat)
    (offset : BitVec 21) (code : OutputCode whole start leaf offset) (s : State)
    (pc : s.pc=ControlLoop64.pcAt start) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (destination : s.getMem (s.getReg .x29+8)=BitVec.ofNat 64 base)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j) (cutoff : n≤1024) (inside : j<n)
    (positive : 0<limbs) (width : limbs≤9) (geometry : heap=base+8*(n*limbs))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap)
    (write : ∀k<limbs, Digit32OutputWord.Write whole regions (outputAddress base (j*limbs+k)))
    (external : ∀k<limbs, External heap (outputAddress base (j*limbs+k))) :
    ∃ t steps cycles, CellCall64.Result whole regions (start+19) heap s t values steps cycles ∧
    steps≤34+16*limbs ∧ cycles≤39+16*limbs ∧
    (∀k<limbs, t.getMem (outputAddress base (j*limbs+k))=signedLimb (values (basis 0 j)) k) ∧
    (∀ address, (∀k<limbs, address≠outputAddress base (j*limbs+k)) → t.getMem address=s.getMem address) := by
  have pointers := outputPrepared_pointers s heap base j global destination column
  have preparedPC : (outputPrepared s).pc=ControlLoop64.pcAt (start+19) := by
    rw [outputPrepared_pc,pc]
    exact ControlLoop64.pc_add start 19
  have before : Realizes (outputPrepared s) heap values := realizes_of_memory realizes (outputPrepared_memory s)
  have sourcePlaced : (basis 0 j).placed := by
    change 1024*0+j<1048576
    omega
  have front := outputPrefix_at whole regions start heap (by have h:=code.bounded;omega) code.setup s pc global ports
  let entered := CallExecution.callState offset (outputPrepared s)
  have entryPC : entered.pc=ControlLoop64.pcAt leaf :=
    CallExecution.call_pc offset (outputPrepared s) (start+19) leaf preparedPC code.lands
  have entryReg (r : Reg) (keep : r=.x29 ∨ r=.x30) : entered.getReg r=s.getReg r :=
    (CallExecution.call_register offset (outputPrepared s) r (by rcases keep with rfl|rfl <;> decide)).trans
      (outputPrepared_register s r (by rcases keep with rfl|rfl <;> decide))
  have entryBase := (entryReg .x29 (Or.inl rfl)).trans global
  have entryDimension := (entryReg .x30 (Or.inr rfl)).trans dimension
  have entryMem (addr : Word) : entered.getMem addr=s.getMem addr :=
    congrArg (fun mem => mem addr) ((CallExecution.call_memory offset (outputPrepared s)).trans (outputPrepared_memory s))
  have entryAddress := (CallExecution.call_register offset (outputPrepared s) .x20 (by decide)).trans pointers.2
  have entryPointer := (CallExecution.call_register offset (outputPrepared s) .x18 (by decide)).trans pointers.1
  have entryDestination : entered.getMem (entered.getReg .x29+8)=BitVec.ofNat 64 base := by
    rw [entryReg .x29 (Or.inl rfl),entryMem]
    exact destination
  obtain ⟨t,steps,cycles,run,finish,after,controls,registers,stepBound,cycleBound,written,frame⟩ :=
    WideOutput.callable whole regions leaf heap base n limbs j code.leafBounded code.body entered entryPC
      entryBase entryDestination entryDimension entryAddress (by omega) inside positive width geometry values
      (call_realizes offset before) space ports (basis 0 j) sourcePlaced entryPointer write external
  have returned := CellCall64.returned whole regions (start+19) (leaf+29) heap (by have h:=code.bounded;omega)
    code.leafBounded offset code.call code.ret (outputPrepared s) t preparedPC values steps cycles
    run finish after controls registers
  refine ⟨CallExecution.returnState t,19+(steps+2),20+(cycles+2),
    ⟨front.trans returned.execution,returned.pc,returned.realizes,
      (of_memory (outputPrepared_memory s)).trans returned.controls,?_⟩,by omega,by omega,written,?_⟩
  · intro r kept
    exact (returned.registers r kept).trans (outputPrepared_register s r (by rcases kept with rfl|rfl <;> decide))
  · intro address outside
    exact (frame address outside).trans (entryMem address)

end HermiteSVP.Lll.CellIo64
