import Submission.CellIo64Prefix
import Submission.CellIo64Input

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 CellStaging64

structure InputCode (whole : Image) (start leaf : Nat) (offset : BitVec 21) : Prop where
  bounded : start+24<2^40
  leafBounded : leaf+38<2^40
  setup : ∀i (inside : i<23),(whole.code[start+i]?).bind decodeInstruction=some (.base inputPrefixBlock[i])
  call : (whole.code[start+23]?).bind decodeInstruction=some (.base (.JAL .x1 offset))
  ret : (whole.code[leaf+38]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0))
  body : WideInput.Placed whole leaf
  lands : ControlLoop64.pcAt (start+23)+signExtend21 offset=ControlLoop64.pcAt leaf

def inputCoordinate (limbs : Nat) (offset : BitVec 21) (s : State) : State :=
  inputState limbs offset (inputPrepared s)

theorem basis_placed (i j : Nat) (row : i<1024) (column : j<1024) : (basis i j).placed := by
  change 1024*i+j<1048576
  omega

theorem input_coordinate_at (whole : Image) (regions : Option MemoryRegions) (start leaf heap base n limbs i j : Nat)
    (offset : BitVec 21) (code : InputCode whole start leaf offset) (s : State)
    (pc : s.pc=ControlLoop64.pcAt start) (global : s.getReg .x29=BitVec.ofNat 64 heap)
    (source : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base)
    (destination : s.getMem (slotAddress heap 1)=BitVec.ofNat 64 (base+8+8*n*n*limbs))
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (row : s.getMem (s.getReg .x29+48)=BitVec.ofNat 64 i)
    (column : s.getMem (s.getReg .x29+56)=BitVec.ofNat 64 j)
    (cutoff : n≤1024) (insideRow : i<n) (insideColumn : j<n)
    (limbPos : 0<limbs) (limbBound : limbs≤5) (before : base+8+8*n*n*limbs≤heap)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap)
    (read : ∀k<limbs,NormalizedQuotientSafety.Read whole regions (inputWideAddress base n limbs i j k))
    (external : ∀k<limbs,External heap (inputWideAddress base n limbs i j k)) :
    CellCall64.Result whole regions (start+23) heap s (inputCoordinate limbs offset s)
      (CellHeap64.assign values (basis i j) (inputValues s base n limbs i j)) (44+19*limbs) (51+20*limbs) ∧
    ∀address,External heap address → (inputCoordinate limbs offset s).getMem address=s.getMem address := by
  have pointers := inputPrepared_pointers s heap base n i j global source dimension row column
  have preparedPC : (inputPrepared s).pc=ControlLoop64.pcAt (start+23) := by
    rw [inputPrepared_pc,pc]
    exact ControlLoop64.pc_add start 23
  have initial : Realizes (inputPrepared s) heap values := realizes_of_memory realizes (inputPrepared_memory s)
  have front := inputPrefix_at whole regions start heap (by have h:=code.bounded;omega) code.setup s pc global ports
  have memory (addr : Word) : (inputPrepared s).getMem addr=s.getMem addr := congrFun (inputPrepared_memory s) addr
  have global' := inputPrepared_register s .x29 (by decide)
  obtain ⟨leafRun,frame⟩ := input_at whole regions (start+23) leaf heap base n limbs i j
    (by have h:=code.bounded;omega) code.leafBounded offset code.call code.ret code.body (inputPrepared s) preparedPC
    code.lands values initial space ports (basis i j) (basis_placed i j (by omega) (by omega))
    (by change 2*limbs≤19;omega) pointers.2 pointers.1 (global'.trans global)
    ((inputPrepared_register s .x30 (by decide)).trans dimension)
    (by rw [global',memory,source]) ((memory _).trans destination) limbPos (by omega) (by omega)
    insideRow insideColumn before read external
  rw [inputValues_congr (inputPrepared s) s base n limbs i j (fun k _ => memory _)] at leafRun
  refine ⟨?_,fun address outside => (frame address outside).trans (memory address)⟩
  rw [show 44+19*limbs=23+(21+19*limbs) by omega,show 51+20*limbs=25+(26+20*limbs) by omega]
  refine ⟨front.trans leafRun.execution,leafRun.pc,leafRun.realizes,
    (of_memory (inputPrepared_memory s)).trans leafRun.controls,?_⟩
  intro r kept
  exact (leafRun.registers r kept).trans (inputPrepared_register s r (by rcases kept with rfl|rfl <;> decide))

end HermiteSVP.Lll.CellIo64
