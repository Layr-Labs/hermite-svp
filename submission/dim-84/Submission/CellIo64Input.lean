import Submission.WideInputComplete
import Submission.CellCall64

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 Digit32MemorySplice

def inputState (limbs : Nat) (offset : BitVec 21) (s : State) : State :=
  CallExecution.returnState (WideInput.run limbs (CallExecution.callState offset s))

theorem input_at (whole : Image) (regions : Option MemoryRegions) (caller start heap base n limbs i j : Nat)
    (callerBound : caller<2^40) (bounded : start+38<2^40) (offset : BitVec 21)
    (callWord : (whole.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (whole.code[start+38]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (placed : WideInput.Placed whole start) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=BitVec.ofNat 64 (4096+4*start))
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (target : Cell) (targetPlaced : target.placed)
    (room : 2*limbs≤target.kind.capacity) (output : s.getReg .x20=target.pointer heap)
    (logical : s.getReg .x18=inputAddress base n i j)
    (global : s.getReg .x29=BitVec.ofNat 64 heap) (size : s.getReg .x30=BitVec.ofNat 64 n)
    (source : s.getMem (s.getReg .x29)=BitVec.ofNat 64 base)
    (destination : s.getMem (slotAddress heap 1)=BitVec.ofNat 64 (base+8+8*n*n*limbs))
    (positive : 0<limbs) (small : limbs≤5) (cutoff : n≤1024) (row : i<n) (col : j<n)
    (before : base+8+8*n*n*limbs≤heap)
    (read : ∀k<limbs,NormalizedQuotientSafety.Read whole regions (inputWideAddress base n limbs i j k))
    (external : ∀k<limbs,External heap (inputWideAddress base n limbs i j k)) :
    CellCall64.Result whole regions caller heap s (inputState limbs offset s)
      (CellHeap64.assign values target (inputValues s base n limbs i j)) (21+19*limbs) (26+20*limbs) ∧
    ∀address,External heap address → (inputState limbs offset s).getMem address=s.getMem address := by
  let entered := CallExecution.callState offset s
  have initial : Realizes entered heap values := call_realizes offset realizes
  have inputPC : entered.pc=ControlLoop64.pcAt start := CallExecution.call_pc offset s caller start pc lands
  have access := WideInput.access_at whole regions entered heap base n limbs i j positive small cutoff row col
    before space ports target targetPlaced room global size source destination logical output read external
  obtain ⟨run,exitPC,⟨valid,value⟩,frame⟩ := WideInput.leaf_at whole regions entered start limbs target.kind.capacity
    (inputWideAddress base n limbs i j) (target.pointer heap) bounded placed inputPC access
  have updated := initial.assign target (inputValues s base n limbs i j) valid value
    (fun cell allocated different => frame_of_output space targetPlaced allocated different frame)
  constructor
  · rw [show 21+19*limbs=19+19*limbs+2 by omega,show 26+20*limbs=24+20*limbs+2 by omega]
    exact CellCall64.returned whole regions caller (start+38) heap callerBound bounded offset callWord returnWord
      s (WideInput.run limbs entered) pc _ (19+19*limbs) (24+20*limbs) run exitPC updated
      (of_output space targetPlaced frame) (fun r kept => WideInput.run_keep limbs entered r
        (by rcases kept with rfl|rfl|rfl <;> simp [WideInput.Kept]))
  · intro address outside
    apply frame
    · intro k hk
      rw [target.word_digit]
      exact external_cell heap _ outside space target targetPlaced _ (by omega)
    · rw [←length_address]
      exact external_cell heap _ outside space target targetPlaced _ (by omega)
    · rw [←sign_address]
      exact external_cell heap _ outside space target targetPlaced _ (by omega)

end HermiteSVP.Lll.CellIo64
