import Submission.CellPorts64
import Submission.CellArithmetic64

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellInputs64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 Digit32MemorySplice

variable {whole : Image} {regions : Option MemoryRegions} {start heap : Nat} {s : State} {values : Heap}
  {a b target : Cell}

theorem sign_word (s : State) (pointer : Word) (capacity : Nat) (valid : Digit32Cell.Valid s pointer capacity) :
    s.getMem (pointer-8)=LimbArithmetic.bitWord (Digit32Cell.sign s pointer) := by
  rcases valid.signBit with zero|one
  · rw [Digit32Cell.sign,zero];rfl
  · rw [Digit32Cell.sign,one];rfl

theorem magnitude_positive (s : State) (pointer : Word) (count : Nat)
    (length : Digit32Cell.usedLength s pointer=count) (positive : 0<Digit32Cell.value s pointer) :
    0<Digit32.value (s.readWords pointer count) := by
  unfold Digit32Cell.value Digit32Cell.words at positive
  rw [length] at positive
  cases sign : Digit32Cell.sign s pointer
  · simp only [Digit32Cell.signedValue,sign,Bool.false_eq_true,ite_false] at positive
    exact_mod_cast positive
  · simp only [Digit32Cell.signedValue,sign,Bool.true_eq,ite_true] at positive
    have nonnegative := Int.natCast_nonneg (Digit32.value (s.readWords pointer count))
    omega

theorem add_input (subtract : Bool) (realizes : Realizes s heap values)
    (space : heap+scratchBytes≤2^64) (ports : CellPorts64.Access whole regions heap)
    (aPlaced : a.placed) (bPlaced : b.placed)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap)
    (m n : Nat) (lengthA : Digit32Cell.usedLength s (a.pointer heap)=m)
    (lengthB : Digit32Cell.usedLength s (b.pointer heap)=n)
    (pc : s.pc=Digit32SignedAdd.pcAt start (Digit32SignedAdd.Dispatch.entryIndex subtract)) :
    Digit32SignedAdd.Dispatch.Input whole regions start subtract s m n
      (Digit32Cell.sign s (a.pointer heap)) (Digit32Cell.sign s (b.pointer heap)) := by
  have av := (realizes a aPlaced).1
  have bv := (realizes b bPlaced).1
  have am : m≤a.kind.capacity := by rw [← lengthA];exact av.fits
  have bn : n≤b.kind.capacity := by rw [← lengthB];exact bv.fits
  have ag := CellPorts64.room_space a aPlaced space m am
  have bg := CellPorts64.room_space b bPlaced space n bn
  refine ⟨pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← lengthA];exact av.positive
  · rw [← lengthB];exact bv.positive
  · rw [sourceA];exact CellArithmetic64.header_of_length s _ m lengthA
  · rw [sourceB];exact CellArithmetic64.header_of_length s _ n lengthB
  · rw [sourceA];exact sign_word s _ _ av
  · rw [sourceB];exact sign_word s _ _ bv
  · rw [sourceA];exact ag.1
  · rw [sourceB];exact bg.1
  · rw [sourceA];exact ag.2
  · rw [sourceB];exact bg.2
  · rw [sourceA];exact ports.read a aPlaced m am
  · rw [sourceB];exact ports.read b bPlaced n bn
  · rw [sourceA];exact ports.headers a aPlaced
  · rw [sourceB];exact ports.headers b bPlaced
  · rw [sourceA,← lengthA];exact av.digits
  · rw [sourceB,← lengthB];exact bv.digits
  · rw [sourceA,← lengthA];exact av.canonical
  · rw [sourceB,← lengthB];exact bv.canonical

theorem add_output (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed)
    (differentA : target≠a) (differentB : target≠b)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap)
    (output : s.getReg .x20=target.pointer heap) (m n : Nat)
    (lengthA : Digit32Cell.usedLength s (a.pointer heap)=m)
    (lengthB : Digit32Cell.usedLength s (b.pointer heap)=n) (fits : max m n+1≤target.kind.capacity) :
    Digit32SignedAdd.Dispatch.OutputInput whole regions s m n target.kind.capacity := by
  have am : m≤a.kind.capacity := by rw [← lengthA];exact (realizes a aPlaced).1.fits
  have bn : n≤b.kind.capacity := by rw [← lengthB];exact (realizes b bPlaced).1.fits
  have geometry := CellPorts64.room_space target targetPlaced space (max m n+1) fits
  refine ⟨fits,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have cap:=CellPorts64.capacity_bound target.kind;omega
  · rw [output];exact geometry.1
  · rw [output];exact geometry.2
  · rw [output,sourceA];exact CellPorts64.digits_apart target a targetPlaced aPlaced differentA space _ _ fits am
  · rw [output,sourceB];exact CellPorts64.digits_apart target b targetPlaced bPlaced differentB space _ _ fits bn
  · rw [output];exact ports.write target targetPlaced _ fits
  · rw [output];exact ports.read target targetPlaced _ fits
  · rw [output];exact (ports.length target targetPlaced).2.1
  · rw [output];exact (ports.sign target targetPlaced).2.1
  · rw [output];exact (ports.length target targetPlaced).2.2
  · rw [output];exact (ports.sign target targetPlaced).2.2

theorem floor_input (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access whole regions heap) (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed)
    (differentA : target≠a) (differentB : target≠b)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap)
    (output : s.getReg .x20=target.pointer heap) (workspace : s.getReg .x17=BitVec.ofNat 64 (heap+512))
    (n m : Nat) (lengthA : Digit32Cell.usedLength s (a.pointer heap)=n)
    (lengthB : Digit32Cell.usedLength s (b.pointer heap)=m) (fits : n≤target.kind.capacity)
    (positive : 0<values b) (pc : s.pc=Digit32FloorEntry.pcAt start 0) :
    Digit32FloorEntry.Input whole regions start s (heap+512) n m (Digit32Cell.sign s (a.pointer heap)) := by
  have av := (realizes a aPlaced).1
  have bv := (realizes b bPlaced).1
  have an : n≤a.kind.capacity := by rw [← lengthA];exact av.fits
  have bm : m≤b.kind.capacity := by rw [← lengthB];exact bv.fits
  have ag := CellPorts64.room_space a aPlaced space n an
  have bg := CellPorts64.room_space b bPlaced space m bm
  have out := CellPorts64.room_space target targetPlaced space n fits
  refine ⟨pc,workspace,ports.floor_fits space,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ports.floor,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← lengthA];exact av.positive
  · rw [← lengthB];exact bv.positive
  · exact an.trans (CellPorts64.capacity_bound a.kind)
  · exact bm.trans (CellPorts64.capacity_bound b.kind)
  · rw [Digit32FloorEntry.inputN,sourceA];exact CellArithmetic64.header_of_length s _ n lengthA
  · rw [Digit32FloorEntry.inputM,sourceB];exact CellArithmetic64.header_of_length s _ m lengthB
  · rw [Digit32FloorEntry.inputSign,sourceA];rfl
  · rw [sourceA];exact ag.2
  · rw [sourceB];exact bg.2
  · rw [sourceA];exact ports.read a aPlaced n an
  · rw [sourceB];exact ports.read b bPlaced m bm
  · rw [sourceA];exact ⟨(ports.length a aPlaced).1,(ports.length a aPlaced).2.2⟩
  · rw [sourceB];exact ⟨(ports.length b bPlaced).1,(ports.length b bPlaced).2.2⟩
  · rw [sourceA];exact ⟨(ports.sign a aPlaced).1,(ports.sign a aPlaced).2.2⟩
  · rw [sourceA];exact CellPorts64.outside_floor a aPlaced space n an
  · rw [sourceB];exact CellPorts64.outside_floor b bPlaced space m bm
  · rw [output,sourceA]
    intro i hi
    have apart := CellPorts64.digits_apart target a targetPlaced aPlaced differentA space 1 n
      (CellPorts64.capacity_positive target.kind) an 0 (by decide) i hi
    simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using apart
  · rw [output,sourceB]
    intro i hi
    have apart := CellPorts64.digits_apart target b targetPlaced bPlaced differentB space 1 m
      (CellPorts64.capacity_positive target.kind) bm 0 (by decide) i hi
    simpa only [atOffset,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using apart
  · rw [output];exact out.1
  · rw [output];exact out.2
  · rw [output];exact CellPorts64.outside_floor target targetPlaced space n fits
  · rw [output];exact ports.read target targetPlaced n fits
  · rw [output];exact ports.write target targetPlaced n fits
  · rw [output];exact (ports.length target targetPlaced).2
  · rw [output];exact (ports.sign target targetPlaced).2
  · rw [sourceA,← lengthA];exact av.digits
  · rw [sourceB,← lengthB];exact bv.digits
  · rw [sourceA,← lengthA];exact av.canonical
  · rw [sourceB,← lengthB];exact bv.canonical
  · unfold Digit32FloorEntry.magnitudeD
    rw [sourceB]
    apply magnitude_positive s (b.pointer heap) m lengthB
    change 0<CellHeap64.value s heap b
    rw [(realizes b bPlaced).2]
    exact positive

end HermiteSVP.Lll.CellInputs64
