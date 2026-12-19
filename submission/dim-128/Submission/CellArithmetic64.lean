import Submission.CellHeap64
import Submission.Digit32CellCopyComplete
import Submission.Digit32MultiplyComplete
import Submission.Digit32SignedAddCallable
import Submission.Digit32FloorComplete

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellArithmetic64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 Digit32MemorySplice

variable {s t : State} {heap : Nat} {values : Heap} {a b target : Cell}

theorem capacity_positive (kind : Kind) : 0<kind.capacity := by cases kind <;> decide
theorem capacity_bound (kind : Kind) : kind.capacity≤18022400 := by cases kind <;> decide

theorem digit_apart (space : heap+scratchBytes≤2^64) (left right : Cell)
    (leftPlaced : left.placed) (rightPlaced : right.placed) (different : left≠right)
    (i j : Nat) (leftInside : i<left.kind.capacity) (rightInside : j<right.kind.capacity) :
    atOffset (left.pointer heap) i≠atOffset (right.pointer heap) j := by
  rw [left.word_digit,right.word_digit]
  exact left.words_apart heap right leftPlaced rightPlaced different space (i+2) (j+2) (by omega) (by omega)

theorem header_of_length (s : State) (pointer : Word) (len : Nat)
    (length : Digit32Cell.usedLength s pointer=len) : s.getMem (pointer-16)=BitVec.ofNat 64 len := by
  rw [← length,Digit32Cell.usedLength]
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem copy_alias (space : heap+scratchBytes≤2^64) (source destination : Cell)
    (sourcePlaced : source.placed) (destinationPlaced : destination.placed) (count : Nat)
    (sourceFits : count≤source.kind.capacity) (destinationFits : count≤destination.kind.capacity) :
    Digit32CellCopy.CellAlias (destination.pointer heap) (source.pointer heap) count := by
  by_cases same : destination=source
  · exact Or.inl (congrArg (Cell.pointer heap) same)
  · right
    intro i hi j hj
    change atOffset (destination.pointer heap-16) i≠atOffset (source.pointer heap-16) j
    rw [destination.word_header,source.word_header]
    exact destination.words_apart heap source destinationPlaced sourcePlaced same space i j (by omega) (by omega)

theorem copy (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (aPlaced : a.placed) (targetPlaced : target.placed)
    (source : s.getReg .x18=a.pointer heap) (output : s.getReg .x20=target.pointer heap)
    (count : Nat) (length : Digit32Cell.usedLength s (a.pointer heap)=count) (fits : count≤target.kind.capacity) :
    Realizes (Digit32CellCopy.run count s) heap (CellHeap64.assign values target (values a)) := by
  have prior := realizes a aPlaced
  have sourceFits : count≤a.kind.capacity := by rw [← length];exact prior.1.fits
  have separation : Digit32CellCopy.CellAlias (s.getReg .x20) (s.getReg .x18) count := by
    rw [source,output];exact copy_alias space a target aPlaced targetPlaced count sourceFits fits
  have room : 16≤(s.getReg .x20).toNat := by rw [output];exact (pointer_space heap target targetPlaced space).1
  have outSpace : (s.getReg .x20).toNat+8*count≤2^64 := by
    rw [output];have bound:=(pointer_space heap target targetPlaced space).2;omega
  have len : Digit32Cell.usedLength s (s.getReg .x18)=count := by rw [source];exact length
  have valid := Digit32CellCopy.run_valid count a.kind.capacity target.kind.capacity s
    (by rw [source];exact prior.1) len fits separation room outSpace
  have result := Digit32CellCopy.run_value count s len separation room outSpace
  rw [output] at valid result
  rw [source] at result
  apply realizes.assign target (values a) valid (result.trans prior.2)
  intro cell placed different
  apply frame_of_output space targetPlaced placed different
  intro address outside apartLength apartSign
  apply Digit32CellCopy.run_frame count s separation address
  · rw [output];intro i hi;exact outside i (by omega)
  · rw [output];exact apartLength
  · rw [output];exact apartSign

theorem multiply (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed)
    (differentA : target≠a) (differentB : target≠b)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap)
    (output : s.getReg .x20=target.pointer heap) (m n : Nat)
    (lengthA : Digit32Cell.usedLength s (a.pointer heap)=m)
    (lengthB : Digit32Cell.usedLength s (b.pointer heap)=n) (fits : m+n≤target.kind.capacity) :
    Realizes (Digit32FullMultiply.run m n s) heap (CellHeap64.assign values target (values a*values b)) := by
  have aValid := (realizes a aPlaced).1
  have bValid := (realizes b bPlaced).1
  have mp : 0<m := by rw [← lengthA];exact aValid.positive
  have np : 0<n := by rw [← lengthB];exact bValid.positive
  have aFits : m≤a.kind.capacity := by rw [← lengthA];exact aValid.fits
  have bFits : n≤b.kind.capacity := by rw [← lengthB];exact bValid.fits
  have bound : m+n<2^64 := by have cap:=capacity_bound target.kind;omega
  have am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m := by rw [sourceA];exact header_of_length s _ m lengthA
  have bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n := by rw [sourceB];exact header_of_length s _ n lengthB
  have room : 16≤(s.getReg .x20).toNat := by rw [output];exact (pointer_space heap target targetPlaced space).1
  have outSpace : (s.getReg .x20).toNat+8*(m+n)≤2^64 := by
    rw [output];have bound:=(pointer_space heap target targetPlaced space).2;omega
  have apartA : Digit32MultiplyRow.Apart (s.getReg .x20) (m+n) (s.getReg .x18) m := by
    rw [output,sourceA]
    intro i hi j hj
    exact digit_apart space target a targetPlaced aPlaced differentA i j (by omega) (by omega)
  have apartB : Digit32MultiplyRow.Apart (s.getReg .x20) (m+n) (s.getReg .x19) n := by
    rw [output,sourceB]
    intro i hi j hj
    exact digit_apart space target b targetPlaced bPlaced differentB i j (by omega) (by omega)
  have digitsA : Digit32.Digits (s.readWords (s.getReg .x18) m) := by rw [sourceA,← lengthA];exact aValid.digits
  have digitsB : Digit32.Digits (s.readWords (s.getReg .x19) n) := by rw [sourceB,← lengthB];exact bValid.digits
  have valid := Digit32FullMultiply.run_valid m n target.kind.capacity mp np bound fits s am bn room outSpace apartA apartB digitsA digitsB
  have result := Digit32FullMultiply.run_value m n mp np bound s am bn room outSpace apartA apartB digitsA digitsB
  rw [output] at valid result
  rw [sourceA,sourceB] at result
  have valuesEq : Digit32Cell.value s (a.pointer heap)*Digit32Cell.value s (b.pointer heap)=values a*values b := by
    change CellHeap64.value s heap a*CellHeap64.value s heap b=_
    rw [(realizes a aPlaced).2,(realizes b bPlaced).2]
  apply realizes.assign target _ valid (result.trans valuesEq)
  intro cell placed different
  apply frame_of_output space targetPlaced placed different
  intro address outside apartLength apartSign
  apply Digit32FullMultiply.run_frame m n (by omega) s am bn outSpace apartB address
  · rw [output];intro i hi;exact outside i (by omega)
  · rw [output];exact apartLength
  · rw [output];exact apartSign

theorem signed_add_sub {whole : Image} {regions : Option MemoryRegions} {start maximum cycles : Nat} (subtract : Bool)
    (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap)
    (output : s.getReg .x20=target.pointer heap)
    (completed : Digit32SignedAdd.Outcome whole regions start s t target.kind.capacity maximum cycles
      (Digit32SignedAdd.Dispatch.expected subtract s)) :
    Realizes t heap (CellHeap64.assign values target (if subtract then values a-values b else values a+values b)) := by
  have valid := completed.valid
  have result := completed.value
  rw [output] at valid result
  unfold Digit32SignedAdd.Dispatch.expected at result
  rw [sourceA,sourceB] at result
  change CellHeap64.value t heap target=(if subtract then CellHeap64.value s heap a-CellHeap64.value s heap b
    else CellHeap64.value s heap a+CellHeap64.value s heap b) at result
  rw [(realizes a aPlaced).2,(realizes b bPlaced).2] at result
  apply realizes.assign target _ valid result
  intro cell placed different
  apply frame_of_output space targetPlaced placed different
  intro address outside apartLength apartSign
  apply completed.frame address
  · rw [output];exact outside
  · rw [output];exact apartLength
  · rw [output];exact apartSign

theorem floor {whole : Image} {regions : Option MemoryRegions} {start n m steps cycles : Nat} {negative : Bool}
    (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (aPlaced : a.placed) (bPlaced : b.placed) (targetPlaced : target.placed)
    (sourceA : s.getReg .x18=a.pointer heap) (sourceB : s.getReg .x19=b.pointer heap)
    (output : s.getReg .x20=target.pointer heap) (fits : n≤target.kind.capacity) (positive : 0<values b)
    (input : Digit32FloorEntry.Input whole regions start s (heap+512) n m negative)
    (completed : Digit32Floor.Completion whole regions start s t (heap+512) n m negative steps cycles) :
    Realizes t heap (CellHeap64.assign values target ((values a).fdiv (values b))) := by
  have divisorPositive : 0<Digit32Cell.value s (s.getReg .x19) := by
    rw [sourceB]
    change 0<CellHeap64.value s heap b
    rw [(realizes b bPlaced).2]
    exact positive
  have result := completed.cell_value input divisorPositive
  rw [output,sourceA,sourceB] at result
  change CellHeap64.value t heap target=(CellHeap64.value s heap a).fdiv (CellHeap64.value s heap b) at result
  rw [(realizes a aPlaced).2,(realizes b bPlaced).2] at result
  have valid := completed.valid
  rw [output] at valid
  have resized : Digit32Cell.Valid t (target.pointer heap) target.kind.capacity :=
    ⟨valid.positive,valid.fits.trans fits,valid.digits,valid.canonical,valid.signBit⟩
  apply realizes.assign target _ resized result
  intro cell placed different j hj
  have outside := cell.outside_floor heap placed space j hj
  rw [cell.word_header] at outside
  apply completed.frame (cell.wordAddress heap j) outside
  · rw [output,← length_address]
    exact cell.words_apart heap target placed targetPlaced different space j 0 hj (by omega)
  · rw [output,← sign_address]
    exact cell.words_apart heap target placed targetPlaced different space j 1 hj (by omega)
  · intro i hi
    rw [output,target.word_digit]
    exact cell.words_apart heap target placed targetPlaced different space j (i+2) hj (by omega)

end HermiteSVP.Lll.CellArithmetic64
