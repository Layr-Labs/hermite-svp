import Submission.Digit32SignedAddDispatchTypes
import Submission.Digit32SignedAddComplete

namespace HermiteSVP.Lll.Digit32SignedAdd.Dispatch
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic LimbMemory SignedMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure OutputInput (whole : Image) (regions : Option MemoryRegions) (s : State) (m n capacity : Nat) : Prop where
  fits : max m n+1≤capacity
  bound : max m n+1<2^64
  room : 16≤(s.getReg .x20).toNat
  space : (s.getReg .x20).toNat+8*(max m n+1)≤2^64
  apartA : Arithmetic.Apart (s.getReg .x20) (s.getReg .x18) (max m n+1) m
  apartB : Arithmetic.Apart (s.getReg .x20) (s.getReg .x19) (max m n+1) n
  writeOut : Arithmetic.WriteAccess whole regions (s.getReg .x20) (max m n+1)
  readOut : Digit32TrimCell.ReadAccess whole regions (s.getReg .x20) (max m n+1)
  lengthPermit : MemoryCopy.allows regions whole (s.getReg .x20-16) true=true
  signPermit : MemoryCopy.allows regions whole (s.getReg .x20-8) true=true
  lengthAligned : accessValid (s.getReg .x20-16) 8=true
  signAligned : accessValid (s.getReg .x20-8) 8=true

def expected (subtract : Bool) (s : State) : Int :=
  if subtract then Digit32Cell.value s (s.getReg .x18)-Digit32Cell.value s (s.getReg .x19)
  else Digit32Cell.value s (s.getReg .x18)+Digit32Cell.value s (s.getReg .x19)

theorem sizes (m n : Nat) : min m n+(max m n-min m n)=max m n := Nat.add_sub_of_le (by omega)

theorem Result.output (start : Nat) (s t : State) (m n : Nat) (sa sb : Bool) (result : Result start s t m n sa sb) :
    t.getReg .x20=s.getReg .x20 := result.registers .x20 (by simp [Reserved])

theorem Ordered.wordsA (start : Nat) (s t : State) (m n : Nat) (sa sb sub swap : Bool)
    (memory : t.mem=s.mem) (ordered : Ordered start s t m n sa sb sub swap) :
    t.readWords (t.getReg .x18) (max m n)=
      if swap then s.readWords (s.getReg .x19) n else s.readWords (s.getReg .x18) m := by
  rw [ordered.pointerA,readWords_of_mem_eq _ _ memory,← ordered.chosenA]
  cases swap <;> rfl

theorem Ordered.wordsB (start : Nat) (s t : State) (m n : Nat) (sa sb sub swap : Bool)
    (memory : t.mem=s.mem) (ordered : Ordered start s t m n sa sb sub swap) :
    t.readWords (t.getReg .x19) (min m n)=
      if swap then s.readWords (s.getReg .x18) m else s.readWords (s.getReg .x19) n := by
  rw [ordered.pointerB,readWords_of_mem_eq _ _ memory,← ordered.chosenB]
  cases swap <;> rfl

theorem Ordered.input (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (inputSubtract sub swap : Bool) (s t : State) (m n capacity : Nat) (sa sb adjusted : Bool)
    (source : Input whole regions start inputSubtract s m n sa sb)
    (buffers : OutputInput whole regions s m n capacity) (result : Result start s t m n sa adjusted)
    (ordered : Ordered start s t m n sa adjusted sub swap) :
    Arithmetic.Input whole regions start sub (min m n) (max m n-min m n) t := by
  have out := result.output start s t m n sa adjusted
  constructor
  · have := source.positiveA;have := source.positiveB;omega
  · rw [sizes];exact buffers.bound
  · exact ordered.pc
  · rw [sizes];exact ordered.lengthA
  · exact ordered.lengthB
  · exact result.saved.trans out.symm
  · rw [sizes,ordered.pointerA,← ordered.chosenA]
    cases swap
    · exact source.accessA
    · exact source.accessB
  · rw [ordered.pointerB,← ordered.chosenB]
    cases swap
    · exact source.accessB
    · exact source.accessA
  · rw [out,sizes];exact buffers.writeOut
  · rw [out,sizes];exact buffers.readOut
  · rw [out];exact buffers.lengthPermit
  · rw [out];exact buffers.signPermit
  · rw [out];exact buffers.lengthAligned
  · rw [out];exact buffers.signAligned

theorem Ordered.values (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (inputSubtract sub swap : Bool) (s t : State) (m n capacity : Nat) (sa sb adjusted : Bool)
    (source : Input whole regions start inputSubtract s m n sa sb)
    (buffers : OutputInput whole regions s m n capacity) (result : Result start s t m n sa adjusted)
    (ordered : Ordered start s t m n sa adjusted sub swap) :
    Arithmetic.ValueInput sub (min m n) (max m n-min m n) t (if swap then adjusted else sa) := by
  have out := result.output start s t m n sa adjusted
  constructor
  · have := source.positiveA;have := source.positiveB;omega
  · rw [sizes];exact buffers.bound
  · rw [sizes];exact ordered.lengthA
  · exact result.saved.trans out.symm
  · exact ordered.sign
  · rw [out];exact buffers.room
  · rw [out,sizes];exact buffers.space
  · rw [out,sizes,ordered.pointerA]
    intro i hi j hj
    have len := ordered.chosenA
    cases swap
    · change _≠s.getReg .x18+_ 
      exact buffers.apartA i (by omega) j (by change m=max m n at len;omega)
    · change _≠s.getReg .x19+_
      exact buffers.apartB i (by omega) j (by change n=max m n at len;omega)
  · rw [out,sizes,ordered.pointerB]
    intro i hi j hj
    have len := ordered.chosenB
    cases swap
    · change _≠s.getReg .x19+_
      exact buffers.apartB i (by omega) j (by change n=min m n at len;omega)
    · change _≠s.getReg .x18+_
      exact buffers.apartA i (by omega) j (by change m=min m n at len;omega)
  · rw [sizes,ordered.wordsA start s t m n sa adjusted sub swap result.memory]
    cases swap
    · exact source.digitsA
    · exact source.digitsB
  · rw [ordered.wordsB start s t m n sa adjusted sub swap result.memory]
    cases swap
    · exact source.digitsB
    · exact source.digitsA
  · rw [sizes];exact ordered.larger

theorem other_sign (sa sb sub swap : Bool) (operation : sub=(sa != sb)) :
    (if sub then !(if swap then sb else sa) else (if swap then sb else sa))=
      (if swap then sa else sb) := by
  cases sa <;> cases sb <;> cases sub <;> cases swap <;> simp at operation ⊢

theorem Ordered.meaning (start : Nat) (s t : State) (m n : Nat) (sa sb sub swap : Bool)
    (memory : t.mem=s.mem) (ordered : Ordered start s t m n sa sb sub swap) :
    Digit32Cell.signedValue (if swap then sb else sa) (t.readWords (t.getReg .x18) (min m n+(max m n-min m n)))+
      Digit32Cell.signedValue (if sub then !(if swap then sb else sa) else (if swap then sb else sa))
        (t.readWords (t.getReg .x19) (min m n))=
    Digit32Cell.signedValue sa (s.readWords (s.getReg .x18) m)+Digit32Cell.signedValue sb (s.readWords (s.getReg .x19) n) := by
  rw [sizes,ordered.wordsA start s t m n sa sb sub swap memory,
    ordered.wordsB start s t m n sa sb sub swap memory,other_sign sa sb sub swap ordered.operation]
  cases swap
  · rfl
  · exact Int.add_comm _ _

theorem cell_input_value (s : State) (pointer : Word) (len : Nat) (negative : Bool)
    (bound : len<2^64) (length : s.getMem (pointer-16)=BitVec.ofNat 64 len)
    (sign : s.getMem (pointer-8)=bitWord negative) :
    Digit32Cell.value s pointer=Digit32Cell.signedValue negative (s.readWords pointer len) := by
  rw [Digit32Cell.value,Digit32Cell.words,Digit32Cell.usedLength,length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  change Digit32Cell.signedValue (wordSign (s.getMem (pointer-8))) _=_
  rw [sign,wordSign_bitWord]

theorem input_meaning (whole : Image) (regions : Option MemoryRegions) (start : Nat) (subtract : Bool)
    (s : State) (m n : Nat) (sa sb : Bool) (source : Input whole regions start subtract s m n sa sb)
    (bound : max m n+1<2^64) :
    Digit32Cell.signedValue sa (s.readWords (s.getReg .x18) m)+
      Digit32Cell.signedValue (sb != subtract) (s.readWords (s.getReg .x19) n)=expected subtract s := by
  rw [expected,cell_input_value s (s.getReg .x18) m sa (by omega) source.lengthA source.signA,
    cell_input_value s (s.getReg .x19) n sb (by omega) source.lengthB source.signB]
  cases subtract <;> cases sb <;> simp [Digit32Cell.signedValue]
  omega

theorem zero_meaning (sa sb : Bool) (a b : List Word) (different : sa≠sb) (same : Digit32.value a=Digit32.value b) :
    Digit32Cell.signedValue sa a+Digit32Cell.signedValue sb b=0 := by
  cases sa <;> cases sb <;> simp [Digit32Cell.signedValue,same] at different ⊢


/-- Compose the actual finite dispatch with the complete arithmetic or zero body. -/
theorem from_dispatch (whole : Image) (regions : Option MemoryRegions) (start : Nat) (subtract : Bool)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (m n capacity : Nat) (sa sb : Bool)
    (source : Input whole regions start subtract s m n sa sb) (buffers : OutputInput whole regions s m n capacity)
    (dispatch : ∃t cycles,Cps whole regions s t cycles ∧ cycles≤6*max m n+61 ∧ Result start s t m n sa (sb != subtract)) :
    ∃target cycles,Outcome whole regions start s target capacity (max m n) cycles (expected subtract s) := by
  obtain ⟨t,cycles,before,bound,result⟩ := dispatch
  have out := result.output start s t m n sa (sb != subtract)
  have reserved : ∀r,r=.x1 ∨ r=.x29 ∨ r=.x30 → t.getReg r=s.getReg r := by
    intro r hr
    exact result.registers r (by rcases hr with rfl|rfl|rfl <;> simp [Reserved])
  rcases result.route with ordered|zero
  · obtain ⟨sub,swap,ordered⟩ := ordered
    have input := ordered.input whole regions start subtract sub swap s t m n capacity sa sb (sb != subtract) source buffers result
    have values := ordered.values whole regions start subtract sub swap s t m n capacity sa sb (sb != subtract) source buffers result
    have meaning := (ordered.meaning start s t m n sa (sb != subtract) sub swap result.memory).trans
      (input_meaning whole regions start subtract s m n sa sb source buffers.bound)
    have h := complete_regular sub whole regions start bounded placed s t (min m n) (max m n-min m n) capacity cycles
      (if swap then (sb != subtract) else sa) (expected subtract s)
      (by rw [sizes];exact buffers.fits) (by rw [sizes];exact bound) before result.memory out reserved input values meaning
    rw [sizes] at h
    exact ⟨_,_,h⟩
  · have zeroValue : expected subtract s=0 := (input_meaning whole regions start subtract s m n sa sb source buffers.bound).symm.trans
      (zero_meaning sa (sb != subtract) _ _ zero.2.1 zero.2.2)
    have write := buffers.writeOut 0 (by omega)
    have read := buffers.readOut 0 (by omega)
    simp only [Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] at write read
    have h := complete_equal whole regions start bounded placed s t (max m n) capacity cycles buffers.fits bound
      before result.memory out reserved zero.1 (result.saved.trans out.symm) buffers.room (by have := buffers.space;omega)
      write.1 read.1 write.2 buffers.lengthPermit buffers.signPermit buffers.lengthAligned buffers.signAligned
    rw [zeroValue]
    exact ⟨_,_,h⟩

end HermiteSVP.Lll.Digit32SignedAdd.Dispatch
