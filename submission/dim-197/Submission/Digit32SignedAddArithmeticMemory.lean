import Submission.Digit32SignedAddArithmeticControl
import Submission.Digit32MemoryLists

namespace HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory SignedMemory Digit32AddSubControl
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- Rectangular separation permits unequal initialized source lengths. -/
def Apart (out source : Word) (outCount sourceCount : Nat) : Prop :=
  ∀i<outCount,∀j<sourceCount,out+BitVec.ofNat 64 (8*i)≠source+BitVec.ofNat 64 (8*j)

theorem offset_add (base : Word) (i j : Nat) :
    (base+BitVec.ofNat 64 (8*i))+BitVec.ofNat 64 (8*j)=base+BitVec.ofNat 64 (8*(i+j)) := by
  rw [Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem Apart.restrict (out source : Word) (a b count : Nat) (apart : Apart out source a b)
    (ca : count≤a) (cb : count≤b) : Digit32Loop.Separate out source count := by
  intro i hi j hj
  exact apart i (by omega) j (by omega)

theorem Apart.offset (out source : Word) (a b i j count : Nat) (apart : Apart out source a b)
    (ca : i+count≤a) (cb : j+count≤b) :
    Digit32Loop.Separate (out+BitVec.ofNat 64 (8*i)) (source+BitVec.ofNat 64 (8*j)) count := by
  intro x hx y hy
  rw [offset_add,offset_add]
  exact apart (i+x) (by omega) (j+y) (by omega)

theorem nowrap_offset (base : Word) (i count : Nat) (nowrap : base.toNat+8*(i+count)≤2^64) :
    (base+BitVec.ofNat 64 (8*i)).toNat+8*count≤2^64 := by
  have le : (base+BitVec.ofNat 64 (8*i)).toNat≤base.toNat+8*i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left (Nat.mod_le _ _) _)
  omega

theorem repeat_read_frame (which : Kind) (count : Nat) (s : State) (base : Word) (len : Nat)
    (apart : Apart (s.getReg .x20) base count len) :
    (repeatRounds which count s).readWords base len=s.readWords base len := by
  apply readWords_of_frame
  intro j hj
  apply repeat_frame
  intro i hi
  exact (apart i hi j hj).symm

theorem repeat_read_offset (which : Kind) (count : Nat) (s : State) (base : Word) (i len : Nat)
    (apart : Apart (s.getReg .x20) base count (i+len)) :
    (repeatRounds which count s).readWords (base+BitVec.ofNat 64 (8*i)) len=
      s.readWords (base+BitVec.ofNat 64 (8*i)) len := by
  apply readWords_of_frame
  intro j hj
  apply repeat_frame
  intro k hk
  rw [offset_add]
  exact (apart k hk (i+j) (by omega)).symm

def common (subtract : Bool) (count : Nat) (s : State) : State := repeatRounds (kind subtract) count s
def tailStart (subtract : Bool) (count : Nat) (s : State) : State := bridged (common subtract count s)
def arithmetic (subtract : Bool) (count tail : Nat) (s : State) : State :=
  repeatRounds (tailKind subtract) tail (tailStart subtract count s)

theorem tailStart_memory (subtract : Bool) (count : Nat) (s : State) :
    (tailStart subtract count s).mem=(common subtract count s).mem := bridged_memory _

theorem tailStart_pointers (subtract : Bool) (count : Nat) (s : State) :
    (tailStart subtract count s).getReg .x18=s.getReg .x18+BitVec.ofNat 64 (8*count) ∧
    (tailStart subtract count s).getReg .x19=s.getReg .x19+BitVec.ofNat 64 (8*count) ∧
    (tailStart subtract count s).getReg .x20=s.getReg .x20+BitVec.ofNat 64 (8*count) := by
  have h := repeat_pointers (kind subtract) count s
  exact ⟨(bridged_register _ .x18 (by decide)).trans h.1,
    (bridged_register _ .x19 (by decide)).trans h.2.1,
    (bridged_register _ .x20 (by decide)).trans h.2.2⟩

theorem tailStart_register (subtract : Bool) (count : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11,.x18,.x19,.x20,.x21]) :
    (tailStart subtract count s).getReg r=s.getReg r := by
  have ne : r≠.x21 := by intro equal;subst r;simp at apart
  exact (bridged_register _ r ne).trans (repeat_register _ count s r apart)

theorem tailStart_carry (subtract : Bool) (count : Nat) (s : State) :
    (tailStart subtract count s).getReg .x11=(common subtract count s).getReg .x11 :=
  bridged_register _ .x11 (by decide)

theorem tailStart_counter (subtract : Bool) (count : Nat) (s : State) :
    (tailStart subtract count s).getReg .x21=s.getReg .x22 :=
  (bridged_counter _).trans (repeat_register _ count s .x22 (by decide))

theorem arithmetic_pointers (subtract : Bool) (count tail : Nat) (s : State) :
    (arithmetic subtract count tail s).getReg .x18=s.getReg .x18+BitVec.ofNat 64 (8*(count+tail)) ∧
    (arithmetic subtract count tail s).getReg .x19=s.getReg .x19+BitVec.ofNat 64 (8*(count+tail)) ∧
    (arithmetic subtract count tail s).getReg .x20=s.getReg .x20+BitVec.ofNat 64 (8*(count+tail)) := by
  have h := repeat_pointers (tailKind subtract) tail (tailStart subtract count s)
  have p := tailStart_pointers subtract count s
  exact ⟨h.1.trans ((congrArg (fun x => x+BitVec.ofNat 64 (8*tail)) p.1).trans (offset_add _ count tail)),
    h.2.1.trans ((congrArg (fun x => x+BitVec.ofNat 64 (8*tail)) p.2.1).trans (offset_add _ count tail)),
    h.2.2.trans ((congrArg (fun x => x+BitVec.ofNat 64 (8*tail)) p.2.2).trans (offset_add _ count tail))⟩

theorem arithmetic_register (subtract : Bool) (count tail : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11,.x18,.x19,.x20,.x21]) :
    (arithmetic subtract count tail s).getReg r=s.getReg r :=
  (repeat_register _ tail _ r apart).trans (tailStart_register subtract count s r apart)

theorem tail_result (subtract : Bool) (count tail : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*(count+tail)≤2^64)
    (apartA : Apart (s.getReg .x20) (s.getReg .x18) (count+tail) (count+tail))
    (apartB : Apart (s.getReg .x20) (s.getReg .x19) (count+tail) count) :
    result (tailKind subtract) (tailStart subtract count s) tail=
      long (kind subtract) (s.readWords (s.getReg .x18+BitVec.ofNat 64 (8*count)) tail) []
        (result (kind subtract) s count).2 := by
  have first := repeat_effect (kind subtract) count s (by omega)
    (Apart.restrict _ _ _ _ count apartA (by omega) (by omega))
    (fun _ => Apart.restrict _ _ _ _ count apartB (by omega) (by omega))
  have source := repeat_read_offset (kind subtract) count s (s.getReg .x18) count tail
    (fun i hi j hj => apartA i (by omega) j hj)
  change (common subtract count s).readWords (s.getReg .x18+BitVec.ofNat 64 (8*count)) tail=_ at source
  rw [result,(tailStart_pointers subtract count s).1,
    readWords_of_mem_eq _ _ (tailStart_memory subtract count s),source,
    tailStart_carry,show (common subtract count s).getReg .x11=(result (kind subtract) s count).2 from first.2]
  cases subtract <;> rfl

/-- The concrete common-prefix and zero-extended tail loops implement long addition/subtraction. -/
theorem arithmetic_effect (subtract : Bool) (count tail : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*(count+tail)≤2^64)
    (apartA : Apart (s.getReg .x20) (s.getReg .x18) (count+tail) (count+tail))
    (apartB : Apart (s.getReg .x20) (s.getReg .x19) (count+tail) count) :
    let answer := long (kind subtract) (s.readWords (s.getReg .x18) (count+tail))
      (s.readWords (s.getReg .x19) count) (s.getReg .x11)
    (arithmetic subtract count tail s).mem=(s.writeWords (s.getReg .x20) answer.1).mem ∧
    (arithmetic subtract count tail s).getReg .x11=answer.2 := by
  have first := repeat_effect (kind subtract) count s (by omega)
    (Apart.restrict _ _ _ _ count apartA (by omega) (by omega))
    (fun _ => Apart.restrict _ _ _ _ count apartB (by omega) (by omega))
  have p := tailStart_pointers subtract count s
  have nextNoWrap : ((tailStart subtract count s).getReg .x20).toNat+8*tail≤2^64 := by
    rw [p.2.2];exact nowrap_offset _ count tail nowrap
  have nextApart : Digit32Loop.Separate ((tailStart subtract count s).getReg .x20)
      ((tailStart subtract count s).getReg .x18) tail := by
    rw [p.2.2,p.1];exact Apart.offset _ _ _ _ count count tail apartA (by omega) (by omega)
  have last := repeat_effect (tailKind subtract) tail (tailStart subtract count s) nextNoWrap nextApart
    (by intro binary;cases subtract <;> simp [tailKind,Kind.binary] at binary)
  have answerEq := long_split (kind subtract) (s.readWords (s.getReg .x18) count)
    (s.readWords (s.getReg .x18+BitVec.ofNat 64 (8*count)) tail)
    (s.readWords (s.getReg .x19) count) (s.getReg .x11) (by simp only [readWords_length])
  rw [← Digit32MemoryLists.readWords_append] at answerEq
  change long _ _ _ _=((result (kind subtract) s count).1++_,_) at answerEq
  rw [tail_result subtract count tail s nowrap apartA apartB] at last
  dsimp only
  rw [answerEq]
  constructor
  · change (arithmetic subtract count tail s).mem=_
    rw [show (arithmetic subtract count tail s).mem=_ from last.1,p.2.2]
    have middle := (tailStart_memory subtract count s).trans first.1
    rw [Digit32Loop.writeWords_mem_eq _ _ middle]
    have append := congrArg MachineState.mem (Digit32MemoryLists.writeWords_append s (s.getReg .x20)
      (result (kind subtract) s count).1
      (long (kind subtract) (s.readWords (s.getReg .x18+BitVec.ofNat 64 (8*count)) tail) []
        (result (kind subtract) s count).2).1)
    rw [result_length] at append
    exact append.symm
  · exact last.2

end HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
