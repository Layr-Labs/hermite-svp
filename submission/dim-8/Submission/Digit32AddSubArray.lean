import Submission.Digit32AddSubExecution
import Submission.Digit32LoopMemory
import Submission.Digit32MemoryLists

namespace HermiteSVP.Lll.Digit32AddSubControl
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory SignedMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def Kind.array (kind : Kind) (us vs : List Word) (carryIn : Word) : List Word × Word := match kind with
  | .add => addBackDigits us vs carryIn | .sub => subDigits us vs carryIn
  | .addTail => addLong us [] carryIn | .subTail => subLong us [] carryIn

theorem array_cons (kind : Kind) (u v : Word) (us vs : List Word) (carryIn : Word) :
    kind.array (u::us) (v::vs) carryIn=
      let tail := kind.array us vs (kind.carry u v carryIn)
      (kind.out u v carryIn::tail.1,tail.2) := by cases kind <;> rfl

theorem array_ignoreB (kind : Kind) (us vs ws : List Word) (carryIn : Word)
    (tail : kind.binary=false) : kind.array us vs carryIn=kind.array us ws carryIn := by
  cases kind <;> simp only [Kind.binary] at tail
  · contradiction
  · contradiction
  · rfl
  · rfl

theorem array_length (kind : Kind) (us vs : List Word) (carryIn : Word)
    (sameLength : us.length=vs.length) : (kind.array us vs carryIn).1.length=us.length := by
  induction us generalizing vs carryIn with
  | nil =>
    have empty : vs=[] := by simpa using sameLength.symm
    subst vs
    cases kind <;> rfl
  | cons u us ih =>
    cases vs with
    | nil => simp at sameLength
    | cons v vs =>
      have same : us.length=vs.length := by simpa using sameLength
      rw [array_cons]
      simp only [List.length_cons,ih vs (kind.carry u v carryIn) same]

def result (kind : Kind) (s : State) (count : Nat) : List Word × Word :=
  kind.array (s.readWords (s.getReg .x18) count) (s.readWords (s.getReg .x19) count) (s.getReg .x11)

theorem result_length (kind : Kind) (s : State) (count : Nat) : (result kind s count).1.length=count := by
  rw [result,array_length _ _ _ _ (by simp [readWords_length]),readWords_length]

theorem round_readA (kind : Kind) (s : State) (count : Nat)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) (count+1)) :
    (round kind s).readWords ((round kind s).getReg .x18) count=s.readWords (s.getReg .x18+8) count := by
  rw [(round_pointers kind s).1,readWords_of_mem_eq _ _ (round_memory kind s)]
  apply readWords_setMem_frame
  intro i hi
  have distinct := (apart 0 (by omega) (i+1) (by omega)).symm
  simpa only [Digit32Loop.next_address,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using distinct

theorem round_readB (kind : Kind) (s : State) (count : Nat)
    (apart : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x19) (count+1)) :
    (round kind s).readWords ((round kind s).getReg .x19) count=s.readWords (s.getReg .x19+8) count := by
  rw [(round_pointers kind s).2.1,readWords_of_mem_eq _ _ (round_memory kind s)]
  apply readWords_setMem_frame
  intro i hi
  have distinct := (apart 0 (by omega) (i+1) (by omega)).symm
  simpa only [Digit32Loop.next_address,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using distinct

theorem result_tail (kind : Kind) (s : State) (count : Nat)
    (apartA : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) (count+1))
    (apartB : kind.binary=true → Digit32Loop.Separate (s.getReg .x20) (s.getReg .x19) (count+1)) :
    result kind (round kind s) count=
      kind.array (s.readWords (s.getReg .x18+8) count) (s.readWords (s.getReg .x19+8) count)
        (kind.carry (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x19)) (s.getReg .x11)) := by
  rw [result,round_readA kind s count apartA,round_carry]
  cases kind
  · rw [round_readB Kind.add s count (apartB rfl)]
  · rw [round_readB Kind.sub s count (apartB rfl)]
  · exact array_ignoreB .addTail _ _ _ _ rfl
  · exact array_ignoreB .subTail _ _ _ _ rfl

/-- Actual repeated loads, arithmetic and stores implement the list operation. -/
theorem repeat_effect (kind : Kind) (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apartA : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) count)
    (apartB : kind.binary=true → Digit32Loop.Separate (s.getReg .x20) (s.getReg .x19) count) :
    (repeatRounds kind count s).mem=(s.writeWords (s.getReg .x20) (result kind s count).1).mem ∧
    (repeatRounds kind count s).getReg .x11=(result kind s count).2 := by
  induction count generalizing s with
  | zero => cases kind <;> exact ⟨rfl,rfl⟩
  | succ count ih =>
    have nextNoWrap : ((round kind s).getReg .x20).toNat+8*count≤2^64 := by
      rw [(round_pointers kind s).2.2.1]
      exact Digit32Loop.nowrap_tail _ count nowrap
    have nextApartA : Digit32Loop.Separate ((round kind s).getReg .x20) ((round kind s).getReg .x18) count := by
      rw [(round_pointers kind s).2.2.1,(round_pointers kind s).1]
      exact Digit32Loop.Separate.tail _ _ count apartA
    have nextApartB : kind.binary=true → Digit32Loop.Separate ((round kind s).getReg .x20) ((round kind s).getReg .x19) count := by
      intro binary
      rw [(round_pointers kind s).2.2.1,(round_pointers kind s).2.1]
      exact Digit32Loop.Separate.tail _ _ count (apartB binary)
    have tail := ih (round kind s) nextNoWrap nextApartA nextApartB
    rw [result_tail kind s count apartA apartB,(round_pointers kind s).2.2.1] at tail
    unfold result
    rw [MachineState.readWords_succ,MachineState.readWords_succ,array_cons]
    constructor
    · rw [repeatRounds_succ,tail.1]
      exact Digit32Loop.writeWords_mem_eq _ _ (round_memory kind s) _ _
    · rw [repeatRounds_succ]
      exact tail.2

theorem repeat_array (kind : Kind) (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apartA : Digit32Loop.Separate (s.getReg .x20) (s.getReg .x18) count)
    (apartB : kind.binary=true → Digit32Loop.Separate (s.getReg .x20) (s.getReg .x19) count) :
    (repeatRounds kind count s).readWords (s.getReg .x20) count=(result kind s count).1 := by
  have equation := readWords_of_write_effect s (repeatRounds kind count s) (s.getReg .x20)
    (result kind s count).1 (repeat_effect kind count s nowrap apartA apartB).1
    (by simpa only [result_length] using nowrap)
  simpa only [result_length] using equation

end HermiteSVP.Lll.Digit32AddSubControl
