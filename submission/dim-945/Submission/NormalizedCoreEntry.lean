import Submission.NormalizedEntryExecution
import Submission.NormalizedQuotientSafety

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedCoreEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution Digit32
open Digit32MemorySplice NormalizedBufferInvariant

structure Registers (s : State) (u v q : Word) (n m : Nat) : Prop where
  numerator : s.getReg .x18=u
  divisor : s.getReg .x19=v
  quotient : s.getReg .x20=q
  numeratorLength : s.getReg .x21=BitVec.ofNat 64 n
  divisorLength : s.getReg .x22=BitVec.ofNat 64 m

theorem state_read (s : State) (address : Word) (count : Nat) :
    (NormalizedEntry.state s).readWords address count=s.readWords address count :=
  LimbMemory.readWords_of_mem_eq _ _ (NormalizedEntry.state_memory s) _ _

theorem state_mem (s : State) (address : Word) :
    (NormalizedEntry.state s).getMem address=s.getMem address :=
  congrArg (fun mem => mem address) (NormalizedEntry.state_memory s)

theorem high_address {s : State} {u v q : Word} {n m : Nat} (registers : Registers s u v q n m) :
    NormalizedEntry.highAddress s=atOffset v m := by
  rw [NormalizedEntry.highAddress,registers.divisorLength,registers.divisor,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 m*BitVec.ofNat 64 8+v=atOffset v m
  rw [← BitVec.ofNat_mul,Nat.mul_comm m 8,BitVec.add_comm]
  rfl

theorem previous_address {s : State} {u v q : Word} {n m : Nat}
    (registers : Registers s u v q n m) (positive : 0<m) :
    NormalizedEntry.highAddress s+signExtend12 (-8 : BitVec 12)=atOffset v (m-1) := by
  rw [high_address registers]
  have index : 8*m=8*(m-1)+8 := by omega
  rw [atOffset,index,BitVec.ofNat_add,← BitVec.add_assoc]
  change ((v+BitVec.ofNat 64 (8*(m-1)))+8#64)+(-8#64)=_
  rw [BitVec.add_assoc,show (8#64)+(-8#64)=0#64 by decide,BitVec.add_zero]
  rfl

theorem previous_two_address {s : State} {u v q : Word} {n m : Nat}
    (registers : Registers s u v q n m) (two : 2≤m) :
    NormalizedEntry.highAddress s+signExtend12 (-16 : BitVec 12)=atOffset v (m-2) := by
  rw [high_address registers]
  have index : 8*m=8*(m-2)+16 := by omega
  rw [atOffset,index,BitVec.ofNat_add,← BitVec.add_assoc]
  change ((v+BitVec.ofNat 64 (8*(m-2)))+16#64)+(-16#64)=_
  rw [BitVec.add_assoc,show (16#64)+(-16#64)=0#64 by decide,BitVec.add_zero]
  rfl

theorem length_difference {s : State} {u v q : Word} {n m : Nat}
    (registers : Registers s u v q n m) (ordered : m≤n) :
    s.getReg .x21-s.getReg .x22=BitVec.ofNat 64 (n-m) := by
  rw [registers.numeratorLength,registers.divisorLength]
  have split : n=(n-m)+m := by omega
  conv_lhs => rw [split,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem not_single {s : State} {u v q : Word} {n m : Nat}
    (registers : Registers s u v q n m) (two : 2≤m) (fit : m<2^64) :
    ¬NormalizedEntry.single s=true := by
  rw [NormalizedEntry.single,beq_iff_eq,registers.divisorLength]
  intro same
  have values := congrArg BitVec.toNat same
  have one : m=1 := by
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,show (1:Word).toNat=1 from rfl] using values
  omega

theorem not_single_two {s : State} {u v q : Word} {n m : Nat}
    (registers : Registers s u v q n m) (positive : 0<m)
    (more : ¬NormalizedEntry.single s=true) : 2≤m := by
  by_contra! small
  have one : m=1 := by omega
  apply more
  simp [NormalizedEntry.single,registers.divisorLength,one]

theorem header {s : State} {u v q : Word} {n m : Nat}
    (registers : Registers s u v q n m) (positive : 0<m) (ordered : m≤n) (fit : m<2^64)
    (normalized : base/2≤(s.getMem (atOffset v (m-1))).toNat) :
    Header (NormalizedEntry.state s) u v q m (n-m+1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [NormalizedEntry.state_reserved s .x19 (by simp)];exact registers.divisor
  · rw [NormalizedEntry.state_qbase];exact registers.quotient
  · rw [NormalizedEntry.state_reserved s .x22 (by simp)];exact registers.divisorLength
  · exact NormalizedEntry.state_mask s
  · rw [NormalizedEntry.state_top,previous_address registers positive,state_mem]
  · intro two
    rw [NormalizedEntry.state_next,ite_eq_right (not_single registers two fit),previous_two_address registers two,state_mem]
  · rw [NormalizedEntry.state_top,previous_address registers positive];exact normalized
  · intro _
    rw [NormalizedEntry.state_count,length_difference registers ordered,Nat.add_sub_cancel]
  · intro _
    rw [NormalizedEntry.state_window,length_difference registers ordered,registers.numerator,
      Nat.add_sub_cancel,BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 (n-m)*BitVec.ofNat 64 8+u=atOffset u (n-m)
    rw [← BitVec.ofNat_mul,Nat.mul_comm (n-m) 8,BitVec.add_comm]
    rfl

theorem initial {s : State} {u v q : Word} {n m : Nat}
    (layout : Layout u v q m (n-m+1)) (registers : Registers s u v q n m) (ordered : m≤n)
    (uDigits : Digits (s.readWords u (n+1))) (vDigits : Digits (s.readWords v m))
    (qDigits : Digits (s.readWords q (n-m+1))) (qZero : value (s.readWords q (n-m+1))=0)
    (normalized : base/2≤(s.getMem (atOffset v (m-1))).toNat)
    (bound : value (s.readWords u (n+1))<value (s.readWords v m)*base^(n-m+1)) :
    Invariant (NormalizedEntry.state s) u v q m (n-m+1) (n-m+1)
      (value (s.readWords u (n+1))) (value (s.readWords v m)) := by
  have size : m+(n-m+1)=n+1 := by omega
  have entryHeader := header registers layout.mPositive ordered (by have h := layout.vFits;omega) normalized
  have result := Invariant.initial entryHeader
    (by rw [state_read,size];exact uDigits)
    (by rw [state_read];exact vDigits)
    (by rw [state_read];exact qDigits)
    (by rw [state_read];exact qZero)
    (by rw [state_read,state_read,size];exact bound)
  simpa only [state_read,size] using result

private theorem load_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (rd rs : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) false=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions image s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

theorem block_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (permit : MemoryCopy.allows regions image (NormalizedEntry.highAddress s+signExtend12 (-8 : BitVec 12)) false=true)
    (align : accessValid (NormalizedEntry.highAddress s+signExtend12 (-8 : BitVec 12)) 8=true) :
    Safe image regions NormalizedEntry.block s := by
  let s1 := execInstrBr s (.SUB .x23 .x21 .x22)
  let s2 := execInstrBr s1 (.SLLI .x24 .x23 3)
  let s3 := execInstrBr s2 (.ADD .x24 .x24 .x18)
  let s4 := execInstrBr s3 (.ADDI .x21 .x20 0)
  let s5 := execInstrBr s4 (.ADDI .x25 .x0 (-1))
  let s6 := execInstrBr s5 (.SRLI .x25 .x25 32)
  let s7 := execInstrBr s6 (.SLLI .x31 .x22 3)
  let s8 := execInstrBr s7 (.ADD .x31 .x31 .x19)
  let s9 := execInstrBr s8 (.LD .x27 .x31 (-8))
  let s10 := execInstrBr s9 (.ADDI .x28 .x0 0)
  have h0 := FixedMemorySafety.pure_ok image regions s (.SUB .x23 .x21 .x22) rfl
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.SLLI .x24 .x23 3) rfl
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.ADD .x24 .x24 .x18) rfl
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.ADDI .x21 .x20 0) rfl
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.ADDI .x25 .x0 (-1)) rfl
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.SRLI .x25 .x25 32) rfl
  have h6 := FixedMemorySafety.pure_ok image regions s6 (.SLLI .x31 .x22 3) rfl
  have h7 := FixedMemorySafety.pure_ok image regions s7 (.ADD .x31 .x31 .x19) rfl
  have pointer : s8.getReg .x31=NormalizedEntry.highAddress s := rfl
  have h8 := load_ok image regions s8 .x27 .x31 (-8)
    (by rw [pointer];exact permit) (by rw [pointer];exact align)
  have h9 := FixedMemorySafety.pure_ok image regions s9 (.ADDI .x28 .x0 0) rfl
  have h10 := FixedMemorySafety.pure_ok image regions s10 (.ADDI .x2 .x0 1) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,True.intro⟩

theorem safe {image : Image} {regions : Option MemoryRegions} {s : State}
    {u v q : Word} {n m : Nat} (registers : Registers s u v q n m) (positive : 0<m)
    (divisor : ∀ i<m, NormalizedQuotientSafety.Read image regions (atOffset v i)) :
    Safe image regions NormalizedEntry.block s ∧
    (¬NormalizedEntry.single s=true →
      MemoryCopy.allows regions image (NormalizedEntry.highAddress s+signExtend12 (-16 : BitVec 12)) false=true ∧
      accessValid (NormalizedEntry.highAddress s+signExtend12 (-16 : BitVec 12)) 8=true) := by
  constructor
  · apply block_safe
    · rw [previous_address registers positive];exact (divisor (m-1) (by omega)).1
    · rw [previous_address registers positive];exact (divisor (m-1) (by omega)).2
  · intro more
    have two := not_single_two registers positive more
    rw [previous_two_address registers two]
    exact divisor (m-2) (by omega)

end HermiteSVP.Lll.NormalizedCoreEntry
