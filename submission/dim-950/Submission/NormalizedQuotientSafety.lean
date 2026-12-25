import Submission.NormalizedBufferInvariant
import Submission.NormalizedQuotientExecution

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.NormalizedQuotientSafety
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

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

private theorem store_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (rs rt : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) true=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions image s (.base (.SD rs rt offset))=true ∧
    ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

theorem correction_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (permit : MemoryCopy.allows regions image (s.getReg .x31+signExtend12 (-16 : BitVec 12)) false=true)
    (align : accessValid (s.getReg .x31+signExtend12 (-16 : BitVec 12)) 8=true) :
    Safe image regions NormalizedCorrection.testBlock s := by
  let s1 := execInstrBr s (.MUL .x2 .x10 .x28)
  let s2 := execInstrBr s1 (.SLLI .x3 .x26 32)
  let s3 := execInstrBr s2 (.LD .x4 .x31 (-16))
  have h0 := FixedMemorySafety.pure_ok image regions s (.MUL .x2 .x10 .x28) rfl
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.SLLI .x3 .x26 32) rfl
  have p2 : s2.getReg .x31=s.getReg .x31 := rfl
  have h2 := load_ok image regions s2 .x4 .x31 (-16)
    (by rw [p2];simpa [signExtend12] using permit)
    (by rw [p2];simpa [signExtend12] using align)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.OR .x3 .x3 .x4) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,True.intro⟩

theorem setup_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (permit : MemoryCopy.allows regions image (NormalizedRound.quotientAddress s) true=true)
    (align : accessValid (NormalizedRound.quotientAddress s) 8=true) :
    Safe image regions NormalizedRound.setupBlock s := by
  let s1 := execInstrBr s (.SLLI .x2 .x23 3)
  let s2 := execInstrBr s1 (.ADD .x2 .x2 .x21)
  let s3 := execInstrBr s2 (.SD .x2 .x10 0)
  let s4 := execInstrBr s3 (.ADDI .x18 .x19 0)
  let s5 := execInstrBr s4 (.ADDI .x20 .x24 0)
  let s6 := execInstrBr s5 (.ADDI .x11 .x0 0)
  have h0 := FixedMemorySafety.pure_ok image regions s (.SLLI .x2 .x23 3) rfl
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.ADD .x2 .x2 .x21) rfl
  have p2 : s2.getReg .x2=NormalizedRound.quotientAddress s := rfl
  have h2 := store_ok image regions s2 .x2 .x10 0
    (by rw [p2];simpa [signExtend12] using permit)
    (by rw [p2];simpa [signExtend12] using align)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.ADDI .x18 .x19 0) rfl
  have h4 := FixedMemorySafety.pure_ok image regions s4 (.ADDI .x20 .x24 0) rfl
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.ADDI .x11 .x0 0) rfl
  have h6 := FixedMemorySafety.pure_ok image regions s6 (.ADDI .x26 .x22 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,True.intro⟩

theorem top_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (read : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (write : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (align : accessValid (s.getReg .x20) 8=true) :
    Safe image regions NormalizedRound.topBlock s := by
  let s1 := execInstrBr s (.LD .x2 .x20 0)
  let s2 := execInstrBr s1 (.SLTU .x3 .x2 .x11)
  let s3 := execInstrBr s2 (.SUB .x4 .x2 .x11)
  let s4 := execInstrBr s3 (.AND .x4 .x4 .x25)
  have p0 : s.getReg .x20=s.getReg .x20 := rfl
  have h0 := load_ok image regions s .x2 .x20 0
    (by simpa [signExtend12] using read)
    (by simpa [signExtend12] using align)
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.SLTU .x3 .x2 .x11) rfl
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.SUB .x4 .x2 .x11) rfl
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.AND .x4 .x4 .x25) rfl
  have p4 : s4.getReg .x20=s.getReg .x20 := rfl
  have h4 := store_ok image regions s4 .x20 .x4 0
    (by rw [p4];simpa [signExtend12] using write)
    (by rw [p4];simpa [signExtend12] using align)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,True.intro⟩

theorem negative_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (read : MemoryCopy.allows regions image (NormalizedRound.quotientAddress s) false=true)
    (write : MemoryCopy.allows regions image (NormalizedRound.quotientAddress s) true=true)
    (align : accessValid (NormalizedRound.quotientAddress s) 8=true) :
    Safe image regions NormalizedRound.negativeBlock s := by
  let s1 := execInstrBr s (.SLLI .x2 .x23 3)
  let s2 := execInstrBr s1 (.ADD .x2 .x2 .x21)
  let s3 := execInstrBr s2 (.LD .x10 .x2 0)
  let s4 := execInstrBr s3 (.ADDI .x10 .x10 (-1))
  let s5 := execInstrBr s4 (.SD .x2 .x10 0)
  let s6 := execInstrBr s5 (.ADDI .x18 .x19 0)
  let s7 := execInstrBr s6 (.ADDI .x20 .x24 0)
  let s8 := execInstrBr s7 (.ADDI .x11 .x0 0)
  have h0 := FixedMemorySafety.pure_ok image regions s (.SLLI .x2 .x23 3) rfl
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.ADD .x2 .x2 .x21) rfl
  have p2 : s2.getReg .x2=NormalizedRound.quotientAddress s := rfl
  have h2 := load_ok image regions s2 .x10 .x2 0
    (by rw [p2];simpa [signExtend12] using read)
    (by rw [p2];simpa [signExtend12] using align)
  have h3 := FixedMemorySafety.pure_ok image regions s3 (.ADDI .x10 .x10 (-1)) rfl
  have p4 : s4.getReg .x2=NormalizedRound.quotientAddress s := rfl
  have h4 := store_ok image regions s4 .x2 .x10 0
    (by rw [p4];simpa [signExtend12] using write)
    (by rw [p4];simpa [signExtend12] using align)
  have h5 := FixedMemorySafety.pure_ok image regions s5 (.ADDI .x18 .x19 0) rfl
  have h6 := FixedMemorySafety.pure_ok image regions s6 (.ADDI .x20 .x24 0) rfl
  have h7 := FixedMemorySafety.pure_ok image regions s7 (.ADDI .x11 .x0 0) rfl
  have h8 := FixedMemorySafety.pure_ok image regions s8 (.ADDI .x26 .x22 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,True.intro⟩

theorem finish_safe (image : Image) (regions : Option MemoryRegions) (s : State)
    (read : MemoryCopy.allows regions image (s.getReg .x20) false=true)
    (write : MemoryCopy.allows regions image (s.getReg .x20) true=true)
    (align : accessValid (s.getReg .x20) 8=true) :
    Safe image regions NormalizedRound.finishBlock s := by
  let s1 := execInstrBr s (.LD .x2 .x20 0)
  let s2 := execInstrBr s1 (.ADD .x2 .x2 .x11)
  let s3 := execInstrBr s2 (.AND .x2 .x2 .x25)
  have p0 : s.getReg .x20=s.getReg .x20 := rfl
  have h0 := load_ok image regions s .x2 .x20 0
    (by simpa [signExtend12] using read)
    (by simpa [signExtend12] using align)
  have h1 := FixedMemorySafety.pure_ok image regions s1 (.ADD .x2 .x2 .x11) rfl
  have h2 := FixedMemorySafety.pure_ok image regions s2 (.AND .x2 .x2 .x25) rfl
  have p3 : s3.getReg .x20=s.getReg .x20 := rfl
  have h3 := store_ok image regions s3 .x20 .x2 0
    (by rw [p3];simpa [signExtend12] using write)
    (by rw [p3];simpa [signExtend12] using align)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,True.intro⟩

def Read (image : Image) (regions : Option MemoryRegions) (address : Word) : Prop :=
  MemoryCopy.allows regions image address false=true ∧ accessValid address 8=true

def ReadWrite (image : Image) (regions : Option MemoryRegions) (address : Word) : Prop :=
  MemoryCopy.allows regions image address false=true ∧
  MemoryCopy.allows regions image address true=true ∧ accessValid address 8=true

structure Window (image : Image) (regions : Option MemoryRegions) (s : State) (m : Nat) : Prop where
  numerator : ∀ i ≤ m, ReadWrite image regions (s.getReg .x24+BitVec.ofNat 64 (8*i))
  divisor : ∀ i < m, Read image regions (s.getReg .x19+BitVec.ofNat 64 (8*i))
  quotient : ReadWrite image regions (NormalizedRound.quotientAddress s)

theorem not_single_two (s : State) (m : Nat) (positive : 0<m)
    (count : s.getReg .x22=BitVec.ofNat 64 m) (nonsingle : ¬NormalizedPrefix.single s=true) : 2≤m := by
  by_contra! small
  have one : m=1 := by omega
  apply nonsingle
  rw [NormalizedPrefix.single_iff,count,one]
  rfl

theorem Window.access {image : Image} {regions : Option MemoryRegions} {s : State} {m : Nat}
    (permitted : Window image regions s m) (positive : 0<m)
    (count : s.getReg .x22=BitVec.ofNat 64 m) : NormalizedQuotient.Access image regions s m := by
  have high := permitted.numerator m le_rfl
  have low := permitted.numerator (m-1) (by omega)
  have prefixQ := NormalizedPrefixInputMemory.prefix_quotientAddress s
  have prefixU := NormalizedPrefix.state_reserved s .x24 (by decide)
  have multPointer : (NormalizedRound.multiplied (NormalizedPrefix.state s) m).getReg .x20=
      s.getReg .x24+BitVec.ofNat 64 (8*m) := by
    rw [NormalizedRoundMemory.multiplied_pointer,prefixU]
    rfl
  have backPointer : (NormalizedRound.addedBack
      (NormalizedRound.topBranch (NormalizedRound.topState
        (NormalizedRound.multiplied (NormalizedPrefix.state s) m))) m).getReg .x20=
      s.getReg .x24+BitVec.ofNat 64 (8*m) := by
    rw [NormalizedRoundMemory.added_pointer,prefixU]
    rfl
  have branchQ : NormalizedRound.quotientAddress
      (NormalizedRound.topBranch (NormalizedRound.topState
        (NormalizedRound.multiplied (NormalizedPrefix.state s) m)))=NormalizedRound.quotientAddress s := by
    rw [NormalizedRoundMemory.branch_quotientAddress,prefixQ]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply NormalizedEstimate.prepare_safe
    · rw [NormalizedPrefixInputMemory.pair_address s m count];exact high.1
    · rw [NormalizedPrefixInputMemory.pair_previous s m count positive];exact low.1
    · rw [NormalizedPrefixInputMemory.pair_address s m count];exact high.2.2
    · rw [NormalizedPrefixInputMemory.pair_previous s m count positive];exact low.2.2
  · intro nonsingle _
    have two := not_single_two s m positive count nonsingle
    have lower := permitted.numerator (m-2) (by omega)
    apply correction_safe
    · rw [NormalizedCorrection.branch_getReg,NormalizedPrefix.branched_address,
        NormalizedPrefixInputMemory.pair_previous_two s m count two]
      exact lower.1
    · rw [NormalizedCorrection.branch_getReg,NormalizedPrefix.branched_address,
        NormalizedPrefixInputMemory.pair_previous_two s m count two]
      exact lower.2.2
  · intro nonsingle _ _
    have two := not_single_two s m positive count nonsingle
    have lower := permitted.numerator (m-2) (by omega)
    have address : (NormalizedCorrection.firstState (NormalizedPrefix.firstCorrection s) 32).getReg .x31=
        NormalizedEstimate.pairAddress s := by
      rw [NormalizedCorrection.branch_getReg,NormalizedPrefix.firstCorrection,
        NormalizedCorrection.state_reserved _ _ .x31 (by decide),NormalizedPrefix.branched_address]
    apply correction_safe
    · rw [address,NormalizedPrefixInputMemory.pair_previous_two s m count two];exact lower.1
    · rw [address,NormalizedPrefixInputMemory.pair_previous_two s m count two];exact lower.2.2
  · intro i hi
    have u := permitted.numerator i (by omega)
    have v := permitted.divisor i hi
    exact ⟨v.1,u.1,u.2.1,v.2,u.2.2⟩
  · apply setup_safe
    · rw [prefixQ];exact permitted.quotient.2.1
    · rw [prefixQ];exact permitted.quotient.2.2
  · apply top_safe
    · rw [multPointer];exact high.1
    · rw [multPointer];exact high.2.1
    · rw [multPointer];exact high.2.2
  · intro _
    apply negative_safe
    · rw [branchQ];exact permitted.quotient.1
    · rw [branchQ];exact permitted.quotient.2.1
    · rw [branchQ];exact permitted.quotient.2.2
  · intro _
    apply finish_safe
    · rw [backPointer];exact high.1
    · rw [backPointer];exact high.2.1
    · rw [backPointer];exact high.2.2

structure Buffers (image : Image) (regions : Option MemoryRegions) (u v q : Word) (m k : Nat) : Prop where
  numerator : ∀ i < m+k, ReadWrite image regions (Digit32MemorySplice.atOffset u i)
  divisor : ∀ i < m, Read image regions (Digit32MemorySplice.atOffset v i)
  quotient : ∀ i < k, ReadWrite image regions (Digit32MemorySplice.atOffset q i)

theorem Buffers.window {image : Image} {regions : Option MemoryRegions} {s : State}
    {u v q : Word} {m k j : Nat} (buffers : Buffers image regions u v q m k)
    (header : NormalizedBufferInvariant.Header s u v q m (j+1)) (inside : j<k) :
    Window image regions s m := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [header.window (by omega),Nat.add_sub_cancel]
    change ReadWrite image regions (Digit32MemorySplice.atOffset (Digit32MemorySplice.atOffset u j) i)
    rw [Digit32MemorySplice.offset_add]
    exact buffers.numerator (j+i) (by omega)
  · intro i hi
    rw [header.divisor]
    exact buffers.divisor i hi
  · rw [header.quotientAddress]
    exact buffers.quotient j inside

theorem Buffers.access {image : Image} {regions : Option MemoryRegions} {s : State}
    {u v q : Word} {m k j : Nat} (buffers : Buffers image regions u v q m k)
    (header : NormalizedBufferInvariant.Header s u v q m (j+1)) (positive : 0<m) (inside : j<k) :
    NormalizedQuotient.Access image regions s m :=
  (buffers.window header inside).access positive header.dimension

end HermiteSVP.Lll.NormalizedQuotientSafety
