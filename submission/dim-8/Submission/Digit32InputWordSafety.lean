import Submission.Digit32InputWord

set_option autoImplicit false
set_option maxHeartbeats 700000
namespace HermiteSVP.Lll.Digit32InputWord
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

structure Access (whole : Image) (regions : Option MemoryRegions) (s : State) : Prop where
  read : MemoryCopy.allows regions whole (s.getReg .x18) false=true
  readAligned : accessValid (s.getReg .x18) 8=true
  write : ∀ offset∈[0,8,16],MemoryCopy.allows regions whole (s.getReg .x20-BitVec.ofNat 64 offset) true=true
  writeAligned : ∀ offset∈[0,8,16],accessValid (s.getReg .x20-BitVec.ofNat 64 offset) 8=true

private theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (read : MemoryCopy.allows regions whole (s.getReg .x18) false=true)
    (aligned : accessValid (s.getReg .x18) 8=true) :
    instructionMemoryAllowed regions whole s (.base (.LD .x10 .x18 0))=true ∧
    ordinaryStep s (.base (.LD .x10 .x18 0))=some (execInstrBr s (.LD .x10 .x18 0)) := by
  constructor
  · cases regions <;> simpa [instructionMemoryAllowed,memAccess,MemoryCopy.allows,signExtend12] using read
  · change (if accessValid (s.getReg .x18+signExtend12 0) 8 then some _ else none)=_
    simpa [signExtend12,aligned]

private theorem store_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (source : Reg) (offset : BitVec 12)
    (write : MemoryCopy.allows regions whole (s.getReg .x20+signExtend12 offset) true=true)
    (aligned : accessValid (s.getReg .x20+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions whole s (.base (.SD .x20 source offset))=true ∧
    ordinaryStep s (.base (.SD .x20 source offset))=some (execInstrBr s (.SD .x20 source offset)) := by
  constructor
  · cases regions <;> exact write
  · change (if accessValid (s.getReg .x20+signExtend12 offset) 8 then some _ else none)=_
    rw [aligned]
    rfl

theorem safe (whole : Image) (regions : Option MemoryRegions) (s : State) (access : Access whole regions s) :
    Safe whole regions block s := by
  have h0 := load_ok whole regions s access.read access.readAligned
  let t1 := execInstrBr s (.LD .x10 .x18 0)
  have h1 := FixedMemorySafety.pure_ok whole regions t1 (.SRLI .x11 .x10 63) rfl
  let t2 := execInstrBr t1 (.SRLI .x11 .x10 63)
  have h2 := FixedMemorySafety.pure_ok whole regions t2 (.SUB .x12 .x0 .x11) rfl
  let t3 := execInstrBr t2 (.SUB .x12 .x0 .x11)
  have h3 := FixedMemorySafety.pure_ok whole regions t3 (.XOR .x13 .x10 .x12) rfl
  let t4 := execInstrBr t3 (.XOR .x13 .x10 .x12)
  have h4 := FixedMemorySafety.pure_ok whole regions t4 (.SUB .x13 .x13 .x12) rfl
  let t5 := execInstrBr t4 (.SUB .x13 .x13 .x12)
  have p5 : t5.getReg .x20=s.getReg .x20 := rfl
  have h5 := store_ok whole regions t5 .x13 0
    (by rw [p5];simpa [signExtend12] using access.write 0 (by simp))
    (by rw [p5];simpa [signExtend12] using access.writeAligned 0 (by simp))
  let t6 := execInstrBr t5 (.SD .x20 .x13 0)
  have p6 : t6.getReg .x20=s.getReg .x20 := rfl
  have minus8 : s.getReg .x20+signExtend12 (-8 : BitVec 12)=s.getReg .x20-BitVec.ofNat 64 8 := by
    rw [BitVec.sub_eq_add_neg];rfl
  have h6 := store_ok whole regions t6 .x11 (-8)
    (by rw [p6,minus8];exact access.write 8 (by simp))
    (by rw [p6,minus8];exact access.writeAligned 8 (by simp))
  let t7 := execInstrBr t6 (.SD .x20 .x11 (-8))
  have h7 := FixedMemorySafety.pure_ok whole regions t7 (.ADDI .x14 .x0 1) rfl
  let t8 := execInstrBr t7 (.ADDI .x14 .x0 1)
  have p8 : t8.getReg .x20=s.getReg .x20 := rfl
  have minus16 : s.getReg .x20+signExtend12 (-16 : BitVec 12)=s.getReg .x20-BitVec.ofNat 64 16 := by
    rw [BitVec.sub_eq_add_neg];rfl
  have h8 := store_ok whole regions t8 .x14 (-16)
    (by rw [p8,minus16];exact access.write 16 (by simp))
    (by rw [p8,minus16];exact access.writeAligned 16 (by simp))
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,True.intro⟩

theorem callable (whole : Image) (start : Nat) (bounded : start+9<2^40)
    (placed : ∀ i<9,whole.code[start+i]?=image.code[i]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (regions : Option MemoryRegions)
    (access : Access whole regions s) (capacity : Nat) (room : 0<capacity)
    (small : (word s).abs.toNat<Digit32.base) :
    (∀ fuel,execute whole (9+fuel) s regions=(execute whole fuel (state s) regions).charge 9) ∧
    Digit32Cell.value (state s) (s.getReg .x20)=(word s).toInt ∧
    Digit32Cell.Valid (state s) (s.getReg .x20) capacity ∧
    (state s).pc=BitVec.ofNat 64 (4096+4*(start+9)) ∧
    (∀ r,r∉[.x10,.x11,.x12,.x13,.x14] → (state s).getReg r=s.getReg r) := by
  refine ⟨fun fuel => run_at whole start bounded placed s pc fuel regions (safe whole regions s access),
    state_value s,state_valid s capacity room small,?_,state_register s⟩
  rw [state_pc,pc]
  bv_omega

end HermiteSVP.Lll.Digit32InputWord

#print axioms HermiteSVP.Lll.Digit32InputWord.safe
#print axioms HermiteSVP.Lll.Digit32InputWord.callable
