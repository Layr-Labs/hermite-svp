import Submission.Digit32CompareMath
import Submission.FixedMemorySafety
import Submission.SignedControl

/-! A sign test valid even for a canonical cell carrying negative zero.
The first digit is always used, and no padding is read. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellNegative64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

def block : List Instr := [
  .LD .x2 .x20 (-8),.LD .x3 .x20 (-16),.ADDI .x3 .x3 (-1),.LD .x4 .x20 0,
  .OR .x3 .x3 .x4,.SLTU .x3 .x0 .x3,.AND .x2 .x2 .x3]
def image : Image := {code := [0xff8a3103,0xff0a3183,0xfff18193,0xa3203,0x41e1b3,0x3031b3,0x317133],data := []}
def state (s : State) : State := runBlock block s
def reads (s : State) : State := runBlock [.LD .x2 .x20 (-8),.LD .x3 .x20 (-16),.ADDI .x3 .x3 (-1),.LD .x4 .x20 0] s
def bits (s : State) : State := runBlock [.OR .x3 .x3 .x4,.SLTU .x3 .x0 .x3,.AND .x2 .x2 .x3] s
def marker (s : State) (pointer : Word) : Word := (s.getMem (pointer-16)-1) ||| s.getMem pointer
def resultWord (s : State) (pointer : Word) : Word :=
  s.getMem (pointer-8) &&& (if 0<(marker s pointer).toNat then 1 else 0)

theorem decode : image.code.map decodeInstruction=block.map (some ∘ Instruction.base) := rfl
theorem state_memory (s : State) : (state s).mem=s.mem := rfl
theorem state_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4]) :
    (state s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl
theorem state_pc (s : State) : (state s).pc=s.pc+28 :=
  block_pc block (SignedControl.advances_of_all _ (by rfl)) s

theorem state_split (s : State) : state s=bits (reads s) := rfl
theorem bits_result (s : State) :
    (bits s).getReg .x2=s.getReg .x2 &&& (if (0#64).ult (s.getReg .x3 ||| s.getReg .x4) then 1 else 0) := rfl
theorem reads_sign (s : State) : (reads s).getReg .x2=s.getMem (s.getReg .x20+signExtend12 (-8 : BitVec 12)) := rfl
theorem reads_count (s : State) : (reads s).getReg .x3=s.getMem (s.getReg .x20+signExtend12 (-16 : BitVec 12))+signExtend12 (-1 : BitVec 12) := rfl
theorem reads_digit (s : State) : (reads s).getReg .x4=s.getMem (s.getReg .x20+signExtend12 (0 : BitVec 12)) := rfl

theorem state_result (s : State) : (state s).getReg .x2=resultWord s (s.getReg .x20) := by
  rw [state_split,bits_result,reads_sign,reads_count,reads_digit]
  have minus8 (w : Word) : w+signExtend12 (-8 : BitVec 12)=w-8 := by rw [BitVec.sub_eq_add_neg];rfl
  have minus16 (w : Word) : w+signExtend12 (-16 : BitVec 12)=w-16 := by rw [BitVec.sub_eq_add_neg];rfl
  have minus1 (w : Word) : w+signExtend12 (-1 : BitVec 12)=w-1 := by rw [BitVec.sub_eq_add_neg];rfl
  rw [minus8,minus16,minus1]
  simp only [show signExtend12 (0 : BitVec 12)=(0#64) from rfl,BitVec.add_zero]
  simp only [resultWord,marker,BitVec.ult_iff_toNat_lt,BitVec.toNat_zero]
  rfl

theorem magnitude_zero (s : State) (pointer : Word) (capacity : Nat)
    (valid : Digit32Cell.Valid s pointer capacity) :
    Digit32.value (Digit32Cell.words s pointer)=0 ↔
      Digit32Cell.usedLength s pointer=1 ∧ s.getMem pointer=0 := by
  constructor
  · intro zero
    have words : Digit32Cell.words s pointer=[0] := by
      rcases valid.canonical with empty|⟨nonempty,last⟩
      · exact empty
      · have lower := Digit32CompareMath.nonzero_last_lower _ nonempty last
        have positive := pow_pos (by decide : 0<Digit32.base) ((Digit32Cell.words s pointer).length-1)
        omega
    have length : Digit32Cell.usedLength s pointer=1 := by
      have h := congrArg List.length words
      simpa only [Digit32Cell.words,LimbMemory.readWords_length,List.length_singleton] using h
    refine ⟨length,?_⟩
    unfold Digit32Cell.words at words
    rw [length] at words
    simpa only [MachineState.readWords,List.cons.injEq,and_true] using words
  · rintro ⟨length,zero⟩
    simp [Digit32Cell.words,length,MachineState.readWords,zero,Digit32.value]

theorem marker_zero (s : State) (pointer : Word) (capacity : Nat)
    (valid : Digit32Cell.Valid s pointer capacity) :
    marker s pointer=0 ↔ Digit32.value (Digit32Cell.words s pointer)=0 := by
  rw [magnitude_zero s pointer capacity valid]
  unfold marker
  change ((s.getMem (pointer-16)-(1#64)) ||| s.getMem pointer)=(0#64) ↔
    Digit32Cell.usedLength s pointer=1 ∧ s.getMem pointer=(0#64)
  rw [BitVec.or_eq_zero_iff]
  have header : s.getMem (pointer-16)-(1#64)=(0#64) ↔ Digit32Cell.usedLength s pointer=1 := by
    change s.getMem (pointer-16)-(1#64)=(0#64) ↔ (s.getMem (pointer-16)).toNat=1
    constructor
    · intro zero
      have one : s.getMem (pointer-16)=1 := by bv_omega
      rw [one];rfl
    · intro one
      have equal : s.getMem (pointer-16)=1 := BitVec.eq_of_toNat_eq one
      rw [equal];rfl
  rw [header]

theorem result_value (s : State) (pointer : Word) (capacity : Nat)
    (valid : Digit32Cell.Valid s pointer capacity) :
    resultWord s pointer=if Digit32Cell.value s pointer<0 then 1 else 0 := by
  have zeroIff := marker_zero s pointer capacity valid
  by_cases zero : Digit32.value (Digit32Cell.words s pointer)=0
  · have mzero := zeroIff.mpr zero
    simp only [resultWord,mzero,BitVec.toNat_zero,lt_self_iff_false,ite_false,BitVec.and_zero]
    simp [Digit32Cell.value,Digit32Cell.signedValue,zero]
  · have nonzero : marker s pointer≠0 := fun h => zero (zeroIff.mp h)
    have positive : 0<(marker s pointer).toNat := by
      by_contra no
      apply nonzero
      apply BitVec.eq_of_toNat_eq
      change (marker s pointer).toNat=0
      omega
    have magPositive : 0<(Digit32.value (Digit32Cell.words s pointer) : Int) := by exact_mod_cast Nat.pos_of_ne_zero zero
    rcases valid.signBit with sign|sign
    · change s.getMem (pointer-(8#64))=(0#64) at sign
      simp [resultWord,positive,sign,Digit32Cell.value,Digit32Cell.sign,Digit32Cell.signedValue]
    · change s.getMem (pointer-(8#64))=(1#64) at sign
      simp [resultWord,positive,sign,Digit32Cell.value,Digit32Cell.sign,Digit32Cell.signedValue,magPositive,zero]

theorem state_value (s : State) (capacity : Nat) (valid : Digit32Cell.Valid s (s.getReg .x20) capacity) :
    (state s).getReg .x2=if Digit32Cell.value s (s.getReg .x20)<0 then 1 else 0 := by
  rw [state_result,result_value s (s.getReg .x20) capacity valid]

structure Access (whole : Image) (regions : Option MemoryRegions) (s : State) : Prop where
  read : ∀offset∈[0,8,16],MemoryCopy.allows regions whole (s.getReg .x20-BitVec.ofNat 64 offset) false=true
  aligned : ∀offset∈[0,8,16],accessValid (s.getReg .x20-BitVec.ofNat 64 offset) 8=true

private theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State) (reg : Reg) (off : BitVec 12)
    (read : MemoryCopy.allows regions whole (s.getReg .x20+signExtend12 off) false=true)
    (aligned : accessValid (s.getReg .x20+signExtend12 off) 8=true) :
    instructionMemoryAllowed regions whole s (.base (.LD reg .x20 off))=true ∧
    ordinaryStep s (.base (.LD reg .x20 off))=some (execInstrBr s (.LD reg .x20 off)) := by
  constructor
  · cases regions <;> exact read
  · change (if accessValid (s.getReg .x20+signExtend12 off) 8 then some _ else none)=_
    rw [aligned];rfl

theorem safe (whole : Image) (regions : Option MemoryRegions) (s : State) (access : Access whole regions s) :
    Safe whole regions block s := by
  have minus8 (t : State) : t.getReg .x20+signExtend12 (-8 : BitVec 12)=t.getReg .x20-8 := by
    rw [BitVec.sub_eq_add_neg];rfl
  have minus16 (t : State) : t.getReg .x20+signExtend12 (-16 : BitVec 12)=t.getReg .x20-16 := by
    rw [BitVec.sub_eq_add_neg];rfl
  have h0 := load_ok whole regions s .x2 (-8) (by rw [minus8];exact access.read 8 (by simp))
    (by rw [minus8];exact access.aligned 8 (by simp))
  let t1 := execInstrBr s (.LD .x2 .x20 (-8))
  have p1 : t1.getReg .x20=s.getReg .x20 := rfl
  have h1 := load_ok whole regions t1 .x3 (-16) (by rw [minus16,p1];exact access.read 16 (by simp))
    (by rw [minus16,p1];exact access.aligned 16 (by simp))
  let t2 := execInstrBr t1 (.LD .x3 .x20 (-16))
  have h2 := FixedMemorySafety.pure_ok whole regions t2 (.ADDI .x3 .x3 (-1)) rfl
  let t3 := execInstrBr t2 (.ADDI .x3 .x3 (-1))
  have p3 : t3.getReg .x20=s.getReg .x20 := rfl
  have h3 := load_ok whole regions t3 .x4 0
    (by rw [p3];simpa [signExtend12] using access.read 0 (by simp))
    (by rw [p3];simpa [signExtend12] using access.aligned 0 (by simp))
  let t4 := execInstrBr t3 (.LD .x4 .x20 0)
  have h4 := FixedMemorySafety.pure_ok whole regions t4 (.OR .x3 .x3 .x4) rfl
  let t5 := execInstrBr t4 (.OR .x3 .x3 .x4)
  have h5 := FixedMemorySafety.pure_ok whole regions t5 (.SLTU .x3 .x0 .x3) rfl
  let t6 := execInstrBr t5 (.SLTU .x3 .x0 .x3)
  have h6 := FixedMemorySafety.pure_ok whole regions t6 (.AND .x2 .x2 .x3) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,True.intro⟩

theorem run_at (whole : Image) (start : Nat) (bounded : start+7<2^40)
    (placed : ∀i<7,whole.code[start+i]?=image.code[i]?) (s : State)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (access : Access whole regions s) :
    execute whole (7+fuel) s regions=(execute whole fuel (state s) regions).charge 7 := by
  exact block_at block (SignedControl.advances_of_all _ (by rfl)) whole start bounded
    (by intro i hi;have small : i<7 := hi;rw [placed i small];interval_cases i <;> rfl)
    s pc fuel regions (safe whole regions s access)

end HermiteSVP.Lll.CellNegative64
