import Submission.WideInputPrepare

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64
open Digit32MemorySplice (atOffset)
open Digit32FloorEntry (store_ok Write)
open SignedMemory LimbMemory ControlLoop64

theorem finish_mem (s : State) :
    (finish s).mem=(s.setMem (s.getReg .x20-16) (s.getReg .x11)).mem := by
  rw [BitVec.sub_eq_add_neg];rfl

theorem finish_read (s : State) (dest : Word) (ptr : s.getReg .x20=dest)
    (a : Word) (away : a≠dest-16) : (finish s).getMem a=s.getMem a := by
  simp only [MachineState.getMem,finish_mem,ptr,MachineState.setMem,beq_iff_eq,away,ite_false]

theorem finish_at (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+38<2^40) (code : Placed whole start) (s : State) (pc : s.pc=pcAt (start+37))
    (write : Write whole regions (s.getReg .x20-16)) :
    Cps whole regions s (finish s) 1 1 ∧ (finish s).pc=pcAt (start+38) := by
  have permit := store_ok whole regions s .x20 .x11 (-16) (by rw [BitVec.sub_eq_add_neg] at write;exact write)
  refine ⟨instruction_at whole regions (start+37) (by omega) store code.finish rfl _ pc permit.1 permit.2,?_⟩
  change s.pc+4=_
  rw [pc]
  exact pc_add (start+37) 1

theorem valid_result (s : State) (dest : Word) (limbs capacity : Nat)
    (positive : 0<limbs) (small : limbs≤5) (enough : 2*limbs≤capacity) (neg : Bool)
    (f : Nat → Word) (top : (f (limbs-1)).msb=neg)
    (length : s.getMem (dest-16)=used (magnitude neg limbs (flag neg) f))
    (sign : s.getMem (dest-8)=flag neg)
    (digits : s.readWords dest (2*limbs)=magnitude neg limbs (flag neg) f) :
    Digit32Cell.Valid s dest capacity ∧ Digit32Cell.value s dest=decodeSigned limbs f := by
  let xs := magnitude neg limbs (flag neg) f
  have len := (congrArg List.length digits).symm
  rw [readWords_length] at len
  have nonempty : xs≠[] := List.length_pos_iff.mp (by rw [show xs.length=2*limbs from len];omega)
  have bounds := Digit32Cell.normalize_length_of_nonempty xs nonempty
  have lengthEq : Digit32Cell.usedLength s dest=(Digit32Cell.normalize xs).length := by
    unfold Digit32Cell.usedLength
    rw [length]
    exact Nat.mod_eq_of_lt (by change (Digit32Cell.normalize xs).length<2^64
                               have eq : xs.length=2*limbs := len
                               omega)
  have wordEq : Digit32Cell.words s dest=Digit32Cell.normalize xs := by
    unfold Digit32Cell.words
    rw [lengthEq]
    have norm := Digit32TrimBinding.normalized_read s dest (2*limbs) (by omega)
    unfold Digit32TrimBinding.used at norm
    rw [digits] at norm
    exact norm
  have valid := magnitude_digits neg limbs (flag neg) f
  constructor
  · refine ⟨by rw [lengthEq];exact bounds.1,?_,?_,?_,?_⟩
    · rw [lengthEq]
      exact bounds.2.trans ((show xs.length=2*limbs from len).le.trans enough)
    · rw [wordEq]
      exact Digit32Cell.normalize_digits xs valid
    · rw [wordEq]
      exact Digit32Cell.normalize_canonical xs
    · rw [sign]
      cases neg <;> decide
  · have signEq : Digit32Cell.sign s dest=neg := by
      unfold Digit32Cell.sign
      rw [sign]
      cases neg <;> rfl
    rw [Digit32Cell.value,signEq,wordEq,Digit32Cell.signedValue,Digit32Cell.normalize_value]
    exact magnitude_correct limbs f positive neg top

end HermiteSVP.Lll.WideInput
