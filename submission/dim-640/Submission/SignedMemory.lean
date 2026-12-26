import Submission.MemoryView
import Submission.SignedLimb

/-! Signed memory ABI: little-endian magnitude words followed by one sign word.
Zero means nonnegative; any nonzero sign word means negative. Writers use 0/1. -/
namespace HermiteSVP.Lll.SignedMemory
open RiscvZkvm.Rv64 Riscv WordArithmetic LimbArithmetic LimbMemory

def wordSign (w : Word) : Bool := w != 0

theorem wordSign_bitWord (b : Bool) : wordSign (bitWord b)=b := by
  cases b <;> rfl

def readSigned (s : State) (base : Word) (n : Nat) : SignedWords :=
  ⟨wordSign (s.getMem (base+BitVec.ofNat 64 (8*n))), s.readWords base n⟩

def writeSigned (s : State) (base : Word) (a : SignedWords) : State :=
  (s.writeWords base a.words).setMem
    (base+BitVec.ofNat 64 (8*a.words.length)) (bitWord a.negative)

theorem readWords_get (s : State) (base : Word) (n i : Nat) (hi : i<n) :
    (s.readWords base n)[i]'(by rw [readWords_length]; exact hi)=s.getMem (base+BitVec.ofNat 64 (8*i)) := by
  induction n generalizing base i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [MachineState.readWords]
    | succ i =>
      have hin : i<n := by omega
      change (s.readWords (base+8) n)[i]'(by rw [readWords_length]; exact hin)=
        s.getMem (base+BitVec.ofNat 64 (8*(i+1)))
      rw [ih (base+8) i hin, BitVec.add_assoc]
      congr 1
      congr 1
      have he : 8+8*i=8*(i+1) := by omega
      simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he

theorem readWords_setMem_frame (s : State) (base address : Word) (n : Nat) (w : Word)
    (apart : ∀ i<n, base+BitVec.ofNat 64 (8*i)≠address) :
    (s.setMem address w).readWords base n=s.readWords base n := by
  apply List.ext_getElem
  · rw [readWords_length, readWords_length]
  · intro i hi hj
    have hin : i<n := by simpa only [readWords_length] using hi
    rw [readWords_get _ _ _ _ hin, readWords_get _ _ _ _ hin,
      MachineState.getMem_setMem_ne (apart i hin)]

theorem sign_address_apart (base : Word) (n : Nat)
    (noWrap : base.toNat+8*(n+1)≤2^64) :
    ∀ i<n, base+BitVec.ofNat 64 (8*i)≠base+BitVec.ofNat 64 (8*n) := by
  intro i hi he
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj base).1 he)
  have hi' : 8*i<2^64 := by omega
  have hn' : 8*n<2^64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hn'] at h
  omega

theorem readSigned_writeSigned (s : State) (base : Word) (a : SignedWords)
    (noWrap : base.toNat+8*(a.words.length+1)≤2^64) :
    readSigned (writeSigned s base a) base a.words.length=a := by
  have apart := sign_address_apart base a.words.length noWrap
  have nowrapMag : base.toNat+8*a.words.length≤2^64 := by omega
  unfold readSigned writeSigned
  rw [MachineState.getMem_setMem_eq, wordSign_bitWord,
    readWords_setMem_frame _ _ _ _ _ apart, readWords_writeWords _ _ _ nowrapMag]

theorem readSigned_of_mem_eq (s t : State) (he : s.mem=t.mem) (base : Word) (n : Nat) :
    readSigned s base n=readSigned t base n := by
  unfold readSigned
  rw [readWords_of_mem_eq s t he]
  simp only [MachineState.getMem, he]

theorem readSigned_of_write_effect (initial result : State) (base : Word) (a : SignedWords)
    (effect : result.mem=(writeSigned initial base a).mem)
    (noWrap : base.toNat+8*(a.words.length+1)≤2^64) :
    readSigned result base a.words.length=a := by
  rw [readSigned_of_mem_eq result (writeSigned initial base a) effect,
    readSigned_writeSigned initial base a noWrap]

theorem writeWords_frame (s : State) (base : Word) (ws : List Word) (address : Word)
    (apart : ∀ i<ws.length, address≠base+BitVec.ofNat 64 (8*i)) :
    (s.writeWords base ws).getMem address=s.getMem address := by
  have h := writeLimbs_frame s base.toNat ws address (by
    intro i hi
    simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] using apart i hi)
  rw [← writeWords_ofNat] at h
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h

theorem readWords_of_frame (s t : State) (base : Word) (n : Nat)
    (frame : ∀ i<n, s.getMem (base+BitVec.ofNat 64 (8*i))=t.getMem (base+BitVec.ofNat 64 (8*i))) :
    s.readWords base n=t.readWords base n := by
  apply List.ext_getElem
  · rw [readWords_length, readWords_length]
  · intro i hi hj
    have hin : i<n := by simpa only [readWords_length] using hi
    rw [readWords_get _ _ _ _ hin, readWords_get _ _ _ _ hin, frame i hin]

theorem readSigned_of_frame (s t : State) (base : Word) (n : Nat)
    (frame : ∀ i≤n, s.getMem (base+BitVec.ofNat 64 (8*i))=t.getMem (base+BitVec.ofNat 64 (8*i))) :
    readSigned s base n=readSigned t base n := by
  unfold readSigned
  rw [frame n (by omega), readWords_of_frame s t base n (fun i hi => frame i (by omega))]

theorem writeWords_readSigned_frame (s : State) (dst src : Word) (ws : List Word) (n : Nat)
    (apart : ∀ i≤n, ∀ j<ws.length, src+BitVec.ofNat 64 (8*i)≠dst+BitVec.ofNat 64 (8*j)) :
    readSigned (s.writeWords dst ws) src n=readSigned s src n := by
  apply readSigned_of_frame
  intro i hi
  exact writeWords_frame s dst ws _ (apart i hi)

theorem writeWords_mem_congr (s t : State) (same : s.mem=t.mem) (base : Word) (ws : List Word) :
    (s.writeWords base ws).mem=(t.writeWords base ws).mem := by
  induction ws generalizing s t base with
  | nil => exact same
  | cons w ws ih =>
    rw [MachineState.writeWords_cons, MachineState.writeWords_cons]
    apply ih
    simp only [MachineState.setMem, same]

end HermiteSVP.Lll.SignedMemory

#print axioms HermiteSVP.Lll.SignedMemory.readSigned_writeSigned
#print axioms HermiteSVP.Lll.SignedMemory.readSigned_of_write_effect
