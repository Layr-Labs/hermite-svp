import Submission.Digit32TrimBinding

namespace HermiteSVP.Lll.Digit32TrimCell
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic SignedMemory LimbMemory
open Digit32TrimBinding
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def run (len : Nat) (s : State) : State := Digit32Trim.run (discarded s (s.getReg .x19) len) s
def steps (len : Nat) (s : State) : Nat := Digit32Trim.runSteps (discarded s (s.getReg .x19) len) s

def ReadAccess (outer : Image) (regions : Option MemoryRegions) (pointer : Word) (len : Nat) : Prop :=
  ∀ i<len,MemoryCopy.allows regions outer (pointer+BitVec.ofNat 64 (8*i)) false=true ∧
    accessValid (pointer+BitVec.ofNat 64 (8*i)) 8=true

theorem run_at (outer : Image) (start : Nat) (bounded : start+13<2^40)
    (codeAt : ∀ j<13,outer.code[start+j]?=Digit32Trim.image.code[j]?)
    (regions : Option MemoryRegions) (len : Nat) (positive : 0<len) (bound : len<2^64)
    (s : State) (counter : s.getReg .x31=BitVec.ofNat 64 len)
    (pointer : s.getReg .x20=s.getReg .x19+BitVec.ofNat 64 (8*(len-1)))
    (pc : s.pc=Digit32Trim.atPC start 0)
    (access : ReadAccess outer regions (s.getReg .x19) len)
    (lengthPermit : MemoryCopy.allows regions outer (s.getReg .x19-16) true=true)
    (signPermit : MemoryCopy.allows regions outer (s.getReg .x19-8) true=true)
    (lengthAligned : accessValid (s.getReg .x19-16) 8=true)
    (signAligned : accessValid (s.getReg .x19-8) 8=true) (fuel : Nat) :
    execute outer (steps len s+fuel) s regions=(execute outer fuel (run len s) regions).charge (steps len s) := by
  have spec := binding s (s.getReg .x19) len positive pointer counter
  have accessBack : Digit32Trim.BackwardAccess outer regions (s.getReg .x20) (discarded s (s.getReg .x19) len+1) := by
    intro i hi
    have inside : i<len := by have bounds := used_bounds s (s.getReg .x19) len positive;unfold discarded at hi;omega
    rw [pointer,backward_address _ _ i inside]
    exact access (len-1-i) (by omega)
  exact Digit32Trim.run_at outer start bounded codeAt regions (discarded s (s.getReg .x19) len)
    (used s (s.getReg .x19) len) spec.1 (by rw [spec.2.1];exact bound) s spec.2.2.1 pc spec.2.2.2.1
    spec.2.2.2.2.1 accessBack lengthPermit signPermit lengthAligned signAligned fuel

theorem run_pc (len : Nat) (positive : 0<len) (bound : len<2^64) (s : State)
    (counter : s.getReg .x31=BitVec.ofNat 64 len)
    (pointer : s.getReg .x20=s.getReg .x19+BitVec.ofNat 64 (8*(len-1)))
    (start : Nat) (pc : s.pc=Digit32Trim.atPC start 0) : (run len s).pc=Digit32Trim.atPC start 13 := by
  have spec := binding s (s.getReg .x19) len positive pointer counter
  exact Digit32Trim.run_pc (discarded s (s.getReg .x19) len) (used s (s.getReg .x19) len) spec.1
    (by rw [spec.2.1];exact bound) s spec.2.2.1 start pc spec.2.2.2.1 spec.2.2.2.2.1

theorem steps_bound (len : Nat) (s : State) (positive : 0<len) : steps len s≤7*len+3 := by
  have bounds := used_bounds s (s.getReg .x19) len positive
  have h := Digit32Trim.runSteps_bound (discarded s (s.getReg .x19) len) s
  unfold steps discarded at *
  omega

theorem run_register (len : Nat) (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x20,.x28,.x31]) :
    (run len s).getReg r=s.getReg r := Digit32Trim.run_register _ s r apart

theorem run_pointer (len : Nat) (s : State) : (run len s).getReg .x20=s.getReg .x19 := Digit32Trim.run_pointer _ s

theorem run_frame (len : Nat) (positive : 0<len) (s : State)
    (counter : s.getReg .x31=BitVec.ofNat 64 len) (address : Word)
    (apartLength : address≠s.getReg .x19-16) (apartSign : address≠s.getReg .x19-8) :
    (run len s).getMem address=s.getMem address := by
  have bounds := used_bounds s (s.getReg .x19) len positive
  have total : used s (s.getReg .x19) len+discarded s (s.getReg .x19) len=len := by unfold discarded;omega
  exact Digit32Trim.run_frame _ (used s (s.getReg .x19) len) s (by rw [total];exact counter) address apartLength apartSign

theorem run_used (len : Nat) (positive : 0<len) (bound : len<2^64) (s : State)
    (counter : s.getReg .x31=BitVec.ofNat 64 len) :
    Digit32Cell.usedLength (run len s) (s.getReg .x19)=used s (s.getReg .x19) len := by
  have bounds := used_bounds s (s.getReg .x19) len positive
  have total : used s (s.getReg .x19) len+discarded s (s.getReg .x19) len=len := by unfold discarded;omega
  have fields := Digit32Trim.run_fields (discarded s (s.getReg .x19) len) (used s (s.getReg .x19) len) s
    (by rw [total];exact counter)
  change ((run len s).getMem (s.getReg .x19-16)).toNat=used s (s.getReg .x19) len
  rw [run,fields.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem run_words (len : Nat) (positive : 0<len) (bound : len<2^64) (s : State)
    (counter : s.getReg .x31=BitVec.ofNat 64 len)
    (room : 16≤(s.getReg .x19).toNat) (space : (s.getReg .x19).toNat+8*len≤2^64) :
    Digit32Cell.words (run len s) (s.getReg .x19)=Digit32Cell.normalize (s.readWords (s.getReg .x19) len) := by
  have bounds := used_bounds s (s.getReg .x19) len positive
  have frame : (run len s).readWords (s.getReg .x19) (used s (s.getReg .x19) len)=
      s.readWords (s.getReg .x19) (used s (s.getReg .x19) len) := by
    apply readWords_of_frame
    intro i hi
    have apart := header_apart (s.getReg .x19) len i (by omega) room space
    exact run_frame len positive s counter _ apart.1 apart.2
  rw [Digit32Cell.words,run_used len positive bound s counter,frame,normalized_read s (s.getReg .x19) len positive]

private theorem sign_normalize (w : Word) (negative : Bool) (ws : List Word)
    (zero : w=0 ↔ Digit32.value ws=0) :
    Digit32Trim.signWord w (bitWord negative)=bitWord (Digit32Cell.canonicalSign negative ws) := by
  by_cases h : w=0
  · rw [Digit32Trim.signWord,if_pos h]
    simp [Digit32Cell.canonicalSign,zero.mp h,bitWord]
  · rw [Digit32Trim.signWord,if_neg h]
    have nonzero : Digit32.value ws≠0 := by intro z;exact h (zero.mpr z)
    have flag : (Digit32.value ws != 0)=true := bne_iff_ne.mpr nonzero
    rw [Digit32Cell.canonicalSign,flag,Bool.and_true]

theorem run_sign_field (len : Nat) (positive : 0<len) (s : State)
    (counter : s.getReg .x31=BitVec.ofNat 64 len)
    (pointer : s.getReg .x20=s.getReg .x19+BitVec.ofNat 64 (8*(len-1)))
    (negative : Bool) (desired : s.getReg .x28=bitWord negative) :
    (run len s).getMem (s.getReg .x19-8)=bitWord (Digit32Cell.canonicalSign negative (s.readWords (s.getReg .x19) len)) := by
  have spec := binding s (s.getReg .x19) len positive pointer counter
  have h := (Digit32Trim.run_fields _ (used s (s.getReg .x19) len) s spec.2.2.1).2
  rw [desired,sign_normalize _ negative _ spec.2.2.2.2.2] at h
  exact h

theorem run_sign (len : Nat) (positive : 0<len) (s : State)
    (counter : s.getReg .x31=BitVec.ofNat 64 len)
    (pointer : s.getReg .x20=s.getReg .x19+BitVec.ofNat 64 (8*(len-1)))
    (negative : Bool) (desired : s.getReg .x28=bitWord negative) :
    Digit32Cell.sign (run len s) (s.getReg .x19)=Digit32Cell.canonicalSign negative (s.readWords (s.getReg .x19) len) := by
  change wordSign ((run len s).getMem (s.getReg .x19-8))=_
  rw [run_sign_field len positive s counter pointer negative desired,wordSign_bitWord]

theorem run_value (len : Nat) (positive : 0<len) (bound : len<2^64) (s : State)
    (counter : s.getReg .x31=BitVec.ofNat 64 len)
    (pointer : s.getReg .x20=s.getReg .x19+BitVec.ofNat 64 (8*(len-1)))
    (negative : Bool) (desired : s.getReg .x28=bitWord negative)
    (room : 16≤(s.getReg .x19).toNat) (space : (s.getReg .x19).toNat+8*len≤2^64) :
    Digit32Cell.value (run len s) (s.getReg .x19)=Digit32Cell.signedValue negative (s.readWords (s.getReg .x19) len) := by
  rw [Digit32Cell.value,run_sign len positive s counter pointer negative desired,
    run_words len positive bound s counter room space,Digit32Cell.normalize_signed]

theorem run_valid (len capacity : Nat) (positive : 0<len) (bound : len<2^64) (fits : len≤capacity) (s : State)
    (counter : s.getReg .x31=BitVec.ofNat 64 len)
    (pointer : s.getReg .x20=s.getReg .x19+BitVec.ofNat 64 (8*(len-1)))
    (negative : Bool) (desired : s.getReg .x28=bitWord negative)
    (room : 16≤(s.getReg .x19).toNat) (space : (s.getReg .x19).toNat+8*len≤2^64)
    (digits : Digit32.Digits (s.readWords (s.getReg .x19) len)) :
    Digit32Cell.Valid (run len s) (s.getReg .x19) capacity := by
  have bounds := used_bounds s (s.getReg .x19) len positive
  constructor
  · rw [run_used len positive bound s counter];exact bounds.1
  · rw [run_used len positive bound s counter];omega
  · rw [run_words len positive bound s counter room space];exact Digit32Cell.normalize_digits _ digits
  · rw [run_words len positive bound s counter room space];exact Digit32Cell.normalize_canonical _
  · rw [run_sign_field len positive s counter pointer negative desired]
    cases Digit32Cell.canonicalSign negative (s.readWords (s.getReg .x19) len) <;> simp [bitWord]

end HermiteSVP.Lll.Digit32TrimCell
