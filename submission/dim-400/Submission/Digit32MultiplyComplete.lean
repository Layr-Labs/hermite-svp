import Submission.Digit32MultiplyMagnitude
import Submission.Digit32TrimCell

namespace HermiteSVP.Lll.Digit32FullMultiply
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution SignedMemory LimbMemory Digit32MultiplyRow
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def run (m n : Nat) (s : State) : State := Digit32TrimCell.run (m+n) (magnitudeState m n s)
def runSteps (m n : Nat) (s : State) : Nat :=
  13+4*(m+n)+(13*n+10)*m+Digit32TrimCell.steps (m+n) (magnitudeState m n s)
def runCycles (m n : Nat) (s : State) : Nat :=
  13+4*(m+n)+(14*n+10)*m+Digit32TrimCell.steps (m+n) (magnitudeState m n s)

theorem cycles_bound (m n : Nat) (positive : 0<m+n) (s : State) :
    runCycles m n s≤14*m*n+21*m+11*n+16 := by
  have h := Digit32TrimCell.steps_bound (m+n) (magnitudeState m n s) positive
  unfold runCycles
  nlinarith

theorem steps_le_cycles (m n : Nat) (s : State) : runSteps m n s≤runCycles m n s := by
  unfold runSteps runCycles
  nlinarith

theorem trim_fragment (outer : Image) (start : Nat)
    (codeAt : ∀ j<53,outer.code[start+j]?=image.code[j]?) :
    ∀ j<13,outer.code[(start+40)+j]?=Digit32Trim.image.code[j]? := by
  intro j hj
  rw [show start+40+j=start+(40+j) by omega,codeAt (40+j) (by omega)]
  change image.code[40+j]?=(image.code.drop 40)[j]?
  rw [List.getElem?_drop]

theorem run_at (outer : Image) (start : Nat) (bounded : start+53<2^40)
    (codeAt : ∀ j<53,outer.code[start+j]?=image.code[j]?)
    (m n : Nat) (mp : 0<m) (np : 0<n) (bound : m+n<2^64)
    (s : State) (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (a : HeaderAccess outer regions (s.getReg .x18)) (b : HeaderAccess outer regions (s.getReg .x19))
    (zeroAccess : Digit32ZeroLoop.Access outer regions (s.getReg .x20) (m+n))
    (rowAccess : RowsAccess outer regions (s.getReg .x18) (s.getReg .x19) (s.getReg .x20) m n)
    (readOutput : Digit32TrimCell.ReadAccess outer regions (s.getReg .x20) (m+n))
    (lengthPermit : MemoryCopy.allows regions outer (s.getReg .x20-16) true=true)
    (signPermit : MemoryCopy.allows regions outer (s.getReg .x20-8) true=true)
    (lengthAligned : accessValid (s.getReg .x20-16) 8=true)
    (signAligned : accessValid (s.getReg .x20-8) 8=true) :
    execute outer (runSteps m n s+fuel) s regions=
      (execute outer fuel (run m n s) regions).charge (runCycles m n s) := by
  have p : (magnitudeState m n s).getReg .x20=(magnitudeState m n s).getReg .x19+BitVec.ofNat 64 (8*(m+n-1)) := by
    rw [magnitude_pointer m n mp,magnitude_base]
  have cpc : (magnitudeState m n s).pc=Digit32Trim.atPC (start+40) 0 :=
    magnitude_pc m n mp np bound s am bn start pc
  have finish := Digit32TrimCell.run_at outer (start+40) (by omega) (trim_fragment outer start codeAt)
    regions (m+n) (by omega) bound (magnitudeState m n s) (magnitude_count m n s am bn) p cpc
    (by rw [magnitude_base];exact readOutput)
    (by rw [magnitude_base];exact lengthPermit) (by rw [magnitude_base];exact signPermit)
    (by rw [magnitude_base];exact lengthAligned) (by rw [magnitude_base];exact signAligned) fuel
  have begin := magnitude_at outer start bounded codeAt m n mp np bound s am bn pc
    (Digit32TrimCell.steps (m+n) (magnitudeState m n s)+fuel) regions a b zeroAccess rowAccess
  unfold runSteps
  rw [show 13+4*(m+n)+(13*n+10)*m+Digit32TrimCell.steps (m+n) (magnitudeState m n s)+fuel=
      13+4*(m+n)+(13*n+10)*m+(Digit32TrimCell.steps (m+n) (magnitudeState m n s)+fuel) by omega,
    begin,finish,charge_add]
  rfl

theorem run_pc (m n : Nat) (mp : 0<m) (np : 0<n) (bound : m+n<2^64)
    (s : State) (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n)
    (start : Nat) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (run m n s).pc=BitVec.ofNat 64 (4096+4*(start+53)) := by
  have p : (magnitudeState m n s).getReg .x20=(magnitudeState m n s).getReg .x19+BitVec.ofNat 64 (8*(m+n-1)) := by
    rw [magnitude_pointer m n mp,magnitude_base]
  have h := Digit32TrimCell.run_pc (m+n) (by omega) bound (magnitudeState m n s)
    (magnitude_count m n s am bn) p (start+40) (magnitude_pc m n mp np bound s am bn start pc)
  simpa only [run,Digit32Trim.atPC,show start+40+13=start+53 by omega] using h

theorem run_register (m n : Nat) (s : State) (r : Reg) (reserved : r=.x1 ∨ r=.x29 ∨ r=.x30) :
    (run m n s).getReg r=s.getReg r := by
  rw [run,Digit32TrimCell.run_register _ _ r (by rcases reserved with rfl|rfl|rfl <;> simp)]
  exact magnitude_register m n s r (by rcases reserved with rfl|rfl|rfl <;> simp)

theorem run_pointer (m n : Nat) (s : State) : (run m n s).getReg .x20=s.getReg .x20 := by
  rw [run,Digit32TrimCell.run_pointer,magnitude_base]

theorem input_value (s : State) (pointer : Word) (len : Nat) (bound : len<2^64)
    (header : s.getMem (pointer-16)=BitVec.ofNat 64 len) :
    Digit32Cell.value s pointer=Digit32Cell.signedValue (wordSign (s.getMem (pointer-8))) (s.readWords pointer len) := by
  rw [Digit32Cell.value,Digit32Cell.words,Digit32Cell.usedLength,header,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rfl

private theorem signed_product (a b : Bool) (xs ys zs : List Word)
    (magnitude : Digit32.value zs=Digit32.value xs*Digit32.value ys) :
    Digit32Cell.signedValue (a ^^ b) zs=Digit32Cell.signedValue a xs*Digit32Cell.signedValue b ys := by
  cases a <;> cases b <;> simp [Digit32Cell.signedValue,magnitude,Nat.cast_mul]

theorem run_value (m n : Nat) (mp : 0<m) (np : 0<n) (bound : m+n<2^64)
    (s : State) (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*(m+n)≤2^64)
    (apartA : Apart (s.getReg .x20) (m+n) (s.getReg .x18) m)
    (apartB : Apart (s.getReg .x20) (m+n) (s.getReg .x19) n)
    (digitsA : Digit32.Digits (s.readWords (s.getReg .x18) m))
    (digitsB : Digit32.Digits (s.readWords (s.getReg .x19) n)) :
    Digit32Cell.value (run m n s) (s.getReg .x20)=Digit32Cell.value s (s.getReg .x18)*Digit32Cell.value s (s.getReg .x19) := by
  have p : (magnitudeState m n s).getReg .x20=(magnitudeState m n s).getReg .x19+BitVec.ofNat 64 (8*(m+n-1)) := by
    rw [magnitude_pointer m n mp,magnitude_base]
  have val := Digit32TrimCell.run_value (m+n) (by omega) bound (magnitudeState m n s)
    (magnitude_count m n s am bn) p _ (magnitude_sign m n s)
    (by rw [magnitude_base];exact room) (by rw [magnitude_base];exact space)
  rw [magnitude_base] at val
  rw [input_value s (s.getReg .x18) m (by omega) am,input_value s (s.getReg .x19) n (by omega) bn]
  exact val.trans (signed_product _ _ _ _ _ (magnitude_values m n s space apartA apartB digitsA digitsB).2)

theorem run_valid (m n capacity : Nat) (mp : 0<m) (np : 0<n) (bound : m+n<2^64) (fits : m+n≤capacity)
    (s : State) (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n)
    (room : 16≤(s.getReg .x20).toNat) (space : (s.getReg .x20).toNat+8*(m+n)≤2^64)
    (apartA : Apart (s.getReg .x20) (m+n) (s.getReg .x18) m)
    (apartB : Apart (s.getReg .x20) (m+n) (s.getReg .x19) n)
    (digitsA : Digit32.Digits (s.readWords (s.getReg .x18) m))
    (digitsB : Digit32.Digits (s.readWords (s.getReg .x19) n)) :
    Digit32Cell.Valid (run m n s) (s.getReg .x20) capacity := by
  have p : (magnitudeState m n s).getReg .x20=(magnitudeState m n s).getReg .x19+BitVec.ofNat 64 (8*(m+n-1)) := by
    rw [magnitude_pointer m n mp,magnitude_base]
  have h := Digit32TrimCell.run_valid (m+n) capacity (by omega) bound fits (magnitudeState m n s)
    (magnitude_count m n s am bn) p _ (magnitude_sign m n s)
    (by rw [magnitude_base];exact room) (by rw [magnitude_base];exact space)
    (by rw [magnitude_base];exact (magnitude_values m n s space apartA apartB digitsA digitsB).1)
  rw [magnitude_base] at h
  exact h

theorem run_frame (m n : Nat) (positive : 0<m+n) (s : State)
    (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n)
    (space : (s.getReg .x20).toNat+8*(m+n)≤2^64)
    (apartB : Apart (s.getReg .x20) (m+n) (s.getReg .x19) n)
    (address : Word) (outside : ∀ i<m+n,address≠s.getReg .x20+BitVec.ofNat 64 (8*i))
    (apartLength : address≠s.getReg .x20-16) (apartSign : address≠s.getReg .x20-8) :
    (run m n s).getMem address=s.getMem address := by
  have h := Digit32TrimCell.run_frame (m+n) positive (magnitudeState m n s) (magnitude_count m n s am bn) address
    (by rw [magnitude_base];exact apartLength) (by rw [magnitude_base];exact apartSign)
  exact h.trans (magnitude_frame m n s space apartB address outside)

end HermiteSVP.Lll.Digit32FullMultiply
