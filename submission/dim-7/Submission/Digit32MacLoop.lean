import Submission.NormalizedDigitLoops
import Submission.Digit32FullMultiply

namespace HermiteSVP.Lll.Digit32Loop
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem mac_fragment : Fragment .mac Digit32FullMultiply.image 22 := by
  constructor
  · intro i hi
    change i<9 at hi
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> rfl
  · rfl

theorem mac_loop_at (image : Image) (offset : Nat) (bounded : offset+53<2^40)
    (codeAt : ∀ j<53,image.code[offset+j]?=Digit32FullMultiply.image.code[j]?)
    (s : State) (count : Nat) (positive : 0<count) (countBound : count<2^64)
    (counter : s.getReg .x26=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+22))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (access : Access image regions (s.getReg .x18) (s.getReg .x20) count) :
    execute image (13*count+fuel) s regions=
      (execute image fuel (repeatRounds .mac count s) regions).charge (14*count) := by
  apply loop_at .mac image (offset+22) (by change offset+22+9+4<2^40;omega)
    (Fragment.translate .mac Digit32FullMultiply.image 22 53 mac_fragment (by decide) image offset codeAt)
    regions count countBound s counter
  · simpa only [loopPC,show count≠0 by omega,ite_false] using pc
  · exact access

theorem mac_values (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Separate (s.getReg .x20) (s.getReg .x18) count)
    (hq : Digit (s.getReg .x10))
    (hu : Digits (s.readWords (s.getReg .x20) count))
    (hv : Digits (s.readWords (s.getReg .x18) count))
    (hc : Digit (s.getReg .x11)) :
    Digits ((repeatRounds .mac count s).readWords (s.getReg .x20) count) ∧
    Digit ((repeatRounds .mac count s).getReg .x11) ∧
    value ((repeatRounds .mac count s).readWords (s.getReg .x20) count)+
        base^count*((repeatRounds .mac count s).getReg .x11).toNat=
      (s.getReg .x10).toNat*value (s.readWords (s.getReg .x18) count)+
        value (s.readWords (s.getReg .x20) count)+(s.getReg .x11).toNat := by
  have spec := macDigits_spec (s.getReg .x10) (s.readWords (s.getReg .x18) count)
    (s.readWords (s.getReg .x20) count) (s.getReg .x11) (by simp [readWords_length]) hq hv hu hc
  rw [repeat_array .mac count s nowrap apart,(repeat_effect .mac count s nowrap apart).2]
  exact ⟨spec.2.1,spec.2.2.1,by simpa only [result,Kind.array,readWords_length] using spec.2.2.2⟩

end HermiteSVP.Lll.Digit32Loop
