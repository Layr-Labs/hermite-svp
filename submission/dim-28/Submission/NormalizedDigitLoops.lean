import Submission.Digit32LoopExecution
import Submission.Digit32LoopMemory
import Submission.NormalizedDivide32

namespace HermiteSVP.Lll.Digit32Loop
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem Fragment.translate (kind : Kind) (inner : Image) (start extent : Nat)
    (fragment : Fragment kind inner start) (inside : start+kind.steps+4≤extent)
    (outer : Image) (offset : Nat)
    (codeAt : ∀ j<extent,outer.code[offset+j]?=inner.code[j]?) :
    Fragment kind outer (offset+start) := by
  constructor
  · intro i hi
    rw [show offset+start+i=offset+(start+i) by omega,codeAt (start+i) (by omega)]
    exact fragment.leafCode i hi
  · intro j hj
    rw [show offset+start+kind.steps+j=offset+(start+kind.steps+j) by omega,
      codeAt (start+kind.steps+j) (by omega)]
    exact fragment.advances j hj
  · rw [show offset+start+kind.steps+3=offset+(start+kind.steps+3) by omega,
      codeAt (start+kind.steps+3) (by omega)]
    exact fragment.branch

theorem mulSub_fragment : Fragment .mulSub NormalizedDivide32.image 49 := by
  constructor
  · intro i hi
    change i<13 at hi
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> rfl
  · rfl

theorem addBack_fragment : Fragment .addBack NormalizedDivide32.image 81 := by
  constructor
  · intro i hi
    change i<8 at hi
    interval_cases i <;> rfl
  · intro i hi
    interval_cases i <;> rfl
  · rfl

theorem mulSub_loop_at (image : Image) (offset : Nat) (bounded : offset+101<2^40)
    (codeAt : ∀ j<101,image.code[offset+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (count : Nat) (positive : 0<count) (countBound : count<2^64)
    (counter : s.getReg .x26=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+49))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (access : Access image regions (s.getReg .x18) (s.getReg .x20) count) :
    execute image (17*count+fuel) s regions=
      (execute image fuel (repeatRounds .mulSub count s) regions).charge (18*count) := by
  apply loop_at .mulSub image (offset+49) (by change offset+49+13+4<2^40;omega)
    (Fragment.translate .mulSub NormalizedDivide32.image 49 101 mulSub_fragment (by decide) image offset codeAt)
    regions count countBound s counter
  · simpa only [loopPC,show count≠0 by omega,ite_false] using pc
  · exact access

theorem addBack_loop_at (image : Image) (offset : Nat) (bounded : offset+101<2^40)
    (codeAt : ∀ j<101,image.code[offset+j]?=NormalizedDivide32.image.code[j]?)
    (s : State) (count : Nat) (positive : 0<count) (countBound : count<2^64)
    (counter : s.getReg .x26=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+81))) (fuel : Nat)
    (regions : Option MemoryRegions)
    (access : Access image regions (s.getReg .x18) (s.getReg .x20) count) :
    execute image (12*count+fuel) s regions=
      (execute image fuel (repeatRounds .addBack count s) regions).charge (12*count) := by
  apply loop_at .addBack image (offset+81) (by change offset+81+8+4<2^40;omega)
    (Fragment.translate .addBack NormalizedDivide32.image 81 101 addBack_fragment (by decide) image offset codeAt)
    regions count countBound s counter
  · simpa only [loopPC,show count≠0 by omega,ite_false] using pc
  · exact access

theorem mulSub_values (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Separate (s.getReg .x20) (s.getReg .x18) count)
    (hq : Digit (s.getReg .x10))
    (hu : Digits (s.readWords (s.getReg .x20) count))
    (hv : Digits (s.readWords (s.getReg .x18) count))
    (hc : (s.getReg .x11).toNat≤(s.getReg .x10).toNat) :
    Digits ((repeatRounds .mulSub count s).readWords (s.getReg .x20) count) ∧
    ((repeatRounds .mulSub count s).getReg .x11).toNat≤(s.getReg .x10).toNat ∧
    value ((repeatRounds .mulSub count s).readWords (s.getReg .x20) count)+
        (s.getReg .x10).toNat*value (s.readWords (s.getReg .x18) count)+(s.getReg .x11).toNat=
      value (s.readWords (s.getReg .x20) count)+base^count*((repeatRounds .mulSub count s).getReg .x11).toNat := by
  have spec := mulSubDigits_spec (s.getReg .x10) (s.readWords (s.getReg .x20) count)
    (s.readWords (s.getReg .x18) count) (s.getReg .x11) (by simp [readWords_length]) hq hu hv hc
  rw [repeat_array .mulSub count s nowrap apart,(repeat_effect .mulSub count s nowrap apart).2]
  exact ⟨spec.2.1,spec.2.2.1,by simpa only [result,Kind.array,readWords_length] using spec.2.2.2⟩

theorem addBack_values (count : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*count≤2^64)
    (apart : Separate (s.getReg .x20) (s.getReg .x18) count)
    (hu : Digits (s.readWords (s.getReg .x20) count))
    (hv : Digits (s.readWords (s.getReg .x18) count)) (hc : (s.getReg .x11).toNat≤1) :
    Digits ((repeatRounds .addBack count s).readWords (s.getReg .x20) count) ∧
    ((repeatRounds .addBack count s).getReg .x11).toNat≤1 ∧
    value ((repeatRounds .addBack count s).readWords (s.getReg .x20) count)+
        base^count*((repeatRounds .addBack count s).getReg .x11).toNat=
      value (s.readWords (s.getReg .x20) count)+value (s.readWords (s.getReg .x18) count)+(s.getReg .x11).toNat := by
  have spec := addBackDigits_spec (s.readWords (s.getReg .x20) count)
    (s.readWords (s.getReg .x18) count) (s.getReg .x11) (by simp [readWords_length]) hu hv hc
  rw [repeat_array .addBack count s nowrap apart,(repeat_effect .addBack count s nowrap apart).2]
  exact ⟨spec.2.1,spec.2.2.1,by simpa only [result,Kind.array,readWords_length] using spec.2.2.2⟩

end HermiteSVP.Lll.Digit32Loop
