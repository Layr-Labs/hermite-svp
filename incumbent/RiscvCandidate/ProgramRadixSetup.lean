import RiscvCandidate.ProgramRadixDivisor
import RiscvCandidate.ProgramRadixEntry
import RiscvCandidate.ProgramRadixCopy
import RiscvCandidate.ProgramRadixLoop
import RiscvCandidate.ProgramEstimatePrefixMath

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (LoopLayout LoopPreserved remainderAddress)
open QuotientEstimate (prefix_digits_value canonical_top_positive normalized_divisor_digit_bounds read_present_digit)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def SetupRegisters (s t : State) : Prop :=
  ∀ reg ∈ [Reg.x2,.x6,.x10,.x16,.x17,.x18,.x19,.x20], t.getReg reg=s.getReg reg

theorem SetupRegisters.preserved {s t : State} (h : SetupRegisters s t) : LoopPreserved s t := by
  intro reg member
  exact h reg (by fin_cases member <;> decide)

theorem run_radixDivisor (s : State) (digits : List Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1184))
    (count : s.getReg .x5=BitVec.ofNat 64 digits.length)
    (stored : Stores s (s.getReg .x18) false digits)
    (width : 2≤digits.length) (safe : SlotSafe (s.getReg .x18)) :
    ∃ t steps shift scale leading, Runs Program.image s t steps steps ∧ steps≤34 ∧
      t.pc=BitVec.ofNat 64 (4096+4*1218) ∧ NormalizedDivisor t digits shift scale leading ∧
      SetupRegisters s t ∧ (∀ addr, t.getMem addr=s.getMem addr) := by
  let k := digits.length-2
  let top := digits[k+1]?.getD 0
  let low := digits[k]?.getD 0
  have lower : k<digits.length := by dsimp [k]; omega
  have index : k+1=digits.length-1 := by dsimp [k]; omega
  have padded : digits[k+2]?.getD 0=0 := by
    rw [List.getElem?_eq_none (by dsimp [k]; omega)]
    rfl
  have valid := stored.2.2.2.1
  have topFit : top<2^32 := optionalLimb_valid digits (k+1) valid
  have lowFit : low<2^32 := optionalLimb_valid digits k valid
  have positive : 0<top := by
    dsimp [top]
    rw [index]
    exact canonical_top_positive digits (by intro h; simp [h] at width) stored.2.2.2.2.2.1
  obtain ⟨loaded,loadRun,l⟩ := run_leadingLoad s digits.length pc count width stored.2.2.1 safe
  have hi : loaded.getReg .x12=BitVec.ofNat 64 top := by
    rw [l.high,← index]
    exact read_present_digit s _ false digits stored (k+1) (by omega)
  have lo : loaded.getReg .x14=BitVec.ofNat 64 low :=
    l.low.trans (read_present_digit s _ false digits stored k lower)
  obtain ⟨normalized,n,normRun,nCost,m⟩ :=
    run_normalizeTop loaded top l.pc l.unit l.shift hi positive topFit
  let shift := (normalizeLeadingDigit top).1
  let high := (normalizeLeadingDigit top).2
  let scale := (2:Nat)^(32*k+(32-shift))
  let b := high+low/2^(32-shift)
  have spec := normalizeLeadingDigit_spec top positive topFit
  have shiftFit : shift≤31 := spec.1
  obtain ⟨t,combineRun,c⟩ := run_divisorPrefix normalized shift high low m.pc m.shift m.topWord
    ((m.stable .x14 (by decide) (by decide) (by decide)).trans lo) shiftFit lowFit
  have bounded := normalized_divisor_digit_bounds top low positive topFit lowFit
  have exactValue : b=limbValue digits/scale := by
    have eq := prefix_digits_value digits k shift (by omega) (by dsimp [k]; omega) (by omega) valid
    rw [padded] at eq
    simpa [b,high,scale,spec.2.2.2,top,low] using eq.symm
  refine ⟨t,_,shift,scale,b,(loadRun.thenDo normRun).thenDo combineRun,by omega,c.pc,?_,?_,?_⟩
  · refine ⟨(c.stable .x11 (by decide) (by decide) (by decide)).trans m.shift,c.oppositeShift,shiftFit,rfl,
      ?_,c.prefixWord,bounded.1,bounded.2,exactValue,?_⟩
    · rw [c.stable .x23 (by decide) (by decide) (by decide),
        m.stable .x23 (by decide) (by decide) (by decide),l.divisorLength]
    · rw [c.stable .x24 (by decide) (by decide) (by decide),
        m.stable .x24 (by decide) (by decide) (by decide),l.mask]
  · intro reg member
    have different : ∀ other ∈ [Reg.x9,.x14,.x12,.x11,.x23,.x7,.x8,.x13,.x24], reg≠other := by
      intro other otherMember
      fin_cases member <;> fin_cases otherMember <;> decide
    rw [c.stable reg (different _ (by decide)) (different _ (by decide)) (different _ (by decide)),
      m.stable reg (different _ (by decide)) (different _ (by decide)) (different _ (by decide)),
      l.stable reg (different _ (by decide)) (different _ (by decide)) (different _ (by decide))
        (different _ (by decide)) (different _ (by decide)) (different _ (by decide)) (different _ (by decide))
        (different _ (by decide))]
  · intro addr; rw [c.memory,m.memory,l.memory]

end HermiteSVP.RiscvCandidate.RadixDivision
