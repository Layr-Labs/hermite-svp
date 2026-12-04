import RiscvCandidate.ProgramRadixGuess
import RiscvCandidate.ProgramRadixRepair
import RiscvCandidate.ProgramEstimatePrefixMath

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordShift)
open QuotientEstimate (prefix_digits_value)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

structure NormalizedDivisor (s : State) (digits : List Nat) (shift scale leading : Nat) : Prop where
  shiftWord : s.getReg .x11=BitVec.ofNat 64 shift
  opposite : s.getReg .x13=BitVec.ofNat 64 (32-shift)
  shiftFit : shift≤31
  scaleValue : scale=2^(32*(digits.length-2)+(32-shift))
  count : s.getReg .x23=BitVec.ofNat 64 digits.length
  leadingWord : s.getReg .x12=BitVec.ofNat 64 leading
  lower : 2^31≤leading
  upper : leading<2^32
  exactValue : leading=limbValue digits/scale
  mask : s.getReg .x24=4294967295#64

structure WindowEstimate (s t : State) (window divisor guess high : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1252)
  factor : t.getReg .x21=BitVec.ofNat 64 guess
  upper : t.getReg .x22=BitVec.ofNat 64 high
  fits : guess<limbBase
  around : window/divisor≤guess ∧ guess≤window/divisor+2
  stable : DigitStable s t
  memory : ∀ addr, t.getMem addr=s.getMem addr

private theorem windowOffsets (s : State) (d start : Nat) (wide : 2≤d)
    (space : start+d<256) (count : s.getReg .x23=BitVec.ofNat 64 d)
    (window : s.getReg .x27=wordAddress (s.getReg .x10) (8*start)) :
    leadingWindowAddress s+16#64=limbAddress (s.getReg .x10) (start+(d-2)) ∧
    leadingWindowAddress s+24#64=limbAddress (s.getReg .x10) (start+(d-1)) ∧
    leadingWindowAddress s+32#64=limbAddress (s.getReg .x10) (start+d) := by
  have offset : (s.getReg .x23 <<< (3:Nat))+18446744073709551600#64=BitVec.ofNat 64 (8*(d-2)) := by
    rw [count,wordShift,show (2:Nat)^3=8 by decide,
      show 18446744073709551600#64 = -BitVec.ofNat 64 16 by decide,← BitVec.sub_eq_add_neg]
    rw [wordSub (a:=d*8) (b:=16) (by omega) (by omega)]
    congr 1
    omega
  have address : leadingWindowAddress s=wordAddress (s.getReg .x10) (8*(start+(d-2))) := by
    unfold leadingWindowAddress
    rw [offset,window]
    unfold wordAddress
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    congr 2
    omega
  have one : start+(d-2)+1=start+(d-1) := by omega
  have two : start+(d-2)+2=start+d := by omega
  have result (j : Nat) :
      leadingWindowAddress s+BitVec.ofNat 64 (16+8*j)=limbAddress (s.getReg .x10) (start+(d-2)+j) := by
    rw [address,limbAddress,wordAddress,BitVec.add_assoc,← BitVec.ofNat_add]
    congr 2
    omega
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.add_zero,Nat.mul_zero] using result 0
  · rw [← one]; exact result 1
  · rw [← two]; exact result 2

theorem run_estimateWindow (s : State) (start high shift scale b : Nat)
    (left divisor : List Nat) (norm : NormalizedDivisor s divisor shift scale b)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1236))
    (width : 2≤divisor.length) (same : left.length=divisor.length) (space : start+divisor.length<256)
    (window : s.getReg .x27=wordAddress (s.getReg .x10) (8*start))
    (lo : DigitsFrom s (s.getReg .x10) start left)
    (hi : s.getMem (limbAddress (s.getReg .x10) (start+left.length))=BitVec.ofNat 64 high)
    (leftValid : ValidLimbs left) (highFit : high<limbBase) (rSafe : SlotSafe (s.getReg .x10))
    (positive : 0<limbValue divisor) (small : limbValue (left++[high])/limbValue divisor<limbBase) :
    ∃ t steps cycles guess, Runs Program.image s t steps cycles ∧ cycles≤19 ∧
      WindowEstimate s t (limbValue (left++[high])) (limbValue divisor) guess high := by
  let d := divisor.length
  let k := d-2
  let low := left[k]?.getD 0
  let mid := left[d-1]?.getD 0
  let n := limbValue (left++[high])
  let a := n/scale
  let guess := min (limbBase-1) (a/b)
  have widthK : k+1=d-1 := by dsimp [d,k]; omega
  have widthD : k+2=d := by dsimp [d,k]; omega
  have leftLength : left.length=d := same
  have aValue : a=(2^32*high+mid)*2^shift+low/2^(32-shift) := by
    have valid : ValidLimbs (left++[high]) := by
      intro x member
      rcases List.mem_append.mp member with inside | top
      · exact leftValid x inside
      · simpa [List.mem_singleton.mp top] using highFit
    have len : (left++[high]).length=d+1 := by simp [same,d]
    have dk : d+1=k+3 := by dsimp [d,k]; omega
    have split := prefix_digits_value (left++[high]) k shift
      (by rw [len,dk]; omega) (by rw [len,dk]) (norm.shiftFit.trans (by decide)) valid
    rw [widthK,widthD,List.getElem?_append_left (by omega : d-1<left.length),
      List.getElem?_append_left (by dsimp [k]; omega : k<left.length),
      ← leftLength,List.getElem?_append_right (by omega),Nat.sub_self] at split
    dsimp only [a,n,mid,low]
    rw [norm.scaleValue]
    simpa [k,d,limbBase,leftLength] using split
  have one := norm.lower
  have pos : 0<b := by omega
  have scalePos : 0<scale := by rw [norm.scaleValue]; exact Nat.two_pow_pos _
  have around : n/limbValue divisor≤guess ∧ guess≤n/limbValue divisor+2 := by
    have normalized : limbBase≤2*(limbValue divisor/scale) := by
      rw [← norm.exactValue]
      change 2^32≤2*b
      omega
    simpa only [← norm.exactValue] using
      quotient_estimate limbBase scale n (limbValue divisor) (by decide) scalePos positive normalized small
  have guessFit : guess<limbBase := (min_le_left _ _).trans_lt (by decide)
  have topFit : high<2^32 := highFit
  have lowFit : low<2^32 := optionalLimb_valid left k leftValid
  have midFit : mid<2^32 := optionalLimb_valid left (d-1) leftValid
  have offsets := windowOffsets s d start width space norm.count window
  have highWord : s.getMem (leadingWindowAddress s+32#64)=BitVec.ofNat 64 high := by rw [offsets.2.2,← leftLength]; exact hi
  have highSafe : accessValid (leadingWindowAddress s+32#64) 8=true := by
    rw [offsets.2.2]; exact slotLimb_access rSafe _ space
  obtain ⟨leading,leadRun,l⟩ := run_leadingWindow s high shift pc highWord topFit norm.shiftFit norm.opposite highSafe
  have lStable : DigitStable s leading := by
    intro reg member
    exact l.stable reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
      (by fin_cases member <;> decide) (by fin_cases member <;> decide)
  have packedFit := normalized_word_fits high mid low shift (norm.shiftFit.trans (by decide)) midFit lowFit
  rw [← aValue] at packedFit
  by_cases fits : high<2^(32-shift)
  · have atPack : leading.pc=BitVec.ofNat 64 (4096+4*1242) := by simpa [fits] using l.pc
    have readMid : leading.getMem (leading.getReg .x8+24#64)=BitVec.ofNat 64 mid := by
      rw [l.address,offsets.2.1,l.memory]
      exact lo (d-1) (by omega)
    have readLow : leading.getMem (leading.getReg .x8+16#64)=BitVec.ofNat 64 low := by
      rw [l.address,offsets.1,l.memory]
      exact lo k (by dsimp [k]; omega)
    obtain ⟨packed,packRun,p⟩ := run_packWindow leading high mid low shift atPack l.upper readMid readLow
      ((lStable .x11 (by decide)).trans norm.shiftWord) ((lStable .x13 (by decide)).trans norm.opposite)
      lowFit norm.shiftFit
      (by rw [l.address,offsets.2.1]; exact slotLimb_access rSafe _ (by change start+(d-1)<256; omega))
      (by rw [l.address,offsets.1]; exact slotLimb_access rSafe _ (by change start+k<256; dsimp [k]; omega))
    have bReg := (p.stable .x12 (by decide) (by decide) (by decide)).trans
      ((lStable .x12 (by decide)).trans norm.leadingWord)
    have mask := (p.stable .x24 (by decide) (by decide) (by decide)).trans
      ((lStable .x24 (by decide)).trans norm.mask)
    obtain ⟨t,steps,cycles,run,cost,c⟩ := run_clampedEstimate packed a b p.pc (by rw [aValue]; exact p.word)
      bReg (packedFit.mpr fits) (norm.upper.trans (by decide)) pos mask
    refine ⟨t,_,_,guess,(leadRun.thenDo packRun).thenDo run,by omega,c.pc,c.factor,?_,guessFit,around,?_,?_⟩
    · rw [c.stable .x22 (by decide),p.stable .x22 (by decide) (by decide) (by decide)]
      exact l.upper
    · intro reg member
      rw [c.stable reg (by fin_cases member <;> decide),
        p.stable reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
          (by fin_cases member <;> decide),lStable reg member]
    · intro addr; rw [c.memory,p.memory,l.memory]
  · have atClamp : leading.pc=BitVec.ofNat 64 (4096+4*1251) := by simpa [fits] using l.pc
    obtain ⟨t,saturate,atDigit,clamped,kept,mem⟩ := run_saturate leading atClamp
    have clipped : guess=limbBase-1 := QuotientEstimate.clipped_prefix_of_overflow limbBase a b
      (by decide) pos norm.upper (by
        change 2^64≤a
        exact Nat.le_of_not_gt (fun small => fits (packedFit.mp small)))
    refine ⟨t,_,_,guess,leadRun.thenDo saturate,by decide,atDigit,?_,?_,guessFit,around,?_,?_⟩
    · rw [clipped,clamped,lStable .x24 (by decide),norm.mask]
      rfl
    · rw [kept .x22 (by decide)]; exact l.upper
    · intro reg member
      rw [kept reg (by fin_cases member <;> decide),lStable reg member]
    · intro addr; rw [mem,l.memory]

end HermiteSVP.RiscvCandidate.RadixDivision
