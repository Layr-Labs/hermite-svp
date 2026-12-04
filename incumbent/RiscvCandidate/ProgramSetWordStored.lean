import RiscvCandidate.ProgramSetWord

/-! Canonical storage postcondition for the concrete signed-word conversion. -/
namespace HermiteSVP.RiscvCandidate.ProgramSetWord
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

theorem wordMagnitude_zero (word : BitVec 64) : wordMagnitude word=0#64 ↔ word=0#64 := by
  unfold wordMagnitude
  split_ifs <;> bv_decide

theorem widthFor_zero (word : BitVec 64) : widthFor word=.zero ↔ word=0#64 := by
  rw [←wordDigits_zero]
  unfold widthFor wordDigits
  split_ifs <;> simp

private theorem offsets_distinct (base : BitVec 64) :
    base≠base+8#64 ∧ base≠base+16#64 ∧ base≠base+24#64 ∧
    base+8#64≠base+16#64 ∧ base+8#64≠base+24#64 ∧ base+16#64≠base+24#64 := by
  bv_decide

/-- Both limb cells are initialized, even when canonical zero uses no limbs.
The fixed-width initial Gram dot product reads this low cell directly. -/
theorem wordEnd_limbCells (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*534)) :
    (wordEnd state).getMem (state.getReg .x10+16#64)=
      (wordMagnitude (state.getReg .x11) <<< 32) >>> 32 ∧
    (wordEnd state).getMem (state.getReg .x10+24#64)=wordMagnitude (state.getReg .x11) >>> 32 := by
  have h:=offsets_distinct (state.getReg .x10)
  have memory:=(wordEnd_fields state pc).2.2
  constructor
  · rw [memory]
    simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,Ne.symm h.2.1,Ne.symm h.2.2.2.1]
  · rw [memory]
    simp [h.2.2.1,h.2.2.2.2.1,Ne.symm h.2.2.1,Ne.symm h.2.2.2.2.1]

theorem digitsAt_word (state : State) (base word : BitVec 64)
    (low : state.getMem (base+16#64)=(word <<< 32) >>> 32)
    (high : state.getMem (base+24#64)=word >>> 32) :
    DigitsAt state base (wordDigits word) := by
  have low' : state.getMem (base+16#64)=BitVec.ofNat 64 (word.toNat%limbBase) := by
    rw [←lowLimb32_toNat word,BitVec.ofNat_toNat];exact low
  have high' : state.getMem (base+24#64)=BitVec.ofNat 64 (word.toNat/limbBase) := by
    rw [←highLimb32_toNat word,BitVec.ofNat_toNat];exact high
  by_cases hhigh : word.toNat/limbBase=0
  · by_cases hlow : word.toNat%limbBase=0
    · simp only [wordDigits,hhigh,hlow,ite_true]
      intro i;exact Fin.elim0 i
    · simp only [wordDigits,hhigh,hlow,ite_true,ite_false]
      intro i;fin_cases i;exact low'
  · simp only [wordDigits,hhigh,ite_false]
    intro i;fin_cases i
    · exact low'
    · exact high' 

/-- The completed conversion stores the original signed input exactly. -/
theorem wordEnd_stores (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*534)) :
    Stores (wordEnd state) (state.getReg .x10) (wordNegative (state.getReg .x11))
      (wordDigits (wordMagnitude (state.getReg .x11))) := by
  let word:=state.getReg .x11
  let magnitude:=wordMagnitude word
  have h:=offsets_distinct (state.getReg .x10)
  have memory:=(wordEnd_fields state pc).2.2
  have zeroSign : widthFor magnitude=.zero → wordNegative word=false := by
    intro hz
    have wordZero:word=0#64 := (wordMagnitude_zero word).mp ((widthFor_zero magnitude).mp hz)
    rw [wordZero];rfl
  refine ⟨?_,?_,?_,wordDigits_valid magnitude,?_,wordDigits_canonical magnitude,?_⟩
  · rw [memory]
    by_cases zero : widthFor magnitude=.zero
    · have sign:=zeroSign zero
      simp only [word,magnitude] at zero sign
      simp [h.1,h.2.1,h.2.2.1,zero,sign]
    · simp only [word,magnitude] at zero
      simp [h.1,h.2.1,h.2.2.1,zero]
  · rw [memory];simp
  · have bound:=wordDigits_length magnitude
    change (wordDigits magnitude).length≤256
    omega
  · intro zero
    have wordZero:word=0#64 := (wordMagnitude_zero word).mp ((wordDigits_zero magnitude).mp zero)
    change wordNegative word=false
    rw [wordZero];rfl
  · have cells:=wordEnd_limbCells state pc
    exact digitsAt_word (wordEnd state) (state.getReg .x10) magnitude cells.1 cells.2

theorem wordEnd_value (state : State) :
    signedLimbValue (wordNegative (state.getReg .x11))
      (wordDigits (wordMagnitude (state.getReg .x11)))=(state.getReg .x11).toInt := by
  simp only [signedLimbValue,wordDigits_value]
  exact signed_wordMagnitude (state.getReg .x11)

end HermiteSVP.RiscvCandidate.ProgramSetWord
