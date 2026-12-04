import RiscvCandidate.ProgramEstimateBody
import RiscvCandidate.ProgramEstimateOutput

namespace HermiteSVP.RiscvCandidate.QuotientEstimate

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (remainderAddress LoopLayout)
open ProgramDivSeed (wordNat)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private theorem header_misses {s t : State} (w : HeaderResult s t) (address : Word)
    (qOutside : OutsideSlot address (s.getReg .x16))
    (rOutside : OutsideSlot address (s.getReg .x10)) :
    t.getMem address=s.getMem address := by
  have r0 : address≠s.getReg .x10 := by simpa [wordAddress] using rOutside 0 (by decide)
  have r8 : address≠s.getReg .x10+8 := rOutside 8 (by decide)
  have q0 : address≠s.getReg .x16 := by simpa [wordAddress] using qOutside 0 (by decide)
  have q8 : address≠s.getReg .x16+8 := qOutside 8 (by decide)
  have q16 : address≠s.getReg .x16+16 := qOutside 16 (by decide)
  rw [w.memory,if_neg r8,if_neg r0,if_neg q16,if_neg q8,if_neg q0]

private theorem slot_offset_neq (base : Word) (safe : SlotSafe base)
    (i j : Nat) (hi : i<4096) (hj : j<4096) (different : i≠j) :
    wordAddress base i≠wordAddress base j :=
  (wordAddress_injective safe i j (by change i ≤ 4096; omega) (by change j ≤ 4096; omega)).not.mpr different

private theorem header_quotient {s t : State} (w : HeaderResult s t) (q : Nat)
    (qReg : s.getReg .x21=BitVec.ofNat 64 q) (qFits : q<limbBase)
    (qSafe : SlotSafe (s.getReg .x16)) (rSafe : SlotSafe (s.getReg .x10))
    (apart : SlotsDisjoint (s.getReg .x16) (s.getReg .x10)) :
    ∃ digits, Stores t (s.getReg .x16) false digits ∧ limbValue digits=q := by
  let base := s.getReg .x16
  let rem := s.getReg .x10
  have consider (i : Nat) (inside : i<4096) :
      t.getMem (wordAddress base i) =
        if wordAddress base i=base+16 then BitVec.ofNat 64 q
        else if wordAddress base i=base+8 then BitVec.ofNat 64 (if q=0 then 0 else 1)
        else if wordAddress base i=base then 0 else s.getMem (wordAddress base i) := by
    have outside : OutsideSlot (wordAddress base i) rem :=
      outside_of_disjoint qSafe rSafe apart i inside
    have n0 : wordAddress base i≠rem := by simpa [wordAddress] using outside 0 (by decide)
    have n8 : wordAddress base i≠rem+8 := outside 8 (by decide)
    rw [w.memory,if_neg n8,if_neg n0,qReg,indicator_nat q qFits]
  have sign : t.getMem base=0#64 := by
    have a : base≠base+16 := by
      simpa [wordAddress] using slot_offset_neq base qSafe 0 16 (by decide) (by decide) (by decide)
    have b : base≠base+8 := by
      simpa [wordAddress] using slot_offset_neq base qSafe 0 8 (by decide) (by decide) (by decide)
    simpa [wordAddress,a,b] using consider 0 (by decide)
  have length : t.getMem (base+8)=BitVec.ofNat 64 (if q=0 then 0 else 1) := by
    have apart : base+8≠base+16 := by
      simpa [wordAddress] using slot_offset_neq base qSafe 8 16 (by decide) (by decide) (by decide)
    simpa [wordAddress,apart] using consider 8 (by decide)
  have value : t.getMem (limbAddress base 0)=BitVec.ofNat 64 q := by
    simpa [wordAddress,limbAddress] using consider 16 (by decide)
  by_cases zero : q=0
  · refine ⟨[],⟨sign,?_,by decide,by simp [ValidLimbs],fun _ => rfl,by simp,?_⟩,by simp [zero,limbValue]⟩
    · simpa [zero] using length
    · intro i; exact Fin.elim0 i
  · refine ⟨[q],⟨sign,?_,(by change 1≤256; decide),?_,fun _ => rfl,?_,?_⟩,by simp [limbValue]⟩
    · simpa [zero] using length
    · simpa [ValidLimbs]
    · simp [zero]
    · intro i
      have first : i.val=0 := Fin.val_eq_zero i
      simpa [first] using value

private theorem header_remainder {s t : State} (w : HeaderResult s t) (digits : List Nat) (d : Nat)
    (count : s.getReg .x23=BitVec.ofNat 64 d) (length : digits.length=d+1)
    (space : digits.length≤256) (valid : ValidLimbs digits) (data : DigitsFrom s (s.getReg .x10) 0 digits)
    (qSafe : SlotSafe (s.getReg .x16)) (rSafe : SlotSafe (s.getReg .x10))
    (apart : SlotsDisjoint (s.getReg .x16) (s.getReg .x10)) :
    RawStores t (t.getReg .x10) false digits := by
  rw [w.stable .x10 (by decide) (by decide)]
  let base := s.getReg .x10
  refine ⟨?_,?_,space,valid,?_⟩
  · have longer : base≠base+8 := by
      simpa [wordAddress] using slot_offset_neq base rSafe 0 8 (by decide) (by decide) (by decide)
    change t.getMem base=0#64
    rw [w.memory,if_neg longer,if_pos rfl]
    rfl
  · change t.getMem (base+8)=BitVec.ofNat 64 digits.length
    rw [w.memory,if_pos rfl,count,length,BitVec.ofNat_add]
    rfl
  · intro i
    have inside : i.val<256 := i.isLt.trans_le space
    have outside : OutsideSlot (limbAddress base i.val) (s.getReg .x16) :=
      outside_of_disjoint rSafe qSafe apart.symm (16+8*i.val) (by omega)
    have q0 : limbAddress base i.val≠s.getReg .x16 := by simpa [wordAddress] using outside 0 (by decide)
    have q8 : limbAddress base i.val≠s.getReg .x16+8 := outside 8 (by decide)
    have q16 : limbAddress base i.val≠s.getReg .x16+16 := outside 16 (by decide)
    have lo := ProgramNormalize.limb_ne_headers rSafe i.val inside
    have r0 : limbAddress base i.val≠base := lo.1
    have r8 : limbAddress base i.val≠base+8 := lo.2
    change t.getMem (limbAddress base i.val)=_
    rw [w.memory,if_neg r8,if_neg r0,if_neg q16,if_neg q8,if_neg q0]
    have digit := data i.val i.isLt
    simpa only [Nat.zero_add,List.getElem?_eq_getElem i.isLt,Option.getD_some] using digit

def EstimateNormalizer : Prop :=
  ∀ state digits, state.pc=BitVec.ofNat 64 (4096+4*552) →
    RawStores state (state.getReg .x10) false digits →
    SlotSafe (state.getReg .x10) →
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps≤8*digits.length+7 ∧ ProgramNormalize.LoopResult state finish false digits

structure EstimateFinished (s t : State) (numerator divisor quotient remainder : List Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*868)
  quotientStored : Stores t (s.getReg .x16) false quotient
  remainderStored : Stores t (s.getReg .x10) false remainder
  quotientValue : limbValue quotient=limbValue numerator/limbValue divisor
  remainderValue : limbValue remainder=limbValue numerator%limbValue divisor
  counter : t.getReg .x20=0
  stable : ∀ reg ∈ [Reg.x2,.x10,.x16,.x17,.x18,.x19], t.getReg reg=s.getReg reg
  memory : ∀ address, OutsideSlot address (s.getReg .x16) →
    OutsideSlot address (s.getReg .x10) → t.getMem address=s.getMem address

theorem run_finishEstimate {start s : State} {numerator divisor raw : List Nat}
    (body : BodyResult start s numerator divisor raw)
    (qFits : limbValue numerator/limbValue divisor<limbBase)
    (space : divisor.length<256)
    (qSafe : SlotSafe (s.getReg .x16)) (rSafe : SlotSafe (s.getReg .x10))
    (apart : SlotsDisjoint (s.getReg .x16) (s.getReg .x10))
    (normalize : EstimateNormalizer) :
    ∃ finish steps quotient remainder, Runs Program.image s finish steps steps ∧
      steps≤8*(divisor.length+1)+17 ∧ EstimateFinished s finish numerator divisor quotient remainder := by
  obtain ⟨headed,headRun,header⟩ := run_outputHeaders s body.pc qSafe rSafe
  have remPointer := header.stable .x10 (by decide) (by decide)
  have rawStored := header_remainder header raw divisor.length body.count body.length
    (by rw [body.length]; omega) body.valid (by rw [body.stable .x10 (by decide)]; exact body.stored)
    qSafe rSafe apart
  obtain ⟨quotient,qStored,qValue⟩ := header_quotient header _ body.quotient qFits qSafe rSafe apart
  obtain ⟨normal,n,normalRun,normalCost,norm⟩ :=
    normalize headed raw header.pc rawStored (by rwa [remPointer])
  obtain ⟨sign,remainder,rStored,rValue,_⟩ := norm.1
  have signZero := stored_nonnegative_sign normal _ sign remainder rStored (by
    rw [rValue]; simp [signedLimbValue])
  subst sign
  rw [remPointer] at rStored
  have rExact : limbValue remainder=limbValue raw := by
    have eq : (limbValue remainder : Int) = (limbValue raw : Int) := by
      simpa [signedLimbValue] using rValue
    exact_mod_cast eq
  have normalPC : normal.pc=BitVec.ofNat 64 (4096+4*1179) := by
    rw [norm.2.2.2,header.ret]; rfl
  obtain ⟨finish,exitRun,exit⟩ := run_exitEstimate normal normalPC
  have normalMisses (address : Word) (outside : OutsideSlot address (s.getReg .x10)) :
      normal.getMem address=headed.getMem address := by
    apply norm.2.2.1
    · rw [remPointer]; simpa [wordAddress] using outside 0 (by decide)
    · rw [remPointer]; exact outside 8 (by decide)
  refine ⟨finish,_,quotient,remainder,(headRun.thenDo normalRun).thenDo exitRun,by rw [body.length] at normalCost; omega,
    exit.pc,?_,?_,qValue,rExact.trans body.value,exit.counter,?_,?_⟩
  · apply stores_of_slot_memory headed finish _ false quotient qStored
    intro offset inside
    rw [exit.memory,normalMisses]
    exact outside_of_disjoint qSafe rSafe apart offset inside
  · exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ rStored exit.memory
  · intro reg member
    rw [exit.stable reg (by fin_cases member <;> decide),
      norm.2.1 reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
        (by fin_cases member <;> decide),
      header.stable reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)]
  · intro addr qOut rOut
    rw [exit.memory,normalMisses addr rOut,header_misses header addr qOut rOut]

end HermiteSVP.RiscvCandidate.QuotientEstimate
