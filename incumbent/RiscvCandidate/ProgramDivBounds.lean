import RiscvCandidate.ProgramDivHead
import RiscvCandidate.LimbCapacity

/-! Prefix invariants and limb-capacity bounds for the actual binary division
loop. The counter is the number of dividend bits still to be read. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

def PrefixInvariant (numerator divisor remaining quotient remainder : Nat) : Prop :=
  divisor * quotient + remainder = numerator / 2 ^ remaining ∧ remainder < divisor

theorem testBit_toNat_mod (value bit : Nat) :
    (Nat.testBit value bit).toNat = value / 2 ^ bit % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (value / 2 ^ bit) with h | h <;>
    simp [h, Bool.toNat]

theorem prefix_next_bit (numerator bit : Nat) :
    2 * (numerator / 2 ^ (bit + 1)) + (Nat.testBit numerator bit).toNat =
      numerator / 2 ^ bit := by
  rw [testBit_toNat_mod, pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.div_add_mod (numerator / 2 ^ bit) 2

theorem PrefixInvariant.step {numerator divisor bit quotient remainder : Nat}
    (invariant : PrefixInvariant numerator divisor (bit + 1) quotient remainder) :
    PrefixInvariant numerator divisor bit
      (RestoringDivision.step divisor (quotient, remainder) (Nat.testBit numerator bit)).1
      (RestoringDivision.step divisor (quotient, remainder) (Nat.testBit numerator bit)).2 := by
  have next := RestoringDivision.step_spec divisor quotient remainder
    (Nat.testBit numerator bit) invariant.2
  refine ⟨?_, next.2⟩
  rw [next.1, invariant.1]
  exact prefix_next_bit numerator bit

theorem PrefixInvariant.initial (numerator divisor width : Nat)
    (positive : 0 < divisor) (fits : numerator < 2 ^ width) :
    PrefixInvariant numerator divisor width 0 0 := by
  exact ⟨by simp [Nat.div_eq_of_lt fits], positive⟩

theorem PrefixInvariant.quotient_le {numerator divisor remaining quotient remainder : Nat}
    (invariant : PrefixInvariant numerator divisor remaining quotient remainder) :
    quotient ≤ numerator := by
  have positive : 0 < divisor := Nat.zero_lt_of_lt invariant.2
  have product : quotient ≤ divisor * quotient := Nat.le_mul_of_pos_left quotient positive
  have prefixBound := Nat.div_le_self numerator (2 ^ remaining)
  have prefixValue := invariant.1
  omega

theorem PrefixInvariant.finish {numerator divisor quotient remainder : Nat}
    (invariant : PrefixInvariant numerator divisor 0 quotient remainder) :
    quotient = numerator / divisor ∧ remainder = numerator % divisor := by
  have equality : divisor * quotient + remainder = numerator := by simpa using invariant.1
  have quotientEq : numerator / divisor = quotient :=
    Nat.div_eq_of_lt_le (by nlinarith [equality]) (by nlinarith [equality, invariant.2])
  have split := Nat.div_add_mod numerator divisor
  rw [quotientEq] at split
  exact ⟨quotientEq.symm, by omega⟩

theorem limbValue_lt_width (digits : List Nat) (valid : ValidLimbs digits) :
    limbValue digits < 2 ^ (32 * digits.length) := by
  simpa only [limbBase, ← pow_mul] using limbValue_lt_pow digits valid

theorem boundary_lengths (numerator divisor remaining numeratorBits divisorBits : Nat)
    (quotientDigits remainderDigits divisorDigits : List Nat)
    (qCanonical : quotientDigits ≠ [] → quotientDigits.getLast! ≠ 0)
    (rCanonical : remainderDigits ≠ [] → remainderDigits.getLast! ≠ 0)
    (dCanonical : divisorDigits ≠ [] → divisorDigits.getLast! ≠ 0)
    (divisorValue : limbValue divisorDigits = divisor)
    (numeratorBound : numerator ≤ 2 ^ numeratorBits) (divisorBound : divisor ≤ 2 ^ divisorBits)
    (invariant : PrefixInvariant numerator divisor remaining
      (limbValue quotientDigits) (limbValue remainderDigits)) :
    quotientDigits.length ≤ numeratorBits / 32 + 1 ∧
      remainderDigits.length ≤ divisorBits / 32 + 1 ∧
      divisorDigits.length ≤ divisorBits / 32 + 1 := by
  refine ⟨LimbCapacity.length_le_of_le_pow quotientDigits numeratorBits qCanonical
    (invariant.quotient_le.trans numeratorBound), ?_, ?_⟩
  · exact LimbCapacity.length_le_of_le_pow remainderDigits divisorBits rCanonical
      (invariant.2.le.trans divisorBound)
  · apply LimbCapacity.length_le_of_le_pow divisorDigits divisorBits dCanonical
    rw [divisorValue]
    exact divisorBound

theorem shifted_remainder_length (digits : List Nat) (divisor carry divisorBits : Nat)
    (valid : ValidLimbs digits) (canonical : digits ≠ [] → digits.getLast! ≠ 0)
    (small : limbValue digits < divisor) (bounded : divisor ≤ 2 ^ divisorBits) (bit : carry < 2) :
    (shiftedDigits digits carry).length ≤ divisorBits / 32 + 1 := by
  have value : limbValue (shiftedDigits digits carry) < 2 ^ (divisorBits + 1) := by
    rw [shiftedDigits_value digits carry valid bit]
    rw [pow_succ]
    omega
  have result := LimbCapacity.length_le_of_lt_pow (shiftedDigits digits carry) (divisorBits + 1)
    (shiftedDigits_canonical digits carry valid bit canonical) value
  omega

theorem headDigits_length (state : State) (digits : List Nat) (divisor divisorBits : Nat)
    (stored : Stores state remainderAddress false digits)
    (small : limbValue digits < divisor) (bounded : divisor ≤ 2 ^ divisorBits) :
    (headDigits state digits).length ≤ divisorBits / 32 + 1 :=
  shifted_remainder_length digits divisor (selectedBit state).toNat divisorBits stored.2.2.2.1
    stored.2.2.2.2.2.1 small bounded (selectedBit_lt_two state)

/-- The number of quotient limbs which may already be live with `bit + 1`
dividend bits still unread. -/
def liveQuotient (cap quotientBits bit : Nat) : Nat :=
  min cap ((quotientBits + 31 - bit) / 32)

theorem PrefixInvariant.quotient_le_shifted {num den remaining q r : Nat}
    (invariant : PrefixInvariant num den remaining q r) :
    q ≤ (num / den) / 2^remaining := by
  have positive : 0 < den := Nat.zero_lt_of_lt invariant.2
  have power : 0 < 2^remaining := Nat.two_pow_pos _
  have prod : den*q ≤ num/2^remaining := by have h := invariant.1; omega
  rw [Nat.le_div_iff_mul_le power] at prod
  rw [Nat.le_div_iff_mul_le power, Nat.le_div_iff_mul_le positive]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using prod

theorem liveQuotient_bound {num den bit quotientBits cap r : Nat} (digits : List Nat)
    (canonical : digits ≠ [] → digits.getLast! ≠ 0) (lengthBound : digits.length ≤ cap)
    (inv : PrefixInvariant num den (bit+1) (limbValue digits) r)
    (valueBound : num/den ≤ 2^quotientBits) :
    digits.length ≤ liveQuotient cap quotientBits bit := by
  apply le_min lengthBound
  have small := inv.quotient_le_shifted.trans (Nat.div_le_div_right valueBound)
  by_cases before : bit < quotientBits
  · have exponent : quotientBits = quotientBits-(bit+1)+(bit+1) := by omega
    have shift : 2^quotientBits / 2^(bit+1) = 2^(quotientBits-(bit+1)) := by
      conv_lhs => rw [exponent, pow_add]
      exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
    rw [shift] at small
    have width := LimbCapacity.length_le_of_le_pow digits _ canonical small
    omega
  · have zero : 2^quotientBits / 2^(bit+1) = 0 :=
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [zero] at small
    have width := LimbCapacity.length_le_of_lt_capacity digits 0 canonical (by simpa using small)
    omega

/-- Sum of rounded-up limb counts for bit widths from one through `width`. -/
def uncappedLimbPrefix (width : Nat) : Nat :=
  let blocks := width/32
  16 * blocks * (blocks+1) + (width%32) * (blocks+1)

theorem uncappedLimbPrefix_succ (width : Nat) :
    uncappedLimbPrefix (width+1) = uncappedLimbPrefix width + (width/32+1) := by
  unfold uncappedLimbPrefix
  by_cases boundary : width % 32 = 31
  · rw [show (width+1)/32 = width/32+1 by omega, show (width+1)%32 = 0 by omega, boundary]
    ring
  · rw [show (width+1)/32 = width/32 by omega, show (width+1)%32 = width%32+1 by omega]
    ring

def cappedLimbPrefix (cap width : Nat) : Nat :=
  uncappedLimbPrefix width - uncappedLimbPrefix (width-32*cap)

theorem uncappedLimbPrefix_mono : Monotone uncappedLimbPrefix :=
  monotone_nat_of_le_succ fun n => by rw [uncappedLimbPrefix_succ]; omega

theorem cappedLimbPrefix_succ (cap width : Nat) :
    cappedLimbPrefix cap (width+1) = cappedLimbPrefix cap width + min cap (width/32+1) := by
  have mono := uncappedLimbPrefix_mono (show width-32*cap ≤ width by omega)
  unfold cappedLimbPrefix
  rw [uncappedLimbPrefix_succ]
  by_cases overflow : 32*cap ≤ width
  · rw [show width+1-32*cap = width-32*cap+1 by omega, uncappedLimbPrefix_succ,
      Nat.min_eq_left (by omega)]
    have diff : (width-32*cap)/32 = width/32-cap := by omega
    rw [diff]
    omega
  · have zero : width-32*cap = 0 := by omega
    rw [show width+1-32*cap = 0 by omega, zero, Nat.min_eq_right (by omega)]
    have atZero : uncappedLimbPrefix 0 = 0 := rfl
    rw [atZero]
    omega

theorem cappedLimbPrefix_mono (cap : Nat) : Monotone (cappedLimbPrefix cap) :=
  monotone_nat_of_le_succ fun n => by rw [cappedLimbPrefix_succ]; omega

def limbWork (cap quotientBits remaining : Nat) : Nat :=
  cappedLimbPrefix cap quotientBits - cappedLimbPrefix cap (quotientBits-remaining)

theorem limbWork_step (cap quotientBits bit : Nat) :
    limbWork cap quotientBits (bit+1) = limbWork cap quotientBits bit + liveQuotient cap quotientBits bit := by
  unfold limbWork liveQuotient
  by_cases before : bit < quotientBits
  · have mono := cappedLimbPrefix_mono cap (show quotientBits-bit ≤ quotientBits by omega)
    rw [show quotientBits-bit = quotientBits-(bit+1)+1 by omega, cappedLimbPrefix_succ] at mono ⊢
    rw [show (quotientBits-(bit+1))/32+1 = (quotientBits+31-bit)/32 by omega] at mono ⊢
    omega
  · rw [show quotientBits-(bit+1)=0 by omega, show quotientBits-bit=0 by omega,
      show (quotientBits+31-bit)/32=0 by omega, Nat.min_zero, Nat.add_zero]

theorem limbWork_mono {cap₁ cap₂ bits count₁ count₂ : Nat}
    (hcap : cap₁ ≤ cap₂) (hcount : count₁ ≤ count₂) :
    limbWork cap₁ bits count₁ ≤ limbWork cap₂ bits count₂ := by
  have same : ∀ n, limbWork cap₁ bits n ≤ limbWork cap₂ bits n := by
    intro n
    induction n with
    | zero => simp [limbWork]
    | succ n ih =>
      rw [limbWork_step, limbWork_step]
      exact Nat.add_le_add ih (min_le_min hcap le_rfl)
  have ordered : Monotone (limbWork cap₂ bits) :=
    monotone_nat_of_le_succ fun n => by rw [limbWork_step]; omega
  exact (same count₁).trans (ordered hcount)


def widthCutoff (numeratorLength divisorLength : Nat) : Nat :=
  32 * (numeratorLength + 1 - divisorLength)

/-- Count bits whose prefix may reach the divisor's canonical limb length. -/
def phaseCutoff (dividend divisor numeratorBits quotientBits : Nat) : Nat :=
  min (widthCutoff dividend divisor)
    (min (numeratorBits + 1 - 32 * (divisor - 1)) (quotientBits + 33))

def expensiveBitBudget (divisor : Nat) : Nat :=
  87 + 29 * divisor

def threePhase (cheap compare expensive cut qCut remaining : Nat) : Nat :=
  cheap * (remaining-cut) + compare * (min remaining cut-qCut) +
    expensive * min (min remaining cut) qCut

theorem threePhase_step (cheap compare expensive cut qCut bit : Nat) :
    threePhase cheap compare expensive cut qCut (bit+1) =
      threePhase cheap compare expensive cut qCut bit +
        (if bit<cut then if bit<qCut then expensive else compare else cheap) := by
  unfold threePhase
  by_cases reachesWidth : bit < cut
  · have remains : bit+1 ≤ cut := by omega
    simp only [if_pos reachesWidth, Nat.min_eq_left reachesWidth.le, Nat.min_eq_left remains,
      Nat.sub_eq_zero_of_le reachesWidth.le, Nat.sub_eq_zero_of_le remains,
      Nat.mul_zero, Nat.zero_add]
    by_cases needsSubtract : bit < qCut
    · have below : bit+1 ≤ qCut := by omega
      simp only [if_pos needsSubtract, Nat.min_eq_left needsSubtract.le, Nat.min_eq_left below,
        Nat.sub_eq_zero_of_le needsSubtract.le, Nat.sub_eq_zero_of_le below,
        Nat.mul_zero, Nat.zero_add, Nat.mul_succ]
    · have before : qCut ≤ bit := by omega
      have after : qCut ≤ bit+1 := by omega
      have plus : bit+1-qCut = bit-qCut+1 := by omega
      simp only [if_neg needsSubtract, Nat.min_eq_right before, Nat.min_eq_right after, plus, Nat.mul_succ]
      omega
  · have before : cut ≤ bit := by omega
    have after : cut ≤ bit+1 := by omega
    have plus : bit+1-cut = bit-cut+1 := by omega
    simp only [if_neg reachesWidth, Nat.min_eq_right before, Nat.min_eq_right after, plus, Nat.mul_succ]
    omega

theorem threePhase_mono {cheap compare exp₁ exp₂ cut₁ cut₂ qCut rem₁ rem₂ : Nat}
    (cheapOrder : rem₁-cut₁ ≤ rem₂-cut₂)
    (cutOrder : cut₁ ≤ cut₂) (remainingOrder : rem₁ ≤ rem₂)
    (expOrder : exp₁ ≤ exp₂) :
    threePhase cheap compare exp₁ cut₁ qCut rem₁ ≤
      threePhase cheap compare exp₂ cut₂ qCut rem₂ := by
  have mid := min_le_min remainingOrder cutOrder
  apply Nat.add_le_add _ (Nat.mul_le_mul expOrder (min_le_min mid le_rfl))
  exact Nat.add_le_add (Nat.mul_le_mul_left _ cheapOrder)
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right mid _))

def phaseBudget (dividend divisor numeratorBits quotientBits remaining : Nat) : Nat :=
  let cutoff := phaseCutoff dividend divisor numeratorBits quotientBits
  threePhase (48+9*divisor) (48+19*divisor) (expensiveBitBudget divisor)
    cutoff (quotientBits+1) remaining +
    9 * limbWork (dividend+1-divisor) quotientBits (min remaining cutoff)

theorem phaseBudget_step (dividend divisor numeratorBits quotientBits bit : Nat) :
    phaseBudget dividend divisor numeratorBits quotientBits (bit+1) =
      phaseBudget dividend divisor numeratorBits quotientBits bit +
      (if bit < phaseCutoff dividend divisor numeratorBits quotientBits then
        if bit < quotientBits+1 then expensiveBitBudget divisor +
          9 * liveQuotient (dividend+1-divisor) quotientBits bit
        else 48+19*divisor
       else 48+9*divisor) := by
  dsimp only [phaseBudget]
  rw [threePhase_step]
  split <;> rename_i reaches
  · rw [Nat.min_eq_left (by omega : bit ≤ phaseCutoff _ _ _ _),
      Nat.min_eq_left (by omega : bit+1 ≤ phaseCutoff _ _ _ _), limbWork_step]
    split <;> rename_i expensive
    · omega
    · have empty : liveQuotient (dividend+1-divisor) quotientBits bit = 0 := by
        unfold liveQuotient
        rw [show (quotientBits+31-bit)/32 = 0 by omega, Nat.min_zero]
      rw [empty]
      omega
  · rw [Nat.min_eq_right (by omega : phaseCutoff _ _ _ _ ≤ bit),
      Nat.min_eq_right (by omega : phaseCutoff _ _ _ _ ≤ bit+1)]
    omega

theorem prefix_lt_of_bit_ge_cutoff {num bit left right : Nat}
    (numBound : num < 2 ^ (32 * left)) (late : widthCutoff left right ≤ bit) :
    num / 2^bit < 2^(32*(right-1)) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add]
  apply numBound.trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold widthCutoff at late
  omega

theorem quotient_lt_of_divisor_length {num den remaining q r left right : Nat}
    (numBound : num < 2 ^ (32 * left)) (denBound : 2 ^ (32 * (right-1)) ≤ den)
    (inv : PrefixInvariant num den remaining q r) :
    q < 2 ^ widthCutoff left right := by
  by_contra! bad
  have exponents : 32 * left ≤ 32 * (right-1) + widthCutoff left right := by
    unfold widthCutoff
    omega
  have wide : 2^(32*left) ≤ 2^(32*(right-1)) * 2^(widthCutoff left right) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) exponents
  have prod := wide.trans (Nat.mul_le_mul denBound bad)
  have prefixEq := inv.1
  have prefixBound := Nat.div_le_self num (2^remaining)
  omega

theorem prefix_lt_of_quotient_bits {num den bit right bits : Nat}
    (denBound : den < 2 ^ (32 * right)) (denPositive : 0 < den)
    (bounded : num / den ≤ 2^bits) (late : bits + 33 ≤ bit) :
    num / 2^bit < 2^(32*(right-1)) := by
  have numBound : num < (2^bits+1)*den :=
    (Nat.div_lt_iff_lt_mul denPositive).mp (Nat.lt_succ_of_le bounded)
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  have first : 2^bits + 1 ≤ 2^(bits+1) := by
    rw [pow_succ]
    have one : 1 ≤ 2^bits := Nat.two_pow_pos _
    omega
  have second : (2^bits+1)*den ≤ 2^(bits+1) * 2^(32*right) :=
    Nat.mul_le_mul first denBound.le
  rw [← pow_add] at second ⊢
  exact numBound.trans_le (second.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem PrefixInvariant.quotient_le_div {num den rem q r : Nat}
    (inv : PrefixInvariant num den rem q r) : q ≤ num / den := by
  have pos := Nat.zero_lt_of_lt inv.2
  apply (Nat.le_div_iff_mul_le pos).mpr
  have eq := inv.1
  have h := Nat.div_le_self num (2^rem)
  rw [Nat.mul_comm]
  omega

theorem prefix_lt_of_num_bits {num bit right bits : Nat}
    (numBound : num ≤ 2 ^ bits) (late : bits + 1 - 32*(right-1) ≤ bit) :
    num / 2^bit < 2^(32*(right-1)) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add]
  apply numBound.trans_lt
  exact Nat.pow_lt_pow_right (by decide) (by omega)


theorem phaseBudget_mono_left {first second divisor numeratorBits quotientBits : Nat}
    (ordered : first ≤ second) :
    phaseBudget first divisor numeratorBits quotientBits (widthCutoff first divisor) ≤
      phaseBudget second divisor numeratorBits quotientBits (widthCutoff second divisor) := by
  have width_mono : widthCutoff first divisor ≤ widthCutoff second divisor := by
    unfold widthCutoff
    omega
  have cutoff_mono : phaseCutoff first divisor numeratorBits quotientBits ≤
      phaseCutoff second divisor numeratorBits quotientBits :=
    min_le_min width_mono le_rfl
  have cheap_mono : widthCutoff first divisor - phaseCutoff first divisor numeratorBits quotientBits ≤
      widthCutoff second divisor - phaseCutoff second divisor numeratorBits quotientBits := by
    unfold phaseCutoff
    omega
  unfold phaseBudget
  apply Nat.add_le_add (threePhase_mono cheap_mono cutoff_mono width_mono le_rfl)
  exact Nat.mul_le_mul_left _ (limbWork_mono (by omega) (min_le_min width_mono cutoff_mono))

theorem numerator_length_from_quotient (numerator divisor : List Nat) (qBits : Nat)
    (numCanonical : numerator ≠ [] → numerator.getLast! ≠ 0)
    (denValid : ValidLimbs divisor) (denPositive : 0 < limbValue divisor)
    (bounded : limbValue numerator / limbValue divisor ≤ 2^qBits) :
    numerator.length ≤ divisor.length + (qBits+32)/32 := by
  have numBound : limbValue numerator < (2^qBits+1)*limbValue divisor :=
    (Nat.div_lt_iff_lt_mul denPositive).mp (Nat.lt_succ_of_le bounded)
  have next : 2^qBits+1 ≤ 2^(qBits+1) := by
    rw [pow_succ]
    have one := Nat.two_pow_pos qBits
    omega
  have widened := numBound.trans_le (Nat.mul_le_mul_right (limbValue divisor) next)
  have bound := widened.trans (Nat.mul_lt_mul_of_pos_left
    (limbValue_lt_width divisor denValid) (Nat.two_pow_pos (qBits+1)))
  rw [← pow_add] at bound
  have lengths := LimbCapacity.length_le_of_lt_pow numerator _ numCanonical bound
  omega

/-- The dividend fits both its own bit cap and the size implied by its quotient. -/
def phaseNumeratorCap (numeratorBits quotientBits divisorLength : Nat) : Nat :=
  min (numeratorBits / 32 + 1) (divisorLength + (quotientBits + 32) / 32)

def phaseSup (numeratorBits divisorBits quotientBits : Nat) : Nat :=
  (Finset.range (divisorBits / 32 + 1)).sup fun i =>
    let divisorLength := i+1
    let numeratorCap := phaseNumeratorCap numeratorBits quotientBits divisorLength
    phaseBudget numeratorCap divisorLength numeratorBits quotientBits
      (widthCutoff numeratorCap divisorLength)

theorem phaseBudget_le_sup {numerator divisor numeratorBits divisorBits quotientBits : Nat}
    (ncap : numerator ≤ phaseNumeratorCap numeratorBits quotientBits divisor)
    (dcap : divisor ≤ divisorBits / 32 + 1) (positive : 0 < divisor) :
    phaseBudget numerator divisor numeratorBits quotientBits (widthCutoff numerator divisor) ≤
      phaseSup numeratorBits divisorBits quotientBits := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : divisor ≠ 0)
  apply (phaseBudget_mono_left ncap).trans
  unfold phaseSup
  apply Finset.le_sup (f := fun (j : Nat) =>
    phaseBudget (phaseNumeratorCap numeratorBits quotientBits (j+1)) (j+1)
      numeratorBits quotientBits
      (widthCutoff (phaseNumeratorCap numeratorBits quotientBits (j+1)) (j+1)))
  exact Finset.mem_range.mpr (by omega)

theorem prefix_lt_divisor_of_quotient_bits {num den qBits bit : Nat}
    (positive : 0 < den) (bounded : num / den ≤ 2 ^ qBits) (h : qBits+1 ≤ bit) :
    num / 2^bit < den := by
  have full : num < (2^qBits+1)*den :=
    (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_of_le bounded)
  have factor : 2^qBits+1 ≤ 2^bit := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) h)
    rw [pow_succ]
    have powPos := Nat.two_pow_pos qBits
    omega
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos bit)).mpr
  rw [Nat.mul_comm]
  exact full.trans_le (Nat.mul_le_mul_right den factor)


end HermiteSVP.RiscvCandidate.ProgramDiv
