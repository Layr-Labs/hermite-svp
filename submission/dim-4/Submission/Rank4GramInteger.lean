import Submission.Rank4Prepare

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

abbrev regInt (s : State) (r : Reg) : Int := (s.getReg r).toInt

def C0I (s : State) : Int := regInt s .x18*regInt s .x19-regInt s .x21*regInt s .x21
def C1I (s : State) : Int := regInt s .x21*regInt s .x23-regInt s .x19*regInt s .x22
def C2I (s : State) : Int := regInt s .x21*regInt s .x22-regInt s .x18*regInt s .x23

def gramDenI (s : State) : Int :=
  C0I s*regInt s .x20+C1I s*regInt s .x22+C2I s*regInt s .x23

def gramNumI (s : State) : Int :=
  C0I s*regInt s .x26+C1I s*regInt s .x24+C2I s*regInt s .x25

theorem ofInt_sub128 (x y : Int) :
    BitVec.ofInt 128 (x-y) = BitVec.ofInt 128 x - BitVec.ofInt 128 y := by
  rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.add_neg_eq_sub]

theorem gramDen_ofInt (s : State) : gramDen s = BitVec.ofInt 128 (gramDenI s) := by
  simp only [gramDen,gramDenI,C0,C1,C2,C0I,C1I,C2I,reg128,BitVec.signExtend,
    ← BitVec.ofInt_mul,← BitVec.ofInt_add,← ofInt_sub128]

theorem gramNum_ofInt (s : State) : gramNum s = BitVec.ofInt 128 (gramNumI s) := by
  simp only [gramNum,gramNumI,C0,C1,C2,C0I,C1I,C2I,reg128,BitVec.signExtend,
    ← BitVec.ofInt_mul,← BitVec.ofInt_add,← ofInt_sub128]

/-- Every Gram/cofactor input fits 41 signed bits, including the larger
    target in the final enumeration. The caller must establish this invariant. -/
def GramBounds (s : State) : Prop :=
  ∀ r : Reg, r ∈ ([.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26] : List Reg) →
    |regInt s r| ≤ (2:Int)^40

theorem abs_cofactor_bound {a b c d : Int}
    (ha : |a|≤(2:Int)^40) (hb : |b|≤(2:Int)^40)
    (hc : |c|≤(2:Int)^40) (hd : |d|≤(2:Int)^40) :
    |a*b-c*d|≤(2:Int)^81 := by
  have hp : |a*b|≤(2:Int)^80 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by norm_num)
  have hq : |c*d|≤(2:Int)^80 := by
    rw [abs_mul]
    exact (mul_le_mul hc hd (abs_nonneg _) (by positivity)).trans (by norm_num)
  exact (abs_sub _ _).trans (by omega)

theorem abs_cofactor_dot_bound {a b c x y z : Int}
    (ha : |a|≤(2:Int)^81) (hb : |b|≤(2:Int)^81) (hc : |c|≤(2:Int)^81)
    (hx : |x|≤(2:Int)^40) (hy : |y|≤(2:Int)^40) (hz : |z|≤(2:Int)^40) :
    |a*x+b*y+c*z|≤3*(2:Int)^121 := by
  have mulBound {u v : Int} (hu : |u|≤(2:Int)^81) (hv : |v|≤(2:Int)^40) :
      |u*v|≤(2:Int)^121 := by
    rw [abs_mul]; exact (mul_le_mul hu hv (abs_nonneg _) (by positivity)).trans (by norm_num)
  have h1 := mulBound ha hx
  have h2 := mulBound hb hy
  have h3 := mulBound hc hz
  have h4 := abs_add_le (a*x) (b*y)
  have h5 := abs_add_le (a*x+b*y) (c*z)
  omega

theorem gram_integer_fits (s : State) (hb : GramBounds s) :
    |gramDenI s|≤3*(2:Int)^121 ∧ |gramNumI s|≤3*(2:Int)^121 := by
  have h0 : |C0I s|≤(2:Int)^81 := abs_cofactor_bound
    (hb .x18 (by decide)) (hb .x19 (by decide)) (hb .x21 (by decide)) (hb .x21 (by decide))
  have h1 : |C1I s|≤(2:Int)^81 := abs_cofactor_bound
    (hb .x21 (by decide)) (hb .x23 (by decide)) (hb .x19 (by decide)) (hb .x22 (by decide))
  have h2 : |C2I s|≤(2:Int)^81 := abs_cofactor_bound
    (hb .x21 (by decide)) (hb .x22 (by decide)) (hb .x18 (by decide)) (hb .x23 (by decide))
  exact ⟨abs_cofactor_dot_bound h0 h1 h2 (hb .x20 (by decide)) (hb .x22 (by decide)) (hb .x23 (by decide)),
    abs_cofactor_dot_bound h0 h1 h2 (hb .x26 (by decide)) (hb .x24 (by decide)) (hb .x25 (by decide))⟩

theorem signed_accWord (s : State) : signedNumerator s = (accWord s).toInt := by
  unfold accWord
  rw [BitVec.toInt_eq_msb_cond,BitVec.msb_eq_decide,wideWord_toNat]
  change signedNumerator s = if decide (2^127 ≤ num128 s) then
    (num128 s : Int)-(2^128 : Nat) else num128 s
  unfold signedNumerator magnitude128
  have hn : num128 s < 2^128 := wideNat_lt _ _
  by_cases h : 2^127 ≤ num128 s
  · simp only [h,ite_true,decide_true]
    omega
  · simp only [h,ite_false,decide_false,Bool.false_eq_true]

theorem abs_magnitude (s : State) : |signedNumerator s| = (magnitude128 s : Int) := by
  unfold signedNumerator
  by_cases h : 2^127 ≤ num128 s
  · rw [if_pos h,abs_neg,abs_of_nonneg (by positivity)]
  · rw [if_neg h,abs_of_nonneg (by positivity)]

theorem denWord_toNat (s : State) : (denWord s).toNat = den128 s :=
  wideWord_toNat _ _

/-- Converts the modular machine result to exact signed numerator and unsigned
    positive denominator; no hidden overflow assumption remains. -/
theorem cofactor_integer_result {s t : State} (hb : GramBounds s)
    (hd : 0 < gramDenI s) (hN : accWord t = gramNum s) (hD : denWord t = gramDen s) :
    signedNumerator t = gramNumI s ∧ (den128 t : Int) = gramDenI s := by
  obtain ⟨hde,hne⟩ := gram_integer_fits s hb
  have hn := abs_le.mp hne
  have hden := abs_le.mp hde
  constructor
  · rw [signed_accWord,hN,gramNum_ofInt]
    apply BitVec.toInt_ofInt_eq_self (by decide)
    · omega
    · omega
  · rw [← denWord_toNat,hD,gramDen_ofInt,BitVec.toNat_ofInt]
    rw [Int.emod_eq_of_lt (by omega) (by omega : gramDenI s < (2^128 : Nat))]
    exact Int.toNat_of_nonneg (by omega)

end HermiteSVP.Rank4Research
