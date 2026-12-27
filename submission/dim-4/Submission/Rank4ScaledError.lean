import Submission.Rank4Round128
import Submission.Rank4Cycles

namespace HermiteSVP.Rank4Research
open HermiteSVP.Dim3 (roundTZ roundTZ_rem_bound)
open HermiteSVP.Rank4Cycles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- The arithmetic error bound for the quotient certified by round128_spec.
    All quantities here are nonnegative magnitudes; the machine restores sign. -/
theorem scaled_nat_error (N D k : Nat) (hd : 0 < D)
    (hr : N ≤ 8388608*D)
    (hm : k > 0 → 2^54 ≤ N / 256^k ∨ 2^54 ≤ D / 256^k) :
    let F := 256^k
    let np := N/F
    let dp := D/F
    let q := (np+(dp-1)/2)/dp
    100 * |(N : Int) - (q : Int)*(D : Int)| ≤ 51*(D : Int) := by
  dsimp only
  set F := 256^k
  set np := N/F
  set dp := D/F
  set q := (np+(dp-1)/2)/dp
  have hF : 0 < F := by dsimp [F]; positivity
  have hdp : 0 < dp := scaled_den_positive N D k hd hr hm
  have hround : (q : Int) = roundTZ (np : Int) (dp : Int) := by
    unfold q roundTZ
    rw [if_pos (by positivity : 0 ≤ (np : Int))]
    have hnpI : 0 ≤ (np : Int) := by exact Int.ofNat_nonneg _
    have hdpI : 1 ≤ (dp : Int) := by exact_mod_cast hdp
    have hhalf : 0 ≤ ((dp : Int)-1)/2 := Int.ediv_nonneg (by omega) (by decide)
    rw [Int.tdiv_eq_ediv_of_nonneg (add_nonneg hnpI hhalf)]
    have hh : ((dp-1 : Nat) : Int) = (dp : Int)-1 := by omega
    push_cast
    rw [hh]
  have hqr : 2*|(np : Int)-(q : Int)*(dp : Int)| ≤ (dp : Int) := by
    rw [hround]
    exact roundTZ_rem_bound (by omega)
  by_cases hk : k = 0
  · have hf : F = 1 := by simp [F,hk]
    have hn : np=N := by simp [np,hf]
    have hd' : dp=D := by simp [dp,hf]
    rw [hn,hd'] at hqr
    omega
  · have hDlt : D < (dp+1)*F := (Nat.div_lt_iff_lt_mul hF).mp (by dsimp [dp]; omega)
    have hNlt : N < (8388608*(dp+1))*F := by
      have hh := Nat.mul_lt_mul_of_pos_left hDlt (by decide : 0 < 8388608)
      rw [← Nat.mul_assoc] at hh
      exact hr.trans_lt hh
    have hnd : np ≤ 8388608*(dp+1) := by
      exact (Nat.div_lt_iff_lt_mul hF).mpr hNlt |>.le
    have hnrem := Nat.mod_add_div N F
    have hdrem := Nat.mod_add_div D F
    have hnlt := Nat.mod_lt N hF
    have hdlt := Nat.mod_lt D hF
    have hnrem' : (N : Int) = (N%F : Nat) + (F : Int)*(np : Int) := by exact_mod_cast hnrem.symm
    have hdrem' : (D : Int) = (D%F : Nat) + (F : Int)*(dp : Int) := by exact_mod_cast hdrem.symm
    have hmax : (18014398509481984 : Int) ≤ (np : Int) ∨ (18014398509481984 : Int) ≤ (dp : Int) := by
      rcases hm (by omega) with hh|hh
      · left; exact_mod_cast hh
      · right; exact_mod_cast hh
    have hnd' : (np : Int) ≤ 8388608*((dp : Int)+1) := by exact_mod_cast hnd
    have hlarge := scale128_divisor_large hnd' hmax
    have hsmall := scale128_small_hypothesis (q := (q : Int)) (by positivity) hlarge hnd' hqr
    apply scale128_residual (F := (F : Int)) (np := (np : Int)) (dp := (dp : Int))
      (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ hsmall hqr
    · omega
    · omega
    · omega
    · omega

open Riscv RiscvZkvm.Rv64

/-- Mathematical signed value of the two-word numerator at round128 entry. -/
def signedNumerator (s : State) : Int :=
  if 2^127 ≤ num128 s then -(magnitude128 s : Int) else magnitude128 s

/-- End-to-end local numerical contract: exact RV64IM execution with a
    certified rounding error of at most 0.51. The register quotient can be
    read as a signed 64-bit integer without overflow. -/
theorem round128_error_spec {regions : MemoryRegions} (s : State) {retIdx : Nat}
    (hret : retIdx < 755) (hpc : s.pc = pcAt 728) (hra : s.getReg .x1 = pcAt retIdx)
    (hd : 0 < den128 s) (hr : magnitude128 s ≤ 8388608 * den128 s) :
    ∃ t : State, ∃ steps cycles : Nat, steps ≤ 144 ∧ cycles ≤ 147 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt retIdx ∧
      100*|signedNumerator s - (t.getReg .x31).toInt*(den128 s : Int)| ≤ 51*(den128 s : Int) ∧
      (∀ r : Reg, r ∉ ([.x6,.x17,.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨t,k,steps,cycles,_,hst,hcy,run,pc,hdp,hmax,out,frame,mem⟩ :=
    round128_spec (regions := regions) s hret hpc hra hd hr
  set np := magnitude128 s / 256^k
  set dp := den128 s / 256^k
  set q := (np+(dp-1)/2)/dp
  have he : 100*|(magnitude128 s : Int) - (q : Int)*(den128 s : Int)| ≤ 51*(den128 s : Int) :=
    scaled_nat_error (magnitude128 s) (den128 s) k hd hr hmax
  have hq : (q : Int) ≤ 8388609 := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_right (show (8388610 : Int) ≤ (q : Int) by omega)
      (show 0 ≤ (den128 s : Int) by positivity)
    have hrr : (magnitude128 s : Int) ≤ 8388608*(den128 s : Int) := by exact_mod_cast hr
    have hab := neg_abs_le ((magnitude128 s : Int) - (q : Int)*(den128 s : Int))
    have hpos : 0 < (den128 s : Int) := by exact_mod_cast hd
    nlinarith only [hh,hrr,hab,he,hpos]
  have hq0 : 0 ≤ (q : Int) := by exact Int.ofNat_nonneg _
  have fit (sgn : Int) (hs : sgn = (q : Int) ∨ sgn = -(q : Int)) :
      -(2 : Int)^63 ≤ sgn ∧ sgn < 2^63 := by rcases hs with rfl|rfl <;> omega
  have hwordpos : (BitVec.ofNat 64 q).toInt = (q : Int) := by
    rw [← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide)
    · exact (fit _ (Or.inl rfl)).1
    · exact (fit _ (Or.inl rfl)).2
  have hwordneg : (0#64-BitVec.ofNat 64 q).toInt = -(q : Int) := by
    rw [BitVec.zero_sub, ← BitVec.ofInt_natCast, ← BitVec.ofInt_neg]
    apply BitVec.toInt_ofInt_eq_self (by decide)
    · exact (fit _ (Or.inr rfl)).1
    · exact (fit _ (Or.inr rfl)).2
  refine ⟨t,steps,cycles,hst,hcy,run,pc,?_,frame,mem⟩
  change t.getReg .x31 = (if 2^127 ≤ num128 s then 0#64 - BitVec.ofNat 64 q else BitVec.ofNat 64 q) at out
  rw [out]
  unfold signedNumerator
  by_cases hn : 2^127 ≤ num128 s
  · rw [if_pos hn,if_pos hn,hwordneg]
    rw [show -(magnitude128 s : Int) - -(q : Int)*(den128 s : Int) =
      -((magnitude128 s : Int) - (q : Int)*(den128 s : Int)) by ring,abs_neg]
    exact he
  · rw [if_neg hn,if_neg hn,hwordpos]
    exact he

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.scaled_nat_error
#print axioms HermiteSVP.Rank4Research.round128_error_spec
