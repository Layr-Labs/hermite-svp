import Submission.BKZTourEnvelope
namespace HermiteSVP.Gen
open HermiteSVP.FP
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Prefix average of a nondecreasing real sequence does not exceed
the whole average. This avoids any rounding in the initial Rankin bound. -/
theorem prefix_average_mono (f : Nat → ℝ) {j l : Nat}
    (hj : j≤l) (hm : ∀ i t, i≤t → t<l → f i ≤ f t) :
    (l : ℝ) * (∑ i ∈ Finset.range j, f i) ≤
      (j : ℝ) * (∑ i ∈ Finset.range l, f i) := by
  let d := l-j
  have hd : l=j+d := by omega
  have hcross : ∑ i ∈ Finset.range j, ∑ t ∈ Finset.range d, f i ≤
      ∑ i ∈ Finset.range j, ∑ t ∈ Finset.range d, f (j+t) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun t ht => hm _ _ ?_ ?_
    · have := Finset.mem_range.mp hi; omega
    · have := Finset.mem_range.mp ht; omega
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.mul_sum] at hcross
  have hs : ∑ i ∈ Finset.range l, f i = (∑ i ∈ Finset.range j, f i) +
      (∑ i ∈ Finset.range d, f (j+i)) := by
    conv_lhs => rw [hd,Finset.sum_range_add]
  rw [hs]
  have hcross' : (d : ℝ) * (∑ i ∈ Finset.range j, f i) ≤
      (j : ℝ) * (∑ i ∈ Finset.range d, f (j+i)) := by
    simpa only [Finset.mul_sum] using hcross
  have hdR : (l:ℝ) = (j:ℝ)+d := by exact_mod_cast hd
  rw [hdR]
  linarith

theorem sum_range_real_id (j : Nat) :
    (∑ i ∈ Finset.range j, (i : ℝ)) = (j : ℝ)*((j:ℝ)-1)/2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem rankLog_eq_sum {k l j : Nat} {B : Fin k → Fin k → Int}
    (hl : l≤k) (hj : j≤l) (hdet : (Matrix.of B).det ≠ 0) :
    let f : Nat → ℝ := fun i =>
      if hi : i<k then Real.log (gsSqQ B i hi : ℝ)*128/Real.log 2 else 0
    rankLog B l j = (∑ i ∈ Finset.range j, f i) -
      (j : ℝ)/(l : ℝ)*(∑ i ∈ Finset.range l, f i) := by
  let g : Nat → ℝ := fun i => if hi : i<k then Real.log (gsSqQ B i hi : ℝ) else 0
  let f : Nat → ℝ := fun i => if hi : i<k then Real.log (gsSqQ B i hi : ℝ)*128/Real.log 2 else 0
  have hlog (n : Nat) (hn : n≤k) : Real.log (volSq B n) = ∑ i ∈ Finset.range n, g i := by
    rw [volSq_prod B hn,Real.log_prod (fun i _ => ne_of_gt (by exact_mod_cast (bStar_props B hdet i.val (by omega)).2.1))]
    rw [← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl fun i _ => by simp [g,show i.val<k by omega]
  have hsum (n : Nat) (hn : n≤k) : ∑ i ∈ Finset.range n, f i =
      (∑ i ∈ Finset.range n, g i)*128/Real.log 2 := by
    rw [Finset.sum_mul,Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi => by
      have hh := Finset.mem_range.mp hi
      simp [f,g,show i<k by omega]
  change rankLog B l j = (∑ i ∈ Finset.range j, f i) - (j : ℝ)/(l : ℝ)*(∑ i ∈ Finset.range l, f i)
  rw [rankLog,hlog j (by omega),hlog l hl,hsum j (by omega),hsum l hl]
  ring

theorem initial_rankLog_bound {k l j : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hl : 1≤l) (hj : j≤l) (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha) :
    rankLog B l j ≤ (bkzCdiv (55*j*(l-j)) 2 : Nat) := by
  have hlk := inv.hi
  let f : Nat → ℝ := fun i => if hi : i<k then Real.log (gsSqQ B i hi : ℝ)*128/Real.log 2 else 0
  have hc : Real.log ((1341 : ℝ)/1000)*128/Real.log 2 ≤ 55 :=
    rankLog_const_bound (N:=1341) (M:=1000) (e:=55) (by decide) (by decide) (by decide)
  have hmono : ∀ i t, i≤t → t<l → f i+55*i ≤ f t+55*t := by
    intro i t hit ht
    have hg := fp_gsSqQ_ratio inv hit ht
    change gsSqQ B i _ ≤ ((1341:ℚ)/1000)^(t-i)*gsSqQ B t _ at hg
    have hgR : (gsSqQ B i (by omega) : ℝ) ≤ ((1341:ℝ)/1000)^(t-i)*(gsSqQ B t (by omega) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hg
      push_cast at h
      exact h
    have hiP : (0:ℝ)<(gsSqQ B i (by omega):ℝ) := by exact_mod_cast (bStar_props B inv.hdet i (by omega)).2.1
    have htP : (0:ℝ)<(gsSqQ B t (by omega):ℝ) := by exact_mod_cast (bStar_props B inv.hdet t (by omega)).2.1
    have hh := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hiP)
      (Set.mem_Ioi.mpr (by positivity : 0<((1341:ℝ)/1000)^(t-i)*(gsSqQ B t (by omega):ℝ))) hgR
    rw [Real.log_mul (by positivity) htP.ne',Real.log_pow] at hh
    have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hscaled := mul_le_mul_of_nonneg_right hh (show 0≤(128:ℝ)/Real.log 2 by positivity)
    have hscaled' := mul_le_mul_of_nonneg_left hc (show (0:ℝ)≤(t-i:Nat) by positivity)
    rw [Nat.cast_sub hit] at hscaled hscaled'
    simp [f,show i<k by omega,show t<k by omega]
    ring_nf at hscaled hscaled' ⊢
    linarith
  have hh := prefix_average_mono (fun i => f i+55*i) hj hmono
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,sum_range_real_id] at hh
  have hlR : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  have h1 : rankLog B l j = (∑ i ∈ Finset.range j, f i) -
      (j:ℝ)/(l:ℝ)*(∑ i ∈ Finset.range l, f i) := rankLog_eq_sum hlk hj inv.hdet
  have h2 : rankLog B l j ≤ 55*(j:ℝ)*((l:ℝ)-j)/2 := by
    rw [h1]
    apply le_of_mul_le_mul_left _ hlR
    field_simp [hlR.ne']
    nlinarith
  have h3 : (((55*j*(l-j) : Nat) : ℝ)) ≤ 2*(bkzCdiv (55*j*(l-j)) 2 : Nat) := by
    exact_mod_cast bkzCdiv_spec (55*j*(l-j)) 2 (by decide)
  push_cast [Nat.cast_sub hj] at h3
  exact h2.trans (by linarith)

#print axioms initial_rankLog_bound
end HermiteSVP.Gen
