import Submission.BKZInsertMath

/-! Sharper reconstruction magnitude for maximum block dimension 19. -/
namespace HermiteSVP.Gen
open scoped BigOperators Classical
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

theorem beta19_coeff_bound {k l a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D x : Nat → Int}
    (hk : k ≤ 32) (hq : 1 ≤ q) (hb : q ≤ 19) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a)) :
    ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ)^16 := by
  obtain ⟨hd,_,_,_,hrat,_⟩ := inv_D_bounds_block hq (by omega : k ≤ 32) hp inv hgs
  have hU : ∀ r < q, ((fpRem0 (D a) : ℚ)+(D (a+r) : ℚ)/(2 : ℚ)^FP_P+1)/(D (a+r) : ℚ) ≤ (71/5 : ℚ)^2 := by
    intro r hr
    have hposI : 0 < D (a+r) := hd r hr
    have hpos : (0 : ℚ) < D (a+r) := by exact_mod_cast hposI
    have hone : (1 : ℚ) ≤ D (a+r) := by exact_mod_cast (show 1 ≤ D (a+r) by omega)
    have hrem := hrat r hr
    change (fpRem0 (D a) : ℚ)/(D (a+r) : ℚ) ≤ (10015/10000 : ℚ)*(1341/1000 : ℚ)^r at hrem
    have hs : (1 : ℚ)/(2 : ℚ)^FP_P ≤ 1 := by norm_num [FP_P]
    have hdiv : (1 : ℚ)/(D (a+r) : ℚ) ≤ 1 := (div_le_one hpos).mpr hone
    have hpow : (1341/1000 : ℚ)^r ≤ (1341/1000 : ℚ)^18 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hR : (10015/10000 : ℚ)*(1341/1000 : ℚ)^18 + 2 ≤ (71/5 : ℚ)^2 := by norm_num
    have he : ((fpRem0 (D a) : ℚ)+(D (a+r) : ℚ)/(2 : ℚ)^FP_P+1)/(D (a+r) : ℚ) =
      (fpRem0 (D a) : ℚ)/(D (a+r) : ℚ)+1/(2 : ℚ)^FP_P+1/(D (a+r) : ℚ) := by
      field_simp [hpos.ne']
    rw [he]
    linarith
  have hu := prefix_u_abs_of_in_tree inv hp (x := x) (U := 71/5) (by norm_num) htree hU
  have htri := fp_tri_x_bound (q := q) (x := x)
    (m := fun t r => (MU (a+t) (a+r) : ℚ)/(2 : ℚ)^FP_P) (U := 71/5) (by norm_num)
    (fun t r hrt htq => prefix_mu_abs_le inv (by omega) (by omega))
    (fun r hr => by
      have h := hu r hr
      have he : (fpSj MU a r q x : ℚ)/(2 : ℚ)^FP_P =
          ∑ t ∈ Finset.Ico (r+1) q, (x t : ℚ)*((MU (a+t) (a+r) : ℚ)/(2 : ℚ)^FP_P) := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => by simp [Int.cast_mul,mul_div_assoc]
      rwa [← he])
  have hs := htri.2 0 (Nat.zero_le q)
  rw [Nat.Ico_zero_eq_range,Nat.sub_zero] at hs
  have hpow : (1502/1000 : ℚ)^q ≤ (1502/1000 : ℚ)^19 := pow_le_pow_right₀ (by norm_num) hb
  have hmax : (71/5 : ℚ)*((1502/1000 : ℚ)^19-1)/(502/1000) ≤ (2 : ℚ)^16 := by norm_num
  exact hs.trans (by linarith)

#print axioms beta19_coeff_bound
end HermiteSVP.Gen
