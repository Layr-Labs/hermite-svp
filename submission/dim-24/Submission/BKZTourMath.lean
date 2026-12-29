import Submission.BKZDepPotentialAll
import Submission.BKZOracleHermite
namespace HermiteSVP.Gen
open HermiteSVP.FP
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def volSq {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) : ℝ :=
  (bD (gramMat B) j : ℝ)

theorem volSq_pos {k j : Nat} {B : Fin k → Fin k → Int} (hj : j ≤ k)
    (hd : (Matrix.of B).det ≠ 0) : 0 < volSq B j := by
  unfold volSq
  exact_mod_cast dep_bD_pos B hj (fun t ht => (bStar_props B hd t (by omega)).2.1)

theorem volSq_prod {k j : Nat} (B : Fin k → Fin k → Int) (hj : j ≤ k) :
    volSq B j = ∏ t : Fin j, (gsSqQ B t.val (by omega) : ℝ) := by
  have hh := congrArg (fun x : ℚ => (x : ℝ)) (dep_bD_eq_prod_gsSqQ_all B hj)
  simpa [volSq,Rat.cast_prod] using hh

theorem blockDiag_prod_ratio {k a q : Nat} (B : Fin k → Fin k → Int)
    (haq : a+q ≤ k) (hd : (Matrix.of B).det ≠ 0) :
    (∏ i : Fin q, blockDiag B a q haq i) = volSq B (a+q) / volSq B a := by
  have hp := volSq_pos (by omega : a ≤ k) hd
  rw [eq_div_iff hp.ne',mul_comm,volSq_prod B (by omega : a ≤ k),volSq_prod B haq,
    Fin.prod_univ_add]
  simp [blockDiag]

/-- The determinant inequality which the rank-dependent tour recurrence
requires, before applying logarithms or any integer rounding. -/
theorem oracle_prefix_volume {k l a q : Nat} {B E : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D x : Nat → Int} (hk : k ≤ 24) (hq : 2 ≤ q) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a))
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      fpRho FP_P MU D a q y < fpRem0 (D a) → fpRho FP_P MU D a q x ≤ fpRho FP_P MU D a q y)
    (hstep : let haq : a+q ≤ k := by have := inv.hi; omega
      volSq E (a+1) ≤ volSq B a *
        ((if 1000*fpRho FP_P MU D a q x < 999*D a then fpProjQForm B a q haq x else gsSqQ B a (by omega)) : ℝ)) :
    volSq E (a+1) ≤ volSq B a * ((101/100 : ℝ)*((gammaMilli q : ℝ)/1000)) *
      (volSq B (a+q) / volSq B a) ^ ((1 : ℝ)/q) := by
  have hl := inv.hi
  have hh := oracle_hermite hk hq (by omega) hp inv hgs htree hmin
  rw [blockDiag_prod_ratio B (by omega) inv.hdet] at hh
  exact hstep.trans ((mul_le_mul_of_nonneg_left hh (volSq_pos (by omega : a≤k) inv.hdet).le).trans_eq (by ring))

/-- The rank-normalized, scaled logarithm of prefix volume. The factor
128 converts squared Gram determinants to log2(volume) times 256. -/
noncomputable def rankLog {k : Nat} (B : Fin k → Fin k → Int) (l j : Nat) : ℝ :=
  (Real.log (volSq B j) - (j : ℝ)/(l : ℝ)*Real.log (volSq B l))*128/Real.log 2

theorem rankLog_step {k l a q : Nat} {B E : Fin k → Fin k → Int}
    (hl : l ≤ k) (hq : 2 ≤ q) (hp : a+q ≤ l)
    (hd : (Matrix.of B).det ≠ 0) (he : (Matrix.of E).det ≠ 0)
    (hvol : volSq E l = volSq B l)
    {c : ℝ} (hc : 0 < c)
    (hstep : volSq E (a+1) ≤ volSq B a * c * (volSq B (a+q)/volSq B a)^((1 : ℝ)/q)) :
    (q : ℝ)*rankLog E l (a+1) ≤ ((q : ℝ)-1)*rankLog B l a +
      rankLog B l (a+q) + (q : ℝ)*(Real.log c*128/Real.log 2) := by
  have h := prefix_log_propagation (by omega : 1 ≤ q)
    (volSq_pos (by omega : a≤k) hd) (volSq_pos (by omega : a+1≤k) he)
    (volSq_pos (by omega : a+q≤k) hd) hc hstep
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlR : (0 : ℝ) < l := by exact_mod_cast (show 0<l by omega)
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ (128 : ℝ)/Real.log 2 by positivity)
  unfold rankLog
  rw [hvol]
  push_cast
  ring_nf at h' ⊢
  linarith

theorem rankLog_radius {k l : Nat} {B : Fin k → Fin k → Int}
    (hl : 1 ≤ l) (hlk : l ≤ k) (hd : (Matrix.of B).det ≠ 0) :
    Real.log ((gsSqQ B 0 (by omega) : ℝ)/(gsSqQ B (l-1) (by omega) : ℝ))*128/Real.log 2 =
      rankLog B l 1 + rankLog B l (l-1) := by
  have hp0 : 0 < (gsSqQ B 0 (by omega) : ℝ) := by exact_mod_cast (bStar_props B hd 0 (by omega)).2.1
  have hp1 : 0 < (gsSqQ B (l-1) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hd (l-1) (by omega)).2.1
  have hv1 : volSq B 1 = (gsSqQ B 0 (by omega) : ℝ) := by rw [volSq_prod B (by omega)]; simp
  have hv2 : volSq B l = volSq B (l-1) * (gsSqQ B (l-1) (by omega) : ℝ) := by
    have hh := volSq_prod B hlk
    have he : l = (l-1)+1 := by omega
    conv_lhs => rw [he]
    rw [volSq_prod B (by omega),Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [volSq_prod B (by omega : l-1≤k)]
  have hdiv : (gsSqQ B (l-1) (by omega) : ℝ) = volSq B l / volSq B (l-1) := by
    apply (eq_div_iff (volSq_pos (by omega : l-1≤k) hd).ne').mpr
    rw [hv2,mul_comm]
  rw [← hv1,hdiv]
  rw [Real.log_div (volSq_pos (by omega : 1≤k) hd).ne' (div_ne_zero (volSq_pos hlk hd).ne' (volSq_pos (by omega : l-1≤k) hd).ne'),
    Real.log_div (volSq_pos hlk hd).ne' (volSq_pos (by omega : l-1≤k) hd).ne']
  unfold rankLog
  have hlR : (0 : ℝ) < l := by exact_mod_cast (show 0<l by omega)
  have he : ((l-1 : Nat) : ℝ) = (l : ℝ)-1 := by rw [Nat.cast_sub hl,Nat.cast_one]
  rw [he]
  field_simp [hlR.ne',ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
  ring

/-- Kernel-checked conversion of an integer power comparison into the
scaled logarithmic bound used by the schedule table. -/
theorem rankLog_const_bound {N M e : Nat} (hN : 0<N) (hM : 0<M)
    (h : N^256 ≤ M^256*2^(2*e)) :
    Real.log ((N : ℝ)/M)*128/Real.log 2 ≤ e := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hR : (N : ℝ)^256 ≤ (M : ℝ)^256*2^(2*e) := by exact_mod_cast h
  have hp : (0 : ℝ) < N^256 := by positivity
  have hlog := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr hp)
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ)<(M : ℝ)^256*2^(2*e))) hR
  rw [Real.log_mul (by positivity : (M : ℝ)^256 ≠ 0) (by positivity : (2 : ℝ)^(2*e) ≠ 0),
    Real.log_pow,Real.log_pow,Real.log_pow] at hlog
  push_cast at hlog
  rw [Real.log_div hNR.ne' hMR.ne',div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith

theorem rankLog_outward_axis {z : ℝ} {e A : Nat}
    (hz : 0<z) (hA : 0<A) (hlog : Real.log z *128/Real.log 2 ≤ e)
    (hpow : 1000^256 * 2^e ≤ A^256) :
    Real.sqrt z ≤ (A : ℝ)/1000 := by
  have hAR : (0 : ℝ)<A := by exact_mod_cast hA
  have hp : (1000 : ℝ)^256 * 2^e ≤ (A : ℝ)^256 := by exact_mod_cast hpow
  have hlog2 := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (by positivity : (0 : ℝ)<(1000 : ℝ)^256 * 2^e))
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ)<(A : ℝ)^256)) hp
  rw [Real.log_mul (by positivity : (1000 : ℝ)^256 ≠ 0) (by positivity : (2 : ℝ)^e ≠ 0),
    Real.log_pow,Real.log_pow,Real.log_pow] at hlog2
  push_cast at hlog2
  rw [div_le_iff₀ (Real.log_pos (by norm_num))] at hlog
  apply (Real.strictMonoOn_log.le_iff_le (Set.mem_Ioi.mpr (Real.sqrt_pos.mpr hz))
    (Set.mem_Ioi.mpr (by positivity : (0:ℝ)<(A:ℝ)/1000))).mp
  rw [Real.log_sqrt hz.le,Real.log_div hAR.ne' (by norm_num : (1000:ℝ)≠0)]
  linarith

#print axioms rankLog_const_bound
#print axioms rankLog_radius
#print axioms rankLog_outward_axis
#print axioms oracle_prefix_volume
#print axioms rankLog_step
end HermiteSVP.Gen
