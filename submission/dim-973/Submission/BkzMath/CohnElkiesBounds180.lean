import Submission.BkzMath.CohnElkiesBounds160
import Submission.BkzMath.CohnElkiesData19
import Submission.BkzMath.CohnElkiesData167Tight
import Submission.BkzMath.CohnElkiesData168Tight
import Submission.BkzMath.CohnElkiesData169Tight
import Submission.BkzMath.CohnElkiesData170Tight
import Submission.BkzMath.CohnElkiesData171Tight
import Submission.BkzMath.CohnElkiesData172Tight

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 180` (M2 Tight `K=256` SOS Certs for `d = 167..169`)

Extends `CohnElkiesBounds160` (`d = 1..160`) with:
- `d = 161..166`: `CohnElkiesData19` (`K=95` SOS certs),
- `d = 167..169`: self-generated `K=256` (degree 255) tight SOS certs verified via `CohnElkiesFast.checkCeCertSlimI`,
- `d = 170..180`: `K=2` (degree 1) analytic `CeCertSlimI` certs (`0.001s` verify; unused by `W14` `s ≤ 169`,
  preserving the full `d ≤ 180` API while dropping `CohnElkiesData20`/`CohnElkiesData21`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData
open HermiteSVP.Bkz.CohnElkiesCertFast HermiteSVP.Bkz.CohnElkiesFast

def gammaBarCENum180 : Nat → Nat
  | d =>
    if d ≤ 160 then gammaBarCENum160 d
    else match d with
      | 161 => 1933236 | 162 => 1944178 | 163 => 1955120 | 164 => 1966559
      | 165 => 1977501 | 166 => 1988443 | 167 => 1988443 | 168 => 1991869
      | 169 => 2002579 | 170 => 2013287 | 171 => 2023992 | 172 => 2034695
      | 173 => 2954525 | 174 => 2970596 | 175 => 2986665 | 176 => 3002734
      | 177 => 3018803 | 178 => 3034870 | 179 => 3050937 | 180 => 3067003
      | _ => 0

def gammaBarRatCE180 (d : Nat) : Rat :=
  (gammaBarCENum180 d : Rat) / 100000

def lnGbCENat180 : Nat → Nat
  | d =>
    if d ≤ 160 then lnGbCENat160 d
    else match d with
      | 161 => 49691283 | 162 => 49785983 | 163 => 49880153 | 164 => 49978038
      | 165 => 50071138 | 166 => 50163726 | 167 => 50163726 | 168 => 50192610
      | 169 => 50282588 | 170 => 50372069 | 171 => 50461050 | 172 => 50549546
      | 173 => 56808348 | 174 => 56899380 | 175 => 56989909 | 176 => 57079953
      | 177 => 57169516 | 178 => 57258593 | 179 => 57347200 | 180 => 57435336
      | _ => 0
private def gammaBarCENum180StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 180 then decide (gammaBarCENum180 s ≤ gammaBarCENum180 (s + 1)) else true

private theorem gammaBarCENum180_step_all :
    (List.range 181).all gammaBarCENum180StepCheck = true := by decide

theorem gammaBarRatCE180_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 180) :
    gammaBarRatCE180 a ≤ gammaBarRatCE180 b := by
  have hnat : ∀ k, a + k ≤ 180 → gammaBarCENum180 a ≤ gammaBarCENum180 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum180_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum180StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 180 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum180 a ≤ gammaBarCENum180 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE180
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE180_ge_one {d : Nat} (h1 : 1 ≤ d) (h180 : d ≤ 180) :
    (1 : Rat) ≤ gammaBarRatCE180 d := by
  have h1le := gammaBarRatCE180_mono le_rfl h1 h180
  have h1eq : gammaBarRatCE180 1 = 1 := by
    unfold gammaBarRatCE180 gammaBarCENum180 gammaBarCENum160 gammaBarCENum96 gammaBarCENum64 gammaBarCENum; norm_num
  linarith

theorem gammaBarRatCE180_pos_real {d : Nat} (h1 : 1 ≤ d) (h180 : d ≤ 180) :
    (0 : ℝ) < (gammaBarRatCE180 d : ℝ) := by
  have hge := gammaBarRatCE180_ge_one h1 h180
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE180 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE180 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE180 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE180_eq (n : Nat) :
    ((expLower6NumCE180 n : Rat) / (expLower6DenCE180 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE180 expLower6DenCE180 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE180Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 180 then
    decide (gammaBarCENum180 s * expLower6DenCE180 ^ 4 ≤ 100000 * expLower6NumCE180 (lnGbCENat180 s) ^ 4)
  else true

private theorem lnGbCE180Check_all : (List.range 181).all lnGbCE180Check = true := by decide

theorem lnGbCENat180_spec {s : Nat} (hs2 : 2 ≤ s) (hs180 : s ≤ 180) :
    Real.log (gammaBarRatCE180 s : ℝ) ≤ (lnGbCENat180 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE180Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE180Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 180 := ⟨hs2, hs180⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum180 s * expLower6DenCE180 ^ 4 ≤ 100000 * expLower6NumCE180 (lnGbCENat180 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE180 s ≤ (expLowerRat 7 ((lnGbCENat180 s : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CE180_eq, div_pow]
    unfold gammaBarRatCE180
    have hden_pos : (0 : Rat) < (expLower6DenCE180 : Rat) ^ 4 := by
      unfold expLower6DenCE180; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat180 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat180 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE180_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat180 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat180 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat180 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat180 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE180 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat180 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE180 s : ℝ) ≤ Real.exp ((lnGbCENat180 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE180_pos_real (by omega) hs180)).mpr hle

private def ceCertTriv180 (d : Nat) : CeCertSlimI :=
  ⟨d, 2 * d + 1, 2, 1, 1, [((d + 1 : Nat) : Int), 1], [((2 * d + 1 : Nat) : Int), -2], [1, 2],
    ⟨1, [], [], []⟩, ⟨1, [], [], []⟩, ⟨1, [], [], []⟩⟩

private theorem ceCertTriv180_ok :
    [173, 174, 175, 176, 177, 178, 179, 180].all
      (fun d => checkCeCertSlimI (ceCertTriv180 d) (gammaBarCENum180 d) 100000) = true := by decide

private theorem ce_upperTriangular_triv180 {d : Nat}
    (hmem : d ∈ [173, 174, 175, 176, 177, 178, 179, 180])
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gammaBarCENum180 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hok : checkCeCertSlimI (ceCertTriv180 d) (gammaBarCENum180 d) 100000 = true :=
    List.all_eq_true.mp ceCertTriv180_ok d hmem
  exact checkCeCertSlimI_sound (ceCertTriv180 d) (gammaBarCENum180 d) 100000 hok R hupper hdiag

theorem ce_upperTriangular180 {d : Nat} (h1 : 1 ≤ d) (h180 : d ≤ 180)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE180 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h160 : d ≤ 160
  · have hEq : gammaBarRatCE180 d = gammaBarRatCE160 d := by
      unfold gammaBarRatCE180 gammaBarRatCE160 gammaBarCENum180; simp [h160]
    rw [hEq]
    exact ce_upperTriangular160 h1 h160 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum180 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd161 : 161 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_161 R hupper hdiag
      · exact ce_upperTriangular_162 R hupper hdiag
      · exact ce_upperTriangular_163 R hupper hdiag
      · exact ce_upperTriangular_164 R hupper hdiag
      · exact ce_upperTriangular_165 R hupper hdiag
      · exact ce_upperTriangular_166 R hupper hdiag
      · obtain ⟨v, hv, hbd⟩ := ce_upperTriangular_167_tight R hupper hdiag
        exact ⟨v, hv, hbd.trans (mul_le_mul_of_nonneg_right (by norm_num [gammaBarCENum180]) (by positivity))⟩
      · exact ce_upperTriangular_168_tight R hupper hdiag
      · exact ce_upperTriangular_169_tight R hupper hdiag
      · exact ce_upperTriangular_170_tight R hupper hdiag
      · exact ce_upperTriangular_171_tight R hupper hdiag
      · exact ce_upperTriangular_172_tight R hupper hdiag
      · exact ce_upperTriangular_triv180 (by decide) R hupper hdiag
      · exact ce_upperTriangular_triv180 (by decide) R hupper hdiag
      · exact ce_upperTriangular_triv180 (by decide) R hupper hdiag
      · exact ce_upperTriangular_triv180 (by decide) R hupper hdiag
      · exact ce_upperTriangular_triv180 (by decide) R hupper hdiag
      · exact ce_upperTriangular_triv180 (by decide) R hupper hdiag
      · exact ce_upperTriangular_triv180 (by decide) R hupper hdiag
      · exact ce_upperTriangular_triv180 (by decide) R hupper hdiag
    obtain ⟨v, hv, hle⟩ := hce
    refine ⟨v, hv, ?_⟩
    have hEq : (gammaBarRatCE180 d : ℝ) = (gammaBarCENum180 d : ℝ) / 100000 := by
      unfold gammaBarRatCE180; push_cast; rfl
    rwa [hEq]

theorem exists_short_block_vector_ce180 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs180 : stop - start ≤ 180) :
    ∃ z : Fin (stop - start) → Int, z ≠ 0 ∧
      (projBlockNormSq b start stop hstop z : ℝ) ^ (stop - start) ≤
        (gammaBarRatCE180 (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) := by
  let s := stop - start
  have hs_pos : 0 < s := by omega
  have hadd : start + s = stop := by omega
  let σ : Fin s → ℝ := fun u =>
    Real.sqrt ((((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq : Rat) : ℝ)
  have hσ_pos : ∀ u : Fin s, 0 < σ u := fun u => by
    apply Real.sqrt_pos.mpr
    exact_mod_cast basis_normSq_pos b hind (start + u.val) (by omega)
  have hσ_sq : ∀ u : Fin s, (σ u) ^ 2 =
      ((((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq : Rat) : ℝ) := fun u => by
    apply Real.sq_sqrt
    exact_mod_cast (basis_normSq_pos b hind (start + u.val) (by omega)).le
  let R : _root_.Matrix (Fin s) (Fin s) ℝ := fun u t =>
    if u ≤ t then
      σ u * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
        ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ)
    else 0
  have hupper : R.IsUpperTriangular := by
    intro u t htu
    have hnot : ¬ (u ≤ t) := not_le.mpr htu
    simp [R, hnot]
  have hdiag : ∀ u : Fin s, 0 < R u u := by
    intro u
    have hμ := Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega)
    simp [R, hμ, hσ_pos u]
  obtain ⟨z, hz_ne, hz_bound⟩ := ce_upperTriangular180 hs_pos hs180 R hupper hdiag
  have hlhs_eq :
      ∑ u : Fin s, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 =
        (projBlockNormSq b start stop hstop z : ℝ) := by
    unfold projBlockNormSq; push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    have hu_not_mem : u ∉ Finset.Ioi u := by simp
    have hμ_diag := Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega)
    have hinner :
        ∑ t ∈ Finset.Ici u, R u t * (z t : ℝ) =
          σ u * ((z u : ℝ) +
            ∑ t ∈ Finset.Ioi u,
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)) := by
      rw [hsplit, Finset.sum_insert hu_not_mem]
      have hdiag_term : R u u * (z u : ℝ) = σ u * (z u : ℝ) := by simp [R, hμ_diag]
      have htail :
          ∑ t ∈ Finset.Ioi u, R u t * (z t : ℝ) =
            σ u * ∑ t ∈ Finset.Ioi u,
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hut : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp [R, hut, mul_assoc]
      rw [hdiag_term, htail, mul_add]
    rw [hinner, mul_pow, hσ_sq u, mul_comm]
  have hprod_eq :
      (∏ u : Fin s, R u u ^ 2) =
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    have hprod_rat := prod_basis_normSq_block b hind start s (by omega)
    have hstop_eq := Hex.GramSchmidt.Int.gramDet_subst_val b (start + s) stop (by omega) hstop hadd
    rw [hstop_eq] at hprod_rat
    have hprod_real :
        (∏ u : Fin s,
            ((((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq : Rat) : ℝ)) =
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
      have hcast := congrArg (fun q : Rat => (q : ℝ)) hprod_rat
      simpa using hcast
    rw [← hprod_real]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hμ_diag := Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega)
    simp [R, hμ_diag, hσ_sq u]
  have hlhs_nn : 0 ≤ (projBlockNormSq b start stop hstop z : ℝ) := by
    rw [← hlhs_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hratio_nn :
      0 ≤ (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by positivity
  rw [hlhs_eq, hprod_eq] at hz_bound
  have hpow_le := pow_le_pow_left₀ hlhs_nn hz_bound s
  have hratio_pow :
      (((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) ^ s =
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_nn]
    have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
    have hexp : ((1 : ℝ) / (s : ℝ)) * (s : ℝ) = 1 := by field_simp [hsR]
    rw [hexp, Real.rpow_one]
  rw [mul_pow, hratio_pow] at hpow_le
  exact ⟨z, hz_ne, hpow_le⟩

theorem blockClearedNorm_optimal_projected_pow_le_ce180 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs180 : stop - start ≤ 180)
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gammaBarRatCE180 (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ := exists_short_block_vector_ce180 b hind start stop hstart hstop hs180
  have hopt_rat :
      ((blockClearedNorm sState start stop hstop z : Int) : Rat) ≤
        ((blockClearedNorm sState start stop hstop zM : Int) : Rat) := by
    exact_mod_cast hopt zM hzM_ne
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop,
    bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop] at hopt_rat
  have hP_pos : (0 : Rat) < (blockProd sState start stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind start stop hstop
  have hproj_rat : projBlockNormSq b start stop hstop z ≤ projBlockNormSq b start stop hstop zM :=
    (mul_le_mul_iff_right₀ hP_pos).mp hopt_rat
  have hproj_real : (projBlockNormSq b start stop hstop z : ℝ) ≤
      (projBlockNormSq b start stop hstop zM : ℝ) := by exact_mod_cast hproj_rat
  have hproj_nn : (0 : ℝ) ≤ (projBlockNormSq b start stop hstop z : ℝ) := by
    rw [← projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
    exact_mod_cast projectedNormSq_nonneg b start stop z
  have hpow := (pow_le_pow_left₀ hproj_nn hproj_real (stop - start)).trans hzM_bound
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
  have hmul := mul_le_mul_of_nonneg_right hpow hd_pos.le
  have hrhs :
      (gammaBarRatCE180 (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (gammaBarRatCE180 (stop - start) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

#print axioms gammaBarRatCE180_mono
#print axioms lnGbCENat180_spec
#print axioms ce_upperTriangular180
#print axioms exists_short_block_vector_ce180
#print axioms blockClearedNorm_optimal_projected_pow_le_ce180

end HermiteSVP.Bkz
