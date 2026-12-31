import Submission.BkzMath.CohnElkiesBounds96
import Submission.BkzMath.CohnElkiesData160_1
import Submission.BkzMath.CohnElkiesData160_2
import Submission.BkzMath.CohnElkiesData160_3
import Submission.BkzMath.CohnElkiesData160_4
import Submission.BkzMath.CohnElkiesData160_5
import Submission.BkzMath.CohnElkiesData160_6
import Submission.BkzMath.CohnElkiesData160_7
import Submission.BkzMath.CohnElkiesData160_8

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 160` (Airy-Zero Odd+Even SOS Certificates)

Extends `CohnElkiesBounds96` (`d = 1..96`) with 64 newly verified pure-integer odd+even SOS
certificates `d = 97..160` (`CohnElkiesData11..18`, beating Blichfeldt by `3.18%..3.93%` across
every single dimension `97..160`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData160

def gammaBarCENum160 : Nat → Nat
  | d =>
    if d ≤ 96 then gammaBarCENum96 d
    else match d with
      | 97 => 1238425 | 98 => 1238425 | 99 => 1247875 | 100 => 1258817
      | 101 => 1269759 | 102 => 1280700 | 103 => 1291642 | 104 => 1303082
      | 105 => 1314024 | 106 => 1324965 | 107 => 1335907 | 108 => 1346849
      | 109 => 1358288 | 110 => 1369230 | 111 => 1380172 | 112 => 1391114
      | 113 => 1402056 | 114 => 1412998 | 115 => 1424437 | 116 => 1435379
      | 117 => 1446321 | 118 => 1457263 | 119 => 1468205 | 120 => 1479147
      | 121 => 1490089 | 122 => 1501031 | 123 => 1519433 | 124 => 1522417
      | 125 => 1533856 | 126 => 1545296 | 127 => 1557730 | 128 => 1568671
      | 129 => 1578619 | 130 => 1589561 | 131 => 1600502 | 132 => 1611942
      | 133 => 1623381 | 134 => 1634323 | 135 => 1645265 | 136 => 1656704
      | 137 => 1668143 | 138 => 1679583 | 139 => 1691022 | 140 => 1702461
      | 141 => 1712906 | 142 => 1724345 | 143 => 1736281 | 144 => 1747721
      | 145 => 1755678 | 146 => 1766123 | 147 => 1777065 | 148 => 1787509
      | 149 => 1799943 | 150 => 1811880 | 151 => 1821827 | 152 => 1832769
      | 153 => 1844706 | 154 => 1856145 | 155 => 1867087 | 156 => 1878029
      | 157 => 1888971 | 158 => 1899913 | 159 => 1911352 | 160 => 1922294
      | _ => 0

def gammaBarRatCE160 (d : Nat) : Rat :=
  (gammaBarCENum160 d : Rat) / 100000

def lnGbCENat160 : Nat → Nat
  | d =>
    if d ≤ 96 then lnGbCENat96 d
    else match d with
      | 97 => 42218915 | 98 => 42218915 | 99 => 42346456 | 100 => 42492933
      | 101 => 42638142 | 102 => 42782092 | 103 => 42924831 | 104 => 43072779
      | 105 => 43213077 | 106 => 43352199 | 107 => 43490189 | 108 => 43627053
      | 109 => 43768951 | 110 => 43903570 | 111 => 44037117 | 112 => 44169610
      | 113 => 44301065 | 114 => 44431498 | 115 => 44566781 | 116 => 44695172
      | 117 => 44822589 | 118 => 44949046 | 119 => 45074557 | 120 => 45199136
      | 121 => 45322797 | 122 => 45445553 | 123 => 45649998 | 124 => 45682917
      | 125 => 45808514 | 126 => 45933188 | 127 => 46067653 | 128 => 46185088
      | 129 => 46291156 | 130 => 46407052 | 131 => 46522144 | 132 => 46641646
      | 133 => 46760293 | 134 => 46873005 | 135 => 46984965 | 136 => 47101218
      | 137 => 47216670 | 138 => 47331344 | 139 => 47445230 | 140 => 47558348
      | 141 => 47660974 | 142 => 47772652 | 143 => 47888395 | 144 => 47998584
      | 145 => 48074801 | 146 => 48174326 | 147 => 48277958 | 148 => 48376281
      | 149 => 48492591 | 150 => 48603499 | 151 => 48695360 | 152 => 48795834
      | 153 => 48904762 | 154 => 49008487 | 155 => 49107108 | 156 => 49205154
      | 157 => 49302630 | 158 => 49399543 | 159 => 49500263 | 160 => 49596045
      | _ => 0

private def gammaBarCENum160StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 160 then decide (gammaBarCENum160 s ≤ gammaBarCENum160 (s + 1)) else true

private theorem gammaBarCENum160_step_all :
    (List.range 161).all gammaBarCENum160StepCheck = true := by decide

theorem gammaBarRatCE160_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 160) :
    gammaBarRatCE160 a ≤ gammaBarRatCE160 b := by
  have hnat : ∀ k, a + k ≤ 160 → gammaBarCENum160 a ≤ gammaBarCENum160 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum160_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum160StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 160 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum160 a ≤ gammaBarCENum160 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE160
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE160_ge_one {d : Nat} (h1 : 1 ≤ d) (h160 : d ≤ 160) :
    (1 : Rat) ≤ gammaBarRatCE160 d := by
  have h1le := gammaBarRatCE160_mono le_rfl h1 h160
  have h1eq : gammaBarRatCE160 1 = 1 := by
    unfold gammaBarRatCE160 gammaBarCENum160 gammaBarCENum96 gammaBarCENum64 gammaBarCENum; norm_num
  linarith

theorem gammaBarRatCE160_pos_real {d : Nat} (h1 : 1 ≤ d) (h160 : d ≤ 160) :
    (0 : ℝ) < (gammaBarRatCE160 d : ℝ) := by
  have hge := gammaBarRatCE160_ge_one h1 h160
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE160 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE160 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE160 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE160_eq (n : Nat) :
    ((expLower6NumCE160 n : Rat) / (expLower6DenCE160 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE160 expLower6DenCE160 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE160Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 160 then
    decide (gammaBarCENum160 s * expLower6DenCE160 ^ 4 ≤ 100000 * expLower6NumCE160 (lnGbCENat160 s) ^ 4)
  else true

private theorem lnGbCE160Check_all : (List.range 161).all lnGbCE160Check = true := by decide

theorem lnGbCENat160_spec {s : Nat} (hs2 : 2 ≤ s) (hs160 : s ≤ 160) :
    Real.log (gammaBarRatCE160 s : ℝ) ≤ (lnGbCENat160 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE160Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE160Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 160 := ⟨hs2, hs160⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum160 s * expLower6DenCE160 ^ 4 ≤ 100000 * expLower6NumCE160 (lnGbCENat160 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE160 s ≤ (expLowerRat 7 ((lnGbCENat160 s : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CE160_eq, div_pow]
    unfold gammaBarRatCE160
    have hden_pos : (0 : Rat) < (expLower6DenCE160 : Rat) ^ 4 := by
      unfold expLower6DenCE160; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat160 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat160 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE160_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat160 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat160 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat160 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat160 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE160 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat160 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE160 s : ℝ) ≤ Real.exp ((lnGbCENat160 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE160_pos_real (by omega) hs160)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 160`. -/
theorem ce_upperTriangular160 {d : Nat} (h1 : 1 ≤ d) (h160 : d ≤ 160)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE160 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h96 : d ≤ 96
  · have hEq : gammaBarRatCE160 d = gammaBarRatCE96 d := by
      unfold gammaBarRatCE160 gammaBarRatCE96 gammaBarCENum160; simp [h96]
    rw [hEq]
    exact ce_upperTriangular96 h1 h96 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum160 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd97 : 97 ≤ d := by omega
      interval_cases d
      · obtain ⟨v, hv, hle⟩ := ce_upperTriangular_97 R hupper hdiag
        exact ⟨v, hv, hle.trans (mul_le_mul_of_nonneg_right (by norm_num [gammaBarCENum160]) (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _))⟩
      · obtain ⟨v, hv, hle⟩ := ce_upperTriangular_98 R hupper hdiag
        exact ⟨v, hv, hle.trans (mul_le_mul_of_nonneg_right (by norm_num [gammaBarCENum160]) (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _))⟩
      · exact ce_upperTriangular_99 R hupper hdiag
      · exact ce_upperTriangular_100 R hupper hdiag
      · exact ce_upperTriangular_101 R hupper hdiag
      · exact ce_upperTriangular_102 R hupper hdiag
      · exact ce_upperTriangular_103 R hupper hdiag
      · exact ce_upperTriangular_104 R hupper hdiag
      · exact ce_upperTriangular_105 R hupper hdiag
      · exact ce_upperTriangular_106 R hupper hdiag
      · exact ce_upperTriangular_107 R hupper hdiag
      · exact ce_upperTriangular_108 R hupper hdiag
      · exact ce_upperTriangular_109 R hupper hdiag
      · exact ce_upperTriangular_110 R hupper hdiag
      · exact ce_upperTriangular_111 R hupper hdiag
      · exact ce_upperTriangular_112 R hupper hdiag
      · exact ce_upperTriangular_113 R hupper hdiag
      · exact ce_upperTriangular_114 R hupper hdiag
      · exact ce_upperTriangular_115 R hupper hdiag
      · exact ce_upperTriangular_116 R hupper hdiag
      · exact ce_upperTriangular_117 R hupper hdiag
      · exact ce_upperTriangular_118 R hupper hdiag
      · exact ce_upperTriangular_119 R hupper hdiag
      · exact ce_upperTriangular_120 R hupper hdiag
      · exact ce_upperTriangular_121 R hupper hdiag
      · exact ce_upperTriangular_122 R hupper hdiag
      · exact ce_upperTriangular_123 R hupper hdiag
      · exact ce_upperTriangular_124 R hupper hdiag
      · exact ce_upperTriangular_125 R hupper hdiag
      · exact ce_upperTriangular_126 R hupper hdiag
      · exact ce_upperTriangular_127 R hupper hdiag
      · exact ce_upperTriangular_128 R hupper hdiag
      · exact ce_upperTriangular_129 R hupper hdiag
      · exact ce_upperTriangular_130 R hupper hdiag
      · exact ce_upperTriangular_131 R hupper hdiag
      · exact ce_upperTriangular_132 R hupper hdiag
      · exact ce_upperTriangular_133 R hupper hdiag
      · exact ce_upperTriangular_134 R hupper hdiag
      · exact ce_upperTriangular_135 R hupper hdiag
      · exact ce_upperTriangular_136 R hupper hdiag
      · exact ce_upperTriangular_137 R hupper hdiag
      · exact ce_upperTriangular_138 R hupper hdiag
      · exact ce_upperTriangular_139 R hupper hdiag
      · exact ce_upperTriangular_140 R hupper hdiag
      · exact ce_upperTriangular_141 R hupper hdiag
      · exact ce_upperTriangular_142 R hupper hdiag
      · exact ce_upperTriangular_143 R hupper hdiag
      · exact ce_upperTriangular_144 R hupper hdiag
      · exact ce_upperTriangular_145 R hupper hdiag
      · exact ce_upperTriangular_146 R hupper hdiag
      · exact ce_upperTriangular_147 R hupper hdiag
      · exact ce_upperTriangular_148 R hupper hdiag
      · exact ce_upperTriangular_149 R hupper hdiag
      · exact ce_upperTriangular_150 R hupper hdiag
      · exact ce_upperTriangular_151 R hupper hdiag
      · exact ce_upperTriangular_152 R hupper hdiag
      · exact ce_upperTriangular_153 R hupper hdiag
      · exact ce_upperTriangular_154 R hupper hdiag
      · exact ce_upperTriangular_155 R hupper hdiag
      · exact ce_upperTriangular_156 R hupper hdiag
      · exact ce_upperTriangular_157 R hupper hdiag
      · exact ce_upperTriangular_158 R hupper hdiag
      · exact ce_upperTriangular_159 R hupper hdiag
      · exact ce_upperTriangular_160 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE160 d : ℝ) = (gammaBarCENum160 d : ℝ) / 100000 := by
      unfold gammaBarRatCE160; push_cast; rfl
    rwa [hcast]

theorem exists_short_block_vector_ce160 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs160 : stop - start ≤ 160) :
    ∃ z : Fin (stop - start) → Int, z ≠ 0 ∧
      (projBlockNormSq b start stop hstop z : ℝ) ^ (stop - start) ≤
        (gammaBarRatCE160 (stop - start) : ℝ) ^ (stop - start) *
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
  obtain ⟨z, hz_ne, hz_bound⟩ := ce_upperTriangular160 hs_pos hs160 R hupper hdiag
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

theorem blockClearedNorm_optimal_projected_pow_le_ce160 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs160 : stop - start ≤ 160)
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gammaBarRatCE160 (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ := exists_short_block_vector_ce160 b hind start stop hstart hstop hs160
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
      (gammaBarRatCE160 (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (gammaBarRatCE160 (stop - start) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

#print axioms gammaBarRatCE160_mono
#print axioms lnGbCENat160_spec
#print axioms ce_upperTriangular160
#print axioms exists_short_block_vector_ce160
#print axioms blockClearedNorm_optimal_projected_pow_le_ce160

end HermiteSVP.Bkz
