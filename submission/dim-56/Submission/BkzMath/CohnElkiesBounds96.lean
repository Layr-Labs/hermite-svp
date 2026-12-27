import Submission.BkzMath.CohnElkiesBounds64
import Submission.BkzMath.CohnElkiesData7
import Submission.BkzMath.CohnElkiesData8
import Submission.BkzMath.CohnElkiesData9
import Submission.BkzMath.CohnElkiesData10

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 96` (Airy-Zero Odd+Even SOS Certificates)

Extends `CohnElkiesBounds64` (`d = 1..64`) with 32 newly verified pure-integer odd+even SOS
certificates `d = 65..96` (`CohnElkiesData7..10`, beating Blichfeldt by `4.10%..4.60%` across
every single dimension `65..96`), providing:
1. `gammaBarCENum96`, `gammaBarRatCE96`, `lnGbCENat96`, monotonicity, and exact `Real.log` upper bounds,
2. `ce_upperTriangular96`, `exists_short_block_vector_ce96`, `blockClearedNorm_optimal_projected_pow_le_ce96`,
   and `no_improve_gramDet_pow_le_ce96` for all `1 ≤ d ≤ 96`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum96 : Nat → Nat
  | d =>
    if d ≤ 64 then gammaBarCENum64 d
    else match d with
      | 65 => 880326 | 66 => 892263 | 67 => 903205 | 68 => 915141
      | 69 => 927078 | 70 => 938020 | 71 => 949957 | 72 => 961893
      | 73 => 973830 | 74 => 984772 | 75 => 996708 | 76 => 1008645
      | 77 => 1020582 | 78 => 1032518 | 79 => 1044455 | 80 => 1056391
      | 81 => 1062360 | 82 => 1074296 | 83 => 1086233 | 84 => 1097175
      | 85 => 1109112 | 86 => 1121048 | 87 => 1131990 | 88 => 1143927
      | 89 => 1156858 | 90 => 1168795 | 91 => 1181726 | 92 => 1191673
      | 93 => 1203610 | 94 => 1215546 | 95 => 1228478 | 96 => 1238425
      | _ => 0

def gammaBarRatCE96 (d : Nat) : Rat :=
  if d ≤ 64 then gammaBarRatCE64 d else (gammaBarCENum96 d : Rat) / 100000

def lnGbCENat96 : Nat → Nat
  | d =>
    if d ≤ 64 then lnGbCENat64 d
    else match d with
      | 65 => 36492610 | 66 => 36718582 | 67 => 36923077 | 68 => 37143343
      | 69 => 37360774 | 70 => 37557635 | 71 => 37769796 | 72 => 37979290
      | 73 => 38186218 | 74 => 38373681 | 75 => 38575814 | 76 => 38775557
      | 77 => 38972950 | 78 => 39168032 | 79 => 39360887 | 80 => 39551536
      | 81 => 39646069 | 82 => 39833523 | 83 => 40018920 | 84 => 40187083
      | 85 => 40368636 | 86 => 40548230 | 87 => 40711197 | 88 => 40887195
      | 89 => 41075789 | 90 => 41248024 | 91 => 41432628 | 92 => 41573262
      | 93 => 41740491 | 94 => 41906055 | 95 => 42083611 | 96 => 42218915
      | _ => 0

private def gammaBarCENum96StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 96 then decide (gammaBarCENum96 s ≤ gammaBarCENum96 (s + 1)) else true

private theorem gammaBarCENum96_step_all :
    (List.range 97).all gammaBarCENum96StepCheck = true := by decide

theorem gammaBarRatCE96_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 96) :
    gammaBarRatCE96 a ≤ gammaBarRatCE96 b := by
  have hnat : ∀ x y, 1 ≤ x → x ≤ y → y ≤ 96 → gammaBarCENum96 x ≤ gammaBarCENum96 y := by
    intro x y hx hxy hy
    have hstep : ∀ k, x + k ≤ 96 → gammaBarCENum96 x ≤ gammaBarCENum96 (x + k) := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hle
        have h1 := ih (by omega)
        have hchk := List.all_eq_true.mp gammaBarCENum96_step_all (x + k) (List.mem_range.mpr (by omega))
        unfold gammaBarCENum96StepCheck at hchk
        have hcond : 1 ≤ x + k ∧ x + k < 96 := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceIte] at hchk
        exact h1.trans (of_decide_eq_true hchk)
    simpa [Nat.add_sub_of_le hxy] using hstep (y - x) (by omega)
  by_cases hb64 : b ≤ 64
  · have ha64 : a ≤ 64 := by omega
    unfold gammaBarRatCE96; simp only [ha64, hb64, ↓reduceIte]
    exact gammaBarRatCE64_mono ha hab hb64
  · by_cases ha64 : a ≤ 64
    · have hle64 : gammaBarRatCE64 a ≤ gammaBarRatCE64 64 := gammaBarRatCE64_mono ha ha64 le_rfl
      have h65b : gammaBarCENum96 65 ≤ gammaBarCENum96 b := hnat 65 b (by omega) (by omega) hb
      have h65 : gammaBarCENum96 65 = 880326 := rfl
      unfold gammaBarRatCE96; simp only [ha64, hb64, ↓reduceIte]
      have h64_65 : gammaBarRatCE64 64 ≤ (880326 : Rat) / 100000 := by
        unfold gammaBarRatCE64 gammaBarCENum64; norm_num
      have hq : (880326 : Rat) / 100000 ≤ (gammaBarCENum96 b : Rat) / 100000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast (h65.symm.trans_le h65b)) (by norm_num)
      exact (hle64.trans h64_65).trans hq
    · unfold gammaBarRatCE96; simp only [ha64, hb64, ↓reduceIte]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hnat a b ha hab hb) (by norm_num)

theorem gammaBarRatCE96_ge_one {d : Nat} (h1 : 1 ≤ d) (h96 : d ≤ 96) :
    (1 : Rat) ≤ gammaBarRatCE96 d := by
  have h1le := gammaBarRatCE96_mono le_rfl h1 h96
  have h1eq : gammaBarRatCE96 1 = 1 := by
    unfold gammaBarRatCE96 gammaBarRatCE64 gammaBarCENum64 gammaBarCENum; norm_num
  linarith

theorem gammaBarRatCE96_pos_real {d : Nat} (h1 : 1 ≤ d) (h96 : d ≤ 96) :
    (0 : ℝ) < (gammaBarRatCE96 d : ℝ) := by
  have hge := gammaBarRatCE96_ge_one h1 h96
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE96 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE96 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE96 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE96_eq (n : Nat) :
    ((expLower6NumCE96 n : Rat) / (expLower6DenCE96 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE96 expLower6DenCE96 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE96Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 96 then
    decide (gammaBarCENum96 s * expLower6DenCE96 ^ 4 ≤ 100000 * expLower6NumCE96 (lnGbCENat96 s) ^ 4)
  else true

private theorem lnGbCE96Check_all : (List.range 97).all lnGbCE96Check = true := by decide

theorem lnGbCENat96_spec {s : Nat} (hs2 : 2 ≤ s) (hs96 : s ≤ 96) :
    Real.log (gammaBarRatCE96 s : ℝ) ≤ (lnGbCENat96 s : ℝ) / 16777216 := by
  by_cases hs64 : s ≤ 64
  · have hEq : gammaBarRatCE96 s = gammaBarRatCE64 s := by unfold gammaBarRatCE96; simp [hs64]
    have hLn : lnGbCENat96 s = lnGbCENat64 s := by unfold lnGbCENat96; simp [hs64]
    rw [hEq, hLn]
    exact lnGbCENat64_spec hs2 hs64
  · have hchk := List.all_eq_true.mp lnGbCE96Check_all s (List.mem_range.mpr (by omega))
    unfold lnGbCE96Check at hchk
    have hcond : 2 ≤ s ∧ s ≤ 96 := ⟨hs2, hs96⟩
    simp only [hcond, and_self, ↓reduceIte] at hchk
    have hnat : gammaBarCENum96 s * expLower6DenCE96 ^ 4 ≤ 100000 * expLower6NumCE96 (lnGbCENat96 s) ^ 4 :=
      of_decide_eq_true hchk
    have hQ : gammaBarRatCE96 s ≤ (expLowerRat 7 ((lnGbCENat96 s : Rat) / 67108864)) ^ 4 := by
      rw [← expLower6CE96_eq, div_pow]
      unfold gammaBarRatCE96; simp only [hs64, ↓reduceIte]
      have hden_pos : (0 : Rat) < (expLower6DenCE96 : Rat) ^ 4 := by
        unfold expLower6DenCE96; positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
      exact_mod_cast hnat
    have hy_nn : (0 : Rat) ≤ (lnGbCENat96 s : Rat) / 67108864 := by positivity
    have hlow := expLowerRat_le_exp hy_nn 7
    have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat96 s : Rat) / 67108864) : ℝ) := by
      rw [← expLower6CE96_eq]; positivity
    have hpow : ((expLowerRat 7 ((lnGbCENat96 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
        (Real.exp (((lnGbCENat96 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlow_nn hlow 4
    have hexp4 : (Real.exp (((lnGbCENat96 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
        Real.exp ((lnGbCENat96 s : ℝ) / 16777216) := by
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hQR : (gammaBarRatCE96 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat96 s : Rat) / 67108864) : ℝ)) ^ 4 := by
      have hc := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_pow] using hc
    have hle : (gammaBarRatCE96 s : ℝ) ≤ Real.exp ((lnGbCENat96 s : ℝ) / 16777216) :=
      (hQR.trans hpow).trans_eq hexp4
    exact (Real.log_le_iff_le_exp (gammaBarRatCE96_pos_real (by omega) hs96)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 96`. -/
theorem ce_upperTriangular96 {d : Nat} (h1 : 1 ≤ d) (h96 : d ≤ 96)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE96 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h64 : d ≤ 64
  · have hEq : gammaBarRatCE96 d = gammaBarRatCE64 d := by
      unfold gammaBarRatCE96; simp [h64]
    rw [hEq]
    exact ce_upperTriangular64 h1 h64 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum96 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd65 : 65 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_65 R hupper hdiag
      · exact ce_upperTriangular_66 R hupper hdiag
      · exact ce_upperTriangular_67 R hupper hdiag
      · exact ce_upperTriangular_68 R hupper hdiag
      · exact ce_upperTriangular_69 R hupper hdiag
      · exact ce_upperTriangular_70 R hupper hdiag
      · exact ce_upperTriangular_71 R hupper hdiag
      · exact ce_upperTriangular_72 R hupper hdiag
      · exact ce_upperTriangular_73 R hupper hdiag
      · exact ce_upperTriangular_74 R hupper hdiag
      · exact ce_upperTriangular_75 R hupper hdiag
      · exact ce_upperTriangular_76 R hupper hdiag
      · exact ce_upperTriangular_77 R hupper hdiag
      · exact ce_upperTriangular_78 R hupper hdiag
      · exact ce_upperTriangular_79 R hupper hdiag
      · exact ce_upperTriangular_80 R hupper hdiag
      · exact ce_upperTriangular_81 R hupper hdiag
      · exact ce_upperTriangular_82 R hupper hdiag
      · exact ce_upperTriangular_83 R hupper hdiag
      · exact ce_upperTriangular_84 R hupper hdiag
      · exact ce_upperTriangular_85 R hupper hdiag
      · exact ce_upperTriangular_86 R hupper hdiag
      · exact ce_upperTriangular_87 R hupper hdiag
      · exact ce_upperTriangular_88 R hupper hdiag
      · exact ce_upperTriangular_89 R hupper hdiag
      · exact ce_upperTriangular_90 R hupper hdiag
      · exact ce_upperTriangular_91 R hupper hdiag
      · exact ce_upperTriangular_92 R hupper hdiag
      · exact ce_upperTriangular_93 R hupper hdiag
      · exact ce_upperTriangular_94 R hupper hdiag
      · exact ce_upperTriangular_95 R hupper hdiag
      · exact ce_upperTriangular_96 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE96 d : ℝ) = (gammaBarCENum96 d : ℝ) / 100000 := by
      unfold gammaBarRatCE96; simp [h64]
    rwa [hcast]

theorem exists_short_block_vector_ce96 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs96 : stop - start ≤ 96) :
    ∃ z : Fin (stop - start) → Int, z ≠ 0 ∧
      (projBlockNormSq b start stop hstop z : ℝ) ^ (stop - start) ≤
        (gammaBarRatCE96 (stop - start) : ℝ) ^ (stop - start) *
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
  obtain ⟨z, hz_ne, hz_bound⟩ := ce_upperTriangular96 hs_pos hs96 R hupper hdiag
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

theorem blockClearedNorm_optimal_projected_pow_le_ce96 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs96 : stop - start ≤ 96)
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gammaBarRatCE96 (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ := exists_short_block_vector_ce96 b hind start stop hstart hstop hs96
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
      (gammaBarRatCE96 (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (gammaBarRatCE96 (stop - start) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

theorem no_improve_gramDet_pow_le_ce96 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs96 : stop - start ≤ 96)
    (hopt0 : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop (blockUnit0 start stop) ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ (stop - start) ≤
      (gammaBarRatCE96 (stop - start) : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let s := stop - start
  have hs : 1 ≤ s := by omega
  have hshort := blockClearedNorm_optimal_projected_pow_le_ce96 b hind start stop hstart hstop hs96
    (blockUnit0 start stop) hopt0
  have hproj_eq : (projectedNormSq b start stop (blockUnit0 start stop) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop (blockUnit0 start stop),
      projBlockNormSq_unit0 b start stop hstart hstop]
    have hnorm_rat := Hex.GramSchmidt.Int.basis_normSq b hind start (by omega)
    have hcast := congrArg (fun q : Rat => (q : ℝ)) hnorm_rat
    simpa using hcast
  rw [hproj_eq] at hshort
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  have hmul := mul_le_mul_of_nonneg_right hshort (pow_nonneg hd_pos.le (s - 1))
  have hlhs :
      ((Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) =
      (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ s := by
    have hd_pow :
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) =
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ s := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
    rw [div_pow, mul_assoc, hd_pow]
    field_simp [pow_ne_zero s hd_pos.ne']
  calc
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ s
        = ((Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ s *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hlhs.symm
    _ ≤ (gammaBarRatCE96 s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hmul
    _ = (gammaBarRatCE96 s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by ring

#print axioms gammaBarRatCE96_mono
#print axioms lnGbCENat96_spec
#print axioms ce_upperTriangular96
#print axioms blockClearedNorm_optimal_projected_pow_le_ce96
#print axioms no_improve_gramDet_pow_le_ce96

end HermiteSVP.Bkz
