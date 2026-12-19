import Submission.BkzMath.Blichfeldt

/-!
# Wave-6 Additional Blichfeldt Target Certificates (`dim-160, 192, 208, 224, 256, 320`)

Separate leaf module importing `Blichfeldt` so all 6 targets compile in seconds
without invalidating the main `Blichfeldt.olean` cache.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz

theorem target_blich_dim160_beta46 :
    ∀ k, 1 ≤ k → k ≤ 160 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 46 1908 ≤ (3132 : ℝ) / 100 := by
  have hN : bkzN 160 46 = 159 := by decide
  have hcT : (1 - 1 / (bkzN 160 46 : ℝ)) ^ 1908 ≤ ((7 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 159) (T := 1908) (by omega)
      (rLog := 103 / 16384) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 160) (β := 46) (T := 1908) (gammaNum := 3132) (gammaDen := 100)
    (by omega) (by omega) (by omega) betaCertBlich_46
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 1048576) (by norm_num) hcT
    10 5 (by omega) (225709 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

theorem target_blich_dim192_beta46 :
    ∀ k, 1 ≤ k → k ≤ 192 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 46 2460 ≤ (6186 : ℝ) / 100 := by
  have hN : bkzN 192 46 = 205 := by decide
  have hcT : (1 - 1 / (bkzN 192 46 : ℝ)) ^ 2460 ≤ ((7 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 205) (T := 2460) (by omega)
      (rLog := 80 / 16384) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 192) (β := 46) (T := 2460) (gammaNum := 6186) (gammaDen := 100)
    (by omega) (by omega) (by omega) betaCertBlich_46
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 1048576) (by norm_num) hcT
    10 5 (by omega) (270323 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

theorem target_blich_dim208_beta45 :
    ∀ k, 1 ≤ k → k ≤ 208 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 45 2952 ≤ (9218 : ℝ) / 100 := by
  have hN : bkzN 208 45 = 246 := by decide
  have hcT : (1 - 1 / (bkzN 208 45 : ℝ)) ^ 2952 ≤ ((8 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 246) (T := 2952) (by omega)
      (rLog := 66 / 16384) (cT_hi := 8 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 208) (β := 45) (T := 2952) (gammaNum := 9218) (gammaDen := 100)
    (by omega) (by omega) (by omega) betaCertBlich_45
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 8 / 1048576) (by norm_num) hcT
    10 5 (by omega) (296465 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

theorem target_blich_dim224_beta45 :
    ∀ k, 1 ≤ k → k ≤ 224 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 45 3432 ≤ (13028 : ℝ) / 100 := by
  have hN : bkzN 224 45 = 286 := by decide
  have hcT : (1 - 1 / (bkzN 224 45 : ℝ)) ^ 3432 ≤ ((7 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 286) (T := 3432) (by omega)
      (rLog := 57 / 16384) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 224) (β := 45) (T := 3432) (gammaNum := 13028) (gammaDen := 100)
    (by omega) (by omega) (by omega) betaCertBlich_45
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 1048576) (by norm_num) hcT
    10 5 (by omega) (319135 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

theorem target_blich_dim256_beta45 :
    ∀ k, 1 ≤ k → k ≤ 256 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 45 4476 ≤ (2604 : ℝ) / 10 := by
  have hN : bkzN 256 45 = 373 := by decide
  have hcT : (1 - 1 / (bkzN 256 45 : ℝ)) ^ 4476 ≤ ((9 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 373) (T := 4476) (by omega)
      (rLog := 43 / 16384) (cT_hi := 9 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 256) (β := 45) (T := 4476) (gammaNum := 2604) (gammaDen := 10)
    (by omega) (by omega) (by omega) betaCertBlich_45
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 9 / 1048576) (by norm_num) hcT
    10 5 (by omega) (364525 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using h

theorem target_blich_dim320_beta45 :
    ∀ k, 1 ≤ k → k ≤ 320 →
      bkzHermiteBound gammaBarRatBlich (99/100) k 45 6984 ≤ (1043 : ℝ) / 1 := by
  have hN : bkzN 320 45 = 582 := by decide
  have hcT : (1 - 1 / (bkzN 320 45 : ℝ)) ^ 6984 ≤ ((7 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 582) (T := 6984) (by omega)
      (rLog := 28 / 16384) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_blich_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 320) (β := 45) (T := 6984) (gammaNum := 1043) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlich_45
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 7 / 1048576) (by norm_num) hcT
    10 5 (by omega) (455411 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

#print axioms target_blich_dim160_beta46
#print axioms target_blich_dim192_beta46
#print axioms target_blich_dim208_beta45
#print axioms target_blich_dim224_beta45
#print axioms target_blich_dim256_beta45
#print axioms target_blich_dim320_beta45

end HermiteSVP.Bkz
