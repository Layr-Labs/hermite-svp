import Submission.GenBiAddmul128
import Submission.FPEnumFastMath
import Submission.BkzMath.CohnElkiesBounds160
import Submission.BkzMath.RankinAndClamp

/-!
# Verified `lbl_add2048` (`PC 3540..3542`) & Multi-Prefix CE Radius Clamp (`lbl_ce_clamp`, PC `3543..3690` + EOF hooks `3754..3827`)

Certifies:
1. `run_add2048` (`3540..3542`, 3 cycles): `x7 := x7 + 2304` (`16 * FP_MAX_Q`), returns to `x3`.
2. `run_ce_clamp` (`3543..3690` + `lbl_ce_log10` `3754..3783` + `lbl_ce_exp_pwl5` `3784..3827` → `ret`, `≤ cyCeClamp q` cycles):
   - Executes `bi_add(rem0Addr, slot 4, slot 20, FP_ENUM_L_W)` setting `rem0Addr := fpRem0 Da`.
   - Scans `j = 0..q-1` reading `D(a + j)` from `dAddr (a + j)`, computes the 10-bit fixed-point
     log2 upper approximation `ceLog10 (D(a + j))`, accumulates `S_m = ∑_{j<m} ceLog10 (D(a+j))`,
     evaluates `C_m = ceCandVal S_m m` using the 5-piece piecewise-linear `ceGammaNum144` table
     and 10-bit `ceExp2_10` for every `m ∈ [2, q]`, and tracks the exact minimum `(best_mant, best_sh)`.
   - Materializes `best_C` into `slot 0`, compares with `rem0Addr` via `bi_cmp_u`, and copies
     `slot 0` into `rem0Addr` if strictly smaller.
   - Proves `rem0Addr = R0` with `0 < R0 ≤ fpRem0 Da`, upper clamp bound
     `R0 ≤ (ceGammaNum144 m / 1024) * (1005/1000) * (∏_{j<m} D(a+j))^{1/m}` for all `m ∈ [2, q]`,
     and lower validity bound `R0 = fpRem0 Da ∨ ∃ m ∈ [2, q], (1012/1000) * gammaBarRatCE144 m * (∏_{j<m} D(a+j))^{1/m} ≤ R0`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.Bkz

/-- Exact cycle budget for `lbl_ce_clamp` (`PC 3543..3690` + EOF hooks → `ret`). -/
def cyCeClamp (q : Nat) : Nat :=
  60 + (4 + 15 * FP_ENUM_L_W) + q * (160 + 6 * FP_ENUM_L_W) + (3 + 6 * FP_ENUM_L_W) + (4 + 10 * FP_ENUM_L_W) + (3 + 8 * FP_ENUM_L_W)

/-! ## Section 1: Pure `Nat`/`ℝ` Specification & Certified Inequalities for `lbl_ce_clamp` -/

/-- Exact 10-bit log2 upper approximation computed by `lbl_ce_log10` for `d ≥ 2^64`. -/
def ceLog10 (d : Nat) : Nat :=
  let e := Nat.log 2 d
  let f := (d / 2 ^ (e - 10)) % 1024
  let u := f + 1
  let corr := ((u * (1024 - u) * (13808 - 5 * u)) / 33554432) + 2
  1024 * e + u + corr

/-- Exact 10-bit `2^(r/1024) * 4096` upper approximation computed by `lbl_ce_exp_pwl5`. -/
def ceExp2_10 (r : Nat) : Nat :=
  4099 + (2840 * r) / 1024 + (r * r * (31968 + 8 * r)) / 33554432

/-- 5-piece piecewise-linear `1024 * γ̄_m` upper table for `2 ≤ m ≤ 144`. -/
def ceGammaNum144 (m : Nat) : Nat :=
  if m < 9 then 147 * m + 916
  else if m < 19 then 132 * m + 1031
  else if m < 41 then 124 * m + 1181
  else if m < 85 then 120 * m + 1357
  else 125 * m + 890

def ceCandSh (S m : Nat) : Nat := ((S + m - 1) / m) / 1024

def ceCandRem (S m : Nat) : Nat := ((S + m - 1) / m) % 1024

def ceCandMant (S m : Nat) : Nat := ceGammaNum144 m * ceExp2_10 (ceCandRem S m)

def ceCandVal (S m : Nat) : Nat := ceCandMant S m * 2 ^ (ceCandSh S m - 22)

/-- Fast 10-squaring `x ^ 1024` so Lean kernel & `leanchecker` both evaluate via GMP without
hitting `exponentiation.threshold`. -/
private def pow1024 (x : Nat) : Nat :=
  let x := x * x; let x := x * x; let x := x * x; let x := x * x; let x := x * x
  let x := x * x; let x := x * x; let x := x * x; let x := x * x; x * x

private theorem pow1024_eq (x : Nat) : pow1024 x = x ^ 1024 := by
  dsimp only [pow1024]; ring

-- Five finite integer inequalities proved purely by `decide`!
private def checkLog10LoAux : Nat → Bool
  | 0 => true
  | u + 1 =>
      let u1 := u + 1
      let corr := ((u1 * (1024 - u1) * (13808 - 5 * u1)) / 33554432) + 2
      Nat.ble (pow1024 (1024 + u1)) (pow1024 1024 <<< (u1 + corr)) && checkLog10LoAux u

private def checkLog10HiAux : Nat → Bool
  | 0 => true
  | u + 1 =>
      let u1 := u + 1
      let corr := ((u1 * (1024 - u1) * (13808 - 5 * u1)) / 33554432) + 2
      Nat.ble (pow1024 (5000 * 1024) <<< (u1 + corr)) (pow1024 (5013 * (1023 + u1))) && checkLog10HiAux u

private def checkExp2LoAux : Nat → Bool
  | 0 => true
  | k + 1 =>
      Nat.ble (pow1024 4096 <<< k) (pow1024 (ceExp2_10 k)) && checkExp2LoAux k

private def checkExp2HiAux : Nat → Bool
  | 0 => true
  | k + 1 =>
      Nat.ble (pow1024 (625 * ceExp2_10 k)) (pow1024 (626 * 4096) <<< k) && checkExp2HiAux k

private def checkGammaLoAux : Nat → Bool
  | 0 => true
  | 1 => true
  | m + 1 =>
      let m1 := m + 1
      Nat.ble (1012 * 1024 * gammaBarCENum160 m1) (1000 * 100000 * ceGammaNum144 m1) && checkGammaLoAux m

private theorem checkLog10LoAux_ok : checkLog10LoAux 1024 = true := by decide
private theorem checkLog10HiAux_ok : checkLog10HiAux 1024 = true := by decide
private theorem checkExp2LoAux_ok : checkExp2LoAux 1024 = true := by decide
private theorem checkExp2HiAux_ok : checkExp2HiAux 1024 = true := by decide
private theorem checkGammaLoAux_ok : checkGammaLoAux 160 = true := by decide
private theorem pow1024_two_le_fast : pow1024 25000 <<< 1 ≤ pow1024 25017 := by decide

private theorem pow1024_two_le : 25000 ^ 1024 * 2 ≤ 25017 ^ 1024 := by
  have h := pow1024_two_le_fast
  rw [Nat.shiftLeft_eq, pow_one, pow1024_eq, pow1024_eq] at h
  exact h

private theorem checkLog10LoAux_spec : ∀ n, checkLog10LoAux n = true → ∀ u, 1 ≤ u → u ≤ n →
    (1024 + u) ^ 1024 ≤ 1024 ^ 1024 * 2 ^ (u + (((u * (1024 - u) * (13808 - 5 * u)) / 33554432) + 2))
  | 0, _, _, h1, h2 => by omega
  | n + 1, h, u, h1, h2 => by
      simp only [checkLog10LoAux, Bool.and_eq_true] at h
      by_cases he : u = n + 1
      · subst he
        have hle := Nat.le_of_ble_eq_true h.1
        rwa [Nat.shiftLeft_eq, pow1024_eq, pow1024_eq] at hle
      · exact checkLog10LoAux_spec n h.2 u h1 (by omega)

private theorem checkLog10HiAux_spec : ∀ n, checkLog10HiAux n = true → ∀ u, 1 ≤ u → u ≤ n →
    5000 ^ 1024 * 2 ^ (u + (((u * (1024 - u) * (13808 - 5 * u)) / 33554432) + 2)) * 1024 ^ 1024 ≤
      5013 ^ 1024 * (1023 + u) ^ 1024
  | 0, _, _, h1, h2 => by omega
  | n + 1, h, u, h1, h2 => by
      simp only [checkLog10HiAux, Bool.and_eq_true] at h
      by_cases he : u = n + 1
      · subst he
        have hle := Nat.le_of_ble_eq_true h.1
        rw [Nat.shiftLeft_eq, pow1024_eq, pow1024_eq, mul_pow, mul_pow] at hle
        rw [Nat.mul_right_comm]; exact hle
      · exact checkLog10HiAux_spec n h.2 u h1 (by omega)

private theorem checkExp2LoAux_spec : ∀ n, checkExp2LoAux n = true → ∀ r < n,
    4096 ^ 1024 * 2 ^ r ≤ ceExp2_10 r ^ 1024
  | 0, _, _, hr => by omega
  | n + 1, h, r, hr => by
      simp only [checkExp2LoAux, Bool.and_eq_true] at h
      by_cases he : r = n
      · subst he
        have hle := Nat.le_of_ble_eq_true h.1
        rwa [Nat.shiftLeft_eq, pow1024_eq, pow1024_eq] at hle
      · exact checkExp2LoAux_spec n h.2 r (by omega)

private theorem checkExp2HiAux_spec : ∀ n, checkExp2HiAux n = true → ∀ r < n,
    (625 * ceExp2_10 r) ^ 1024 ≤ (626 * 4096) ^ 1024 * 2 ^ r
  | 0, _, _, hr => by omega
  | n + 1, h, r, hr => by
      simp only [checkExp2HiAux, Bool.and_eq_true] at h
      by_cases he : r = n
      · subst he
        have hle := Nat.le_of_ble_eq_true h.1
        rwa [Nat.shiftLeft_eq, pow1024_eq, pow1024_eq] at hle
      · exact checkExp2HiAux_spec n h.2 r (by omega)

private theorem checkGammaLoAux_spec : ∀ n, checkGammaLoAux n = true → ∀ m, 2 ≤ m → m ≤ n →
    1012 * 1024 * gammaBarCENum160 m ≤ 1000 * 100000 * ceGammaNum144 m
  | 0, _, _, h1, h2 => by omega
  | 1, _, _, h1, h2 => by omega
  | n + 2, h, m, h1, h2 => by
      simp only [checkGammaLoAux, Bool.and_eq_true] at h
      by_cases he : m = n + 2
      · subst he; exact Nat.le_of_ble_eq_true h.1
      · exact checkGammaLoAux_spec (n + 1) h.2 m h1 (by omega)

/-- For `d ≥ 2^64`, `ceLog10 d` (10-bit) lies in `[1024 * 64, 1024 * e + 1135]` and brackets `d^1024`. -/
theorem ceLog10_pow64_bounds {d : Nat} (hd : 2 ^ 64 ≤ d) :
    (d : ℝ) ^ 1024 ≤ (2 : ℝ) ^ (ceLog10 d) ∧
    (2 : ℝ) ^ (ceLog10 d) ≤ ((5013 / 5000 : ℝ) * (d : ℝ)) ^ 1024 ∧
    1024 * 64 ≤ ceLog10 d ∧
    ceLog10 d ≤ 1024 * Nat.log 2 d + 1135 := by
  have hd_pos : 0 < d := by omega
  set e := Nat.log 2 d
  have he_lo : 64 ≤ e := Nat.le_log_of_pow_le (by decide) hd
  have h2e_le : 2 ^ e ≤ d := Nat.pow_log_le_self 2 hd_pos.ne'
  have hd_lt : d < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) d
  have hdiv_ge : 1024 ≤ d / 2 ^ (e - 10) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : 1024 * 2 ^ (e - 10) = 2 ^ e := by
      rw [show (1024 : Nat) = 2 ^ 10 by decide, ← Nat.pow_add, show 10 + (e - 10) = e by omega]
    omega
  have hdiv_lt : d / 2 ^ (e - 10) < 2048 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2048 * 2 ^ (e - 10) = 2 ^ (e + 1) := by
      rw [show (2048 : Nat) = 2 ^ 11 by decide, ← Nat.pow_add, show 11 + (e - 10) = e + 1 by omega]
    omega
  set f := (d / 2 ^ (e - 10)) % 1024
  have hq_eq : d / 2 ^ (e - 10) = 1024 + f := by omega
  have hf_lt : f < 1024 := Nat.mod_lt _ (by decide)
  set u := f + 1
  have hu1 : 1 ≤ u := by omega
  have hu1024 : u ≤ 1024 := by omega
  set corr := ((u * (1024 - u) * (13808 - 5 * u)) / 33554432) + 2
  have hcorr_le : corr ≤ 111 := by
    have hmul : u * (1024 - u) ≤ 262144 := by
      have hsq : (0 : Int) ≤ ((u : Int) - 512) ^ 2 := sq_nonneg _
      have hid : (u : Int) * (1024 - (u : Int)) ≤ 262144 := by linarith
      have hsub : ((1024 - u : Nat) : Int) = 1024 - (u : Int) := by omega
      have hnat : ((u * (1024 - u) : Nat) : Int) ≤ 262144 := by rw [Nat.cast_mul, hsub]; exact hid
      exact_mod_cast hnat
    have h13808 : 13808 - 5 * u ≤ 13808 := by omega
    have hprod : u * (1024 - u) * (13808 - 5 * u) ≤ 262144 * 13808 := Nat.mul_le_mul hmul h13808
    omega
  have hlog_eq : ceLog10 d = 1024 * e + u + corr := rfl
  have hd_lo : (1024 + f) * 2 ^ (e - 10) ≤ d := by
    rw [← hq_eq]; exact Nat.div_mul_le_self d (2 ^ (e - 10))
  have hd_hi : d ≤ (1024 + u) * 2 ^ (e - 10) := by
    have hlt := Nat.lt_div_mul_add (a := d) (b := 2 ^ (e - 10)) (by positivity)
    rw [hq_eq] at hlt
    have : (1024 + f) * 2 ^ (e - 10) + 2 ^ (e - 10) = (1024 + u) * 2 ^ (e - 10) := by ring
    omega
  have hpow_split : (2 : ℝ) ^ (ceLog10 d) = ((2 : ℝ) ^ e) ^ 1024 * (2 : ℝ) ^ (u + corr) := by
    rw [hlog_eq, show 1024 * e + u + corr = e * 1024 + (u + corr) by omega, pow_add, pow_mul]
  have h2e_split : (2 : ℝ) ^ e = 1024 * (2 : ℝ) ^ (e - 10) := by
    rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, ← pow_add, show 10 + (e - 10) = e by omega]
  have hloN := checkLog10LoAux_spec 1024 checkLog10LoAux_ok u hu1 hu1024
  have hhiN := checkLog10HiAux_spec 1024 checkLog10HiAux_ok u hu1 hu1024
  have hloR : ((1024 + u : Nat) : ℝ) ^ 1024 ≤ (1024 : ℝ) ^ 1024 * (2 : ℝ) ^ (u + corr) := by
    exact_mod_cast hloN
  have hhiR : (5000 : ℝ) ^ 1024 * (2 : ℝ) ^ (u + corr) * (1024 : ℝ) ^ 1024 ≤
      (5013 : ℝ) ^ 1024 * ((1023 + u : Nat) : ℝ) ^ 1024 := by
    exact_mod_cast hhiN
  have h1023u : 1023 + u = 1024 + f := by omega
  rw [h1023u] at hhiR
  refine ⟨?_, ?_, by omega, by omega⟩
  · have hdR : (d : ℝ) ≤ ((1024 + u : Nat) : ℝ) * (2 : ℝ) ^ (e - 10) := by exact_mod_cast hd_hi
    calc (d : ℝ) ^ 1024
        ≤ (((1024 + u : Nat) : ℝ) * (2 : ℝ) ^ (e - 10)) ^ 1024 :=
          pow_le_pow_left₀ (Nat.cast_nonneg d) hdR 1024
      _ = ((1024 + u : Nat) : ℝ) ^ 1024 * ((2 : ℝ) ^ (e - 10)) ^ 1024 := mul_pow _ _ 1024
      _ ≤ ((1024 : ℝ) ^ 1024 * (2 : ℝ) ^ (u + corr)) * ((2 : ℝ) ^ (e - 10)) ^ 1024 :=
          mul_le_mul_of_nonneg_right hloR (by positivity)
      _ = (1024 * (2 : ℝ) ^ (e - 10)) ^ 1024 * (2 : ℝ) ^ (u + corr) := by rw [mul_pow]; ring
      _ = (2 : ℝ) ^ (ceLog10 d) := by rw [← h2e_split, hpow_split]
  · have hdR : ((1024 + f : Nat) : ℝ) * (2 : ℝ) ^ (e - 10) ≤ (d : ℝ) := by exact_mod_cast hd_lo
    have hstep : (2 : ℝ) ^ (u + corr) * (1024 : ℝ) ^ 1024 ≤
        (5013 / 5000 : ℝ) ^ 1024 * ((1024 + f : Nat) : ℝ) ^ 1024 := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (5000 : ℝ) ^ 1024)]
      linarith
    calc (2 : ℝ) ^ (ceLog10 d)
        = (1024 * (2 : ℝ) ^ (e - 10)) ^ 1024 * (2 : ℝ) ^ (u + corr) := by rw [hpow_split, h2e_split]
      _ = ((2 : ℝ) ^ (u + corr) * (1024 : ℝ) ^ 1024) * ((2 : ℝ) ^ (e - 10)) ^ 1024 := by rw [mul_pow]; ring
      _ ≤ ((5013 / 5000 : ℝ) ^ 1024 * ((1024 + f : Nat) : ℝ) ^ 1024) * ((2 : ℝ) ^ (e - 10)) ^ 1024 :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = (5013 / 5000 : ℝ) ^ 1024 * (((1024 + f : Nat) : ℝ) * (2 : ℝ) ^ (e - 10)) ^ 1024 := by rw [mul_pow]; ring
      _ ≤ (5013 / 5000 : ℝ) ^ 1024 * (d : ℝ) ^ 1024 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdR 1024) (by positivity)
      _ = ((5013 / 5000 : ℝ) * (d : ℝ)) ^ 1024 := (mul_pow _ _ 1024).symm

/-- End-to-end mathematical bounds on `ceCandVal S m` for `2 ≤ m ≤ 160` when `2^64 ≤ d j < 2^(64*(FP_ENUM_L_W-1))`. -/
theorem ceCandVal_spec {d : Nat → Nat} {m : Nat} (hm2 : 2 ≤ m) (hm160 : m ≤ 160)
    (hd_lo : ∀ j < m, 2 ^ 64 ≤ d j) (hd_hi : ∀ j < m, d j < 2 ^ (64 * (FP_ENUM_L_W - 1))) :
    let S := ∑ j ∈ Finset.range m, ceLog10 (d j)
    22 ≤ ceCandSh S m ∧
    (ceCandSh S m - 22) / 64 + 1 < FP_ENUM_L_W ∧
    0 < ceCandVal S m ∧
    ceCandVal S m < 2 ^ (64 * FP_ENUM_L_W - 1) ∧
    (1012 / 1000 : ℝ) * (gammaBarRatCE160 m : ℝ) *
      (∏ j ∈ Finset.range m, (d j : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤ (ceCandVal S m : ℝ) ∧
    (ceCandVal S m : ℝ) ≤
      ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
        (∏ j ∈ Finset.range m, (d j : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
  intro S
  have hLW : FP_ENUM_L_W = 8 := rfl
  have hS_lo : m * (1024 * 64) ≤ S := by
    have := Finset.sum_le_sum (s := Finset.range m) (f := fun _ => 1024 * 64)
      (g := fun j => ceLog10 (d j)) (fun j hj =>
        (ceLog10_pow64_bounds (hd_lo j (Finset.mem_range.mp hj))).2.2.1)
    simpa using this
  have hS_hi : S ≤ m * 458863 := by
    have := Finset.sum_le_sum (s := Finset.range m) (f := fun j => ceLog10 (d j))
      (g := fun _ => 458863) (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        have hlt := hd_hi j hj'
        have hlog : Nat.log 2 (d j) < 64 * (FP_ENUM_L_W - 1) :=
          Nat.log_lt_of_lt_pow (by have := hd_lo j hj'; omega) hlt
        have hb := (ceLog10_pow64_bounds (hd_lo j hj')).2.2.2
        omega)
    simpa using this
  set qm := (S + m - 1) / m
  have hqm_lo : 1024 * 64 ≤ qm := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : 1024 * 64 * m = m * (1024 * 64) := Nat.mul_comm _ _
    omega
  have hqm_hi : qm ≤ 458863 := by
    have : S + m - 1 < (458863 + 1) * m := by
      have hm_eq : (458863 + 1) * m = m * 458863 + m := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr this)
  have hsh_lo : 64 ≤ ceCandSh S m := by
    change 64 ≤ qm / 1024; omega
  have hsh_hi : ceCandSh S m ≤ 448 := by
    change qm / 1024 ≤ 448; omega
  have hword_lt : (ceCandSh S m - 22) / 64 + 1 < FP_ENUM_L_W := by
    rw [hLW]; omega
  have hmant_pos : 0 < ceCandMant S m := by
    unfold ceCandMant ceGammaNum144 ceExp2_10
    exact Nat.mul_pos (by split_ifs <;> omega) (by omega)
  have hmant_lt : ceCandMant S m < 2 ^ 28 := by
    have hr : ceCandRem S m < 1024 := Nat.mod_lt _ (by decide)
    have hgn : ceGammaNum144 m ≤ 20890 := by unfold ceGammaNum144; split_ifs <;> omega
    have hen : ceExp2_10 (ceCandRem S m) ≤ 8198 := by
      unfold ceExp2_10
      have hr2 : ceCandRem S m * ceCandRem S m ≤ 1023 * 1023 := Nat.mul_le_mul (by omega) (by omega)
      have hprod : ceCandRem S m * ceCandRem S m * (31968 + 8 * ceCandRem S m) ≤
          1023 * 1023 * (31968 + 8 * 1023) := Nat.mul_le_mul hr2 (by omega)
      omega
    calc ceCandMant S m ≤ 20890 * 8198 := Nat.mul_le_mul hgn hen
      _ < 2 ^ 28 := by decide
  have hval_pos : 0 < ceCandVal S m := by unfold ceCandVal; positivity
  have hval_lt : ceCandVal S m < 2 ^ (64 * FP_ENUM_L_W - 1) := by
    unfold ceCandVal
    calc ceCandMant S m * 2 ^ (ceCandSh S m - 22)
        < 2 ^ 28 * 2 ^ (ceCandSh S m - 22) := Nat.mul_lt_mul_of_pos_right hmant_lt (by positivity)
      _ = 2 ^ (28 + (ceCandSh S m - 22)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ (64 * FP_ENUM_L_W - 1) := Nat.pow_le_pow_right (by decide) (by change 28 + (ceCandSh S m - 22) ≤ 64 * 8 - 1; omega)
  set P : ℝ := ∏ j ∈ Finset.range m, (d j : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun j hj => by
    have h1 := hd_lo j (Finset.mem_range.mp hj); exact_mod_cast (by omega : 0 < d j)
  have hP1024_lo : P ^ 1024 ≤ (2 : ℝ) ^ S := by
    rw [← Finset.prod_pow, show (2 : ℝ) ^ S = ∏ j ∈ Finset.range m, (2 : ℝ) ^ ceLog10 (d j) from by
      simp [S, Finset.prod_pow_eq_pow_sum]]
    gcongr with j hj
    exact (ceLog10_pow64_bounds (hd_lo j (Finset.mem_range.mp hj))).1
  have hP1024_hi : (2 : ℝ) ^ S ≤ ((5013 / 5000 : ℝ) ^ m * P) ^ 1024 := by
    have hconst_prod : ((5013 / 5000 : ℝ) ^ m) ^ 1024 = ∏ _j ∈ Finset.range m, ((5013 / 5000 : ℝ) ^ 1024) := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [mul_pow, ← Finset.prod_pow, hconst_prod, ← Finset.prod_mul_distrib,
        show (2 : ℝ) ^ S = ∏ j ∈ Finset.range m, (2 : ℝ) ^ ceLog10 (d j) from by
          simp [S, Finset.prod_pow_eq_pow_sum]]
    gcongr with j hj
    rw [← mul_pow]; exact (ceLog10_pow64_bounds (hd_lo j (Finset.mem_range.mp hj))).2.1
  have hqm_ge_S : S ≤ qm * m := by
    have hdm : m * qm + (S + m - 1) % m = S + m - 1 := Nat.div_add_mod (S + m - 1) m
    have hlt := Nat.mod_lt (S + m - 1) (by omega : 0 < m)
    have hmc : qm * m = m * qm := Nat.mul_comm _ _
    omega
  have hqm_lt_Sm : qm * m ≤ S + m - 1 := Nat.div_mul_le_self (S + m - 1) m
  have h1024m_pos : 0 < 1024 * m := by omega
  have hgm_pow : (P ^ ((1 : ℝ) / (m : ℝ))) ^ (1024 * m) = P ^ 1024 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, Nat.cast_mul, Nat.cast_ofNat]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (1 : ℝ) / (m : ℝ) * (1024 * (m : ℝ)) = (1024 : Nat) by field_simp [hmR]; norm_num, Real.rpow_natCast]
  have hgm_pos : 0 < P ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hP_pos _
  have hqm_eq : qm = 1024 * ceCandSh S m + ceCandRem S m := (Nat.div_add_mod qm 1024).symm
  have hr_lt : ceCandRem S m < 1024 := Nat.mod_lt _ (by decide)
  have pow_cancel : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ (1024 * m) ≤ y ^ (1024 * m) → x ≤ y := by
    intro x y hx hy hle
    by_contra hgt; push_neg at hgt
    exact not_lt_of_ge hle (pow_lt_pow_left₀ hgt hy h1024m_pos.ne')
  have hexp_lo : (4096 : ℝ) ^ 1024 * (2 : ℝ) ^ ceCandRem S m ≤ (ceExp2_10 (ceCandRem S m) : ℝ) ^ 1024 := by
    exact_mod_cast checkExp2LoAux_spec 1024 checkExp2LoAux_ok (ceCandRem S m) hr_lt
  have hexp_hi : (625 : ℝ) ^ 1024 * (ceExp2_10 (ceCandRem S m) : ℝ) ^ 1024 ≤
      (626 : ℝ) ^ 1024 * (4096 : ℝ) ^ 1024 * (2 : ℝ) ^ ceCandRem S m := by
    have h := checkExp2HiAux_spec 1024 checkExp2HiAux_ok (ceCandRem S m) hr_lt
    have hR : ((625 : ℝ) * (ceExp2_10 (ceCandRem S m) : ℝ)) ^ 1024 ≤
        ((626 : ℝ) * (4096 : ℝ)) ^ 1024 * (2 : ℝ) ^ ceCandRem S m := by exact_mod_cast h
    simpa only [mul_pow] using hR
  have h2_1024 : (25000 : ℝ) ^ 1024 * 2 ≤ (25017 : ℝ) ^ 1024 := by exact_mod_cast pow1024_two_le
  have hcand_eq : (ceCandVal S m : ℝ) =
      ((ceGammaNum144 m : ℝ) / 1024) * (((ceExp2_10 (ceCandRem S m) : ℝ) / 4096) * (2 : ℝ) ^ ceCandSh S m) := by
    unfold ceCandVal ceCandMant
    push_cast
    have h2sh : (2 : ℝ) ^ ceCandSh S m = (2 : ℝ) ^ (ceCandSh S m - 22) * (2 : ℝ) ^ 22 := by
      rw [← pow_add, show ceCandSh S m - 22 + 22 = ceCandSh S m by omega]
    rw [h2sh]; norm_num; ring
  have hexp_ge_gm : P ^ ((1 : ℝ) / (m : ℝ)) ≤
      ((ceExp2_10 (ceCandRem S m) : ℝ) / 4096) * (2 : ℝ) ^ ceCandSh S m := by
    apply pow_cancel hgm_pos.le (by positivity)
    rw [hgm_pow, pow_mul, mul_pow, div_pow]
    have hbase : (2 : ℝ) ^ qm ≤ (((ceExp2_10 (ceCandRem S m) : ℝ) ^ 1024 / (4096 : ℝ) ^ 1024) *
        ((2 : ℝ) ^ ceCandSh S m) ^ 1024) := by
      rw [hqm_eq, pow_add, show (2 : ℝ) ^ (1024 * ceCandSh S m) = ((2 : ℝ) ^ ceCandSh S m) ^ 1024 by
        rw [Nat.mul_comm, pow_mul], mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (4096 : ℝ) ^ 1024)]
      linarith
    calc P ^ 1024 ≤ (2 : ℝ) ^ S := hP1024_lo
      _ ≤ (2 : ℝ) ^ (qm * m) := pow_le_pow_right₀ (by norm_num) hqm_ge_S
      _ = ((2 : ℝ) ^ qm) ^ m := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase m
  have hexp_le_gm : ((ceExp2_10 (ceCandRem S m) : ℝ) / 4096) * (2 : ℝ) ^ ceCandSh S m ≤
      (10049 / 10000 : ℝ) * P ^ ((1 : ℝ) / (m : ℝ)) := by
    apply pow_cancel (by positivity) (by positivity)
    rw [show ((10049 / 10000 : ℝ) * P ^ ((1 : ℝ) / (m : ℝ))) ^ (1024 * m) =
        (10049 / 10000 : ℝ) ^ (1024 * m) * (P ^ ((1 : ℝ) / (m : ℝ))) ^ (1024 * m) from mul_pow _ _ _,
      hgm_pow, pow_mul, mul_pow, div_pow]
    have hbase : ((ceExp2_10 (ceCandRem S m) : ℝ) ^ 1024 / (4096 : ℝ) ^ 1024) * ((2 : ℝ) ^ ceCandSh S m) ^ 1024 ≤
        (626 / 625 : ℝ) ^ 1024 * (2 : ℝ) ^ qm := by
      rw [hqm_eq, pow_add, show (2 : ℝ) ^ (1024 * ceCandSh S m) = ((2 : ℝ) ^ ceCandSh S m) ^ 1024 by
        rw [Nat.mul_comm, pow_mul]]
      have hdiv : (ceExp2_10 (ceCandRem S m) : ℝ) ^ 1024 / (4096 : ℝ) ^ 1024 ≤
          (626 / 625 : ℝ) ^ 1024 * (2 : ℝ) ^ ceCandRem S m := by
        rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (4096 : ℝ) ^ 1024)]
        have h625 : (0 : ℝ) < (625 : ℝ) ^ 1024 := by positivity
        rw [show (626 : ℝ) ^ 1024 / (625 : ℝ) ^ 1024 * (2 : ℝ) ^ ceCandRem S m * (4096 : ℝ) ^ 1024 =
            ((626 : ℝ) ^ 1024 * (4096 : ℝ) ^ 1024 * (2 : ℝ) ^ ceCandRem S m) / (625 : ℝ) ^ 1024 by ring,
          le_div_iff₀ h625]; linarith
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ceCandSh S m) 1024]
    have hconst : (626 / 625 : ℝ) * (25017 / 25000 : ℝ) * (5013 / 5000 : ℝ) ≤ 10049 / 10000 := by norm_num
    calc (((ceExp2_10 (ceCandRem S m) : ℝ) ^ 1024 / (4096 : ℝ) ^ 1024) * ((2 : ℝ) ^ ceCandSh S m) ^ 1024) ^ m
        ≤ ((626 / 625 : ℝ) ^ 1024 * (2 : ℝ) ^ qm) ^ m := pow_le_pow_left₀ (by positivity) hbase m
      _ = ((626 / 625 : ℝ) ^ 1024) ^ m * (2 : ℝ) ^ (qm * m) := by rw [mul_pow, ← pow_mul (2 : ℝ)]
      _ ≤ ((626 / 625 : ℝ) ^ 1024) ^ m * (2 : ℝ) ^ (S + m) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ = ((626 / 625 : ℝ) ^ 1024) ^ m * (2 : ℝ) ^ m * (2 : ℝ) ^ S := by rw [pow_add]; ring
      _ ≤ ((626 / 625 : ℝ) ^ 1024) ^ m * ((25017 / 25000 : ℝ) ^ 1024) ^ m * ((5013 / 5000 : ℝ) ^ m * P) ^ 1024 := by
          have h2m : (2 : ℝ) ^ m ≤ ((25017 / 25000 : ℝ) ^ 1024) ^ m :=
            pow_le_pow_left₀ (by norm_num) (by rw [div_pow, le_div_iff₀ (by positivity), mul_comm]; exact h2_1024) m
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2m (by positivity)) hP1024_hi (by positivity) (by positivity)
      _ = (((626 / 625 : ℝ) * (25017 / 25000 : ℝ) * (5013 / 5000 : ℝ)) ^ (1024 * m)) * P ^ 1024 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_pow, mul_pow,
              show m * 1024 = 1024 * m from Nat.mul_comm _ _]; ring
      _ ≤ (10049 / 10000 : ℝ) ^ (1024 * m) * P ^ 1024 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hconst _) (by positivity)
  have hgam_lo : (1012 / 1000 : ℝ) * (gammaBarRatCE160 m : ℝ) ≤ (ceGammaNum144 m : ℝ) / 1024 := by
    have hN := checkGammaLoAux_spec 160 checkGammaLoAux_ok m hm2 hm160
    have hR : (1012 : ℝ) * 1024 * (gammaBarCENum160 m : ℝ) ≤ 1000 * 100000 * (ceGammaNum144 m : ℝ) := by
      exact_mod_cast hN
    unfold gammaBarRatCE160; push_cast
    linarith
  refine ⟨by omega, hword_lt, hval_pos, hval_lt, ?_, ?_⟩
  · rw [hcand_eq]
    calc (1012 / 1000 : ℝ) * (gammaBarRatCE160 m : ℝ) * P ^ ((1 : ℝ) / (m : ℝ))
        ≤ ((ceGammaNum144 m : ℝ) / 1024) * P ^ ((1 : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hgam_lo hgm_pos.le
      _ ≤ ((ceGammaNum144 m : ℝ) / 1024) * (((ceExp2_10 (ceCandRem S m) : ℝ) / 4096) * (2 : ℝ) ^ ceCandSh S m) :=
          mul_le_mul_of_nonneg_left hexp_ge_gm (by positivity)
  · rw [hcand_eq]
    calc ((ceGammaNum144 m : ℝ) / 1024) * (((ceExp2_10 (ceCandRem S m) : ℝ) / 4096) * (2 : ℝ) ^ ceCandSh S m)
        ≤ ((ceGammaNum144 m : ℝ) / 1024) * ((10049 / 10000 : ℝ) * P ^ ((1 : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le_gm (by positivity)
      _ = ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) * P ^ ((1 : ℝ) / (m : ℝ)) := by ring

/-! ## Section 2: `run_add2048` (`PC 3540..3542`, 3 cycles) & Auxiliary Step Lemmas -/

/-- `lbl_add2048` (`PC 3540..3542`): adds `2304` (`16 * FP_MAX_Q`) to `x7` and returns to `x3`. -/
theorem run_add2048 {regions : MemoryRegions} {s : State} {v ret : Nat}
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_add2048))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 v)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 (4096 + 4 * ret)) :
    ∃ sf : State, GuardedRunsLe regions s sf 3 3 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.mem = s.mem ∧
      sf.getReg .x7 = BitVec.ofNat 64 (v + 2560) ∧
      (∀ r, r ≠ .x7 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_addi_nat_ex (idx := 3540) (rd := .x7) (off := 1280)
    (by decide) hpc dec_3540 hx7 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_addi_nat_ex (idx := 3541) (rd := .x7) (off := 1280)
    (by decide) hpc1 dec_3541 hx7_1 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_jalr_reg_ex (idx := 3542) (target := ret)
    (by decide) hpc2 dec_3542 ((hr2 .x3 (by decide)).trans ((hr1 .x3 (by decide)).trans hx3)) hret
  refine ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
      (GuardedRunsLe.of_exact r3)).mono (by decide) (by decide),
    hpc3, hm3.trans (hm2.trans hm1), ?_, fun r hr => (hr3 r).trans ((hr2 r hr).trans (hr1 r hr))⟩
  rw [hr3 .x7, hx7_2, show v + 1280 + 1280 = v + 2560 by omega]

private theorem step_nop_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12)))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]; unfold MachineState.setReg; simp only [beq_self_eq_true, ↓reduceIte, hpc, pc_add4]

private theorem step_andi_nat_ex {regions : MemoryRegions} {s : State} {idx a mask : Nat}
    {rd rs1 : Reg} {imm : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ANDI rd rs1 imm)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a)
    (himm : imm = BitVec.ofNat 12 mask) (hmask : mask < 2048) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a &&& mask) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hse : signExtend12 (BitVec.ofNat 12 mask) = BitVec.ofNat 64 mask := by
    apply BitVec.eq_of_toNat_eq
    have hmsb : (BitVec.ofNat 12 mask).msb = false := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]; exact decide_eq_false (by omega)
    simp [signExtend12, BitVec.toNat_signExtend, hmsb,
      Nat.mod_eq_of_lt (by omega : mask < 4096), Nat.mod_eq_of_lt (by omega : mask < 2 ^ 64)]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a &&& mask)) hidx hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩ (by
      dsimp only [execInstrBr]; rw [hrs1, himm, hse]
      congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and]) hrd
  simpa only [instructionCycles] using h

private theorem step_srl_nat_ex {regions : MemoryRegions} {s : State} {idx a sh : Nat}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRL rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrs2 : s.getReg rs2 = BitVec.ofNat 64 sh)
    (ha : a < 2 ^ 64) (hsh : sh < 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a / 2 ^ sh) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a / 2 ^ sh)) hidx hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩ (by
      dsimp only [execInstrBr]; rw [hrs1, hrs2]
      congr 2; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
      have hsh_mod : sh % 2 ^ 64 % 64 = sh := by
        rw [Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh]
      rw [hsh_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]) hrd
  simpa only [instructionCycles] using h

private theorem step_sll_nat_ex {regions : MemoryRegions} {s : State} {idx a sh : Nat}
    {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLL rd rs1 rs2)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a) (hrs2 : s.getReg rs2 = BitVec.ofNat 64 sh)
    (hsh : sh < 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (a * 2 ^ sh) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 (a * 2 ^ sh)) hidx hpc hdec rfl (by simp) (by simp)
    ⟨by simp, by simp, by simp⟩ (by
      dsimp only [execInstrBr]; rw [hrs1, hrs2]
      congr 2; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have hsh_mod : sh % 2 ^ 64 % 64 = sh := by
        rw [Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh]
      rw [hsh_mod, Nat.shiftLeft_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]) hrd
  simpa only [instructionCycles] using h

private theorem step_bgeu_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGEU rs1 rs2 off)))
    (hcond : (BitVec.ult (s.getReg rs1) (s.getReg rs2) = false ∧
        BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 off = BitVec.ofNat 64 (4096 + 4 * target)) ∨
      (BitVec.ult (s.getReg rs1) (s.getReg rs2) = true ∧ target = idx + 1)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine step_br_ex hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl ?_
  dsimp only [execInstrBr]
  rcases hcond with ⟨hf, hpc'⟩ | ⟨ht, rfl⟩
  · simp [hf, hpc, hpc']
  · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc]
    exact congrArg (MachineState.setPC s) (pc_add4 (idx := idx))

private theorem bv64_and_63 (n : Nat) : (n &&& 63) = n % 64 := by
  exact Nat.and_two_pow_sub_one_eq_mod n 6

private theorem bv64_and_1023 (n : Nat) : (n &&& 1023) = n % 1024 := by
  exact Nat.and_two_pow_sub_one_eq_mod n 10

private theorem bv64_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_slt_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos (by omega)]
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [if_pos (by omega)]
  simp only [BitVec.slt, ha', hb', decide_eq_decide]; omega

private theorem bv64_slt_ofInt {a b : Int}
    (ha1 : -(2 ^ 63 : Int) ≤ a) (ha2 : a < 2 ^ 63)
    (hb1 : -(2 ^ 63 : Int) ≤ b) (hb2 : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a < b) := by
  have ha' : (BitVec.ofInt 64 a).toInt = a := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
  have hb' : (BitVec.ofInt 64 b).toInt = b := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)]
  simp only [BitVec.slt, ha', hb']

private theorem pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
    (hidx : 4096 + 4 * idx < 2 ^ 64)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse]
  omega

private theorem bv64_add_sext12_neg8_ce {a : Nat} (ha : 8 ≤ a) (ha64 : a < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (4088 : BitVec 12) = BitVec.ofNat 64 (a - 8) := by
  simpa using bv64_add_sext12_neg_nat (a := a) (off := 8) (by decide) (by decide) ha ha64

private theorem ce_getU_of_mem_eq {s1 s2 : State} {addr L : Nat} (hm : s1.mem = s2.mem) :
    getU s1 addr L = getU s2 addr L := by
  unfold getU
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rdW_of_mem_eq hm]

private theorem ce_getU_split_top {s : State} {addr L k : Nat} (hk : k < L)
    (hhi : ∀ i, k < i → i < L → (rdW s (addr + 8 * i)).toNat = 0) :
    getU s addr L = getU s addr (k + 1) := by
  induction L with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm; rfl
    · have hklt : k < m := by omega
      have hzero : (rdW s (addr + 8 * m)).toNat = 0 := hhi m hklt (by omega)
      have hstep : getU s addr (m + 1) = getU s addr m := by
        unfold getU; rw [Finset.sum_range_succ, hzero, Nat.zero_mul, Nat.add_zero]
      rw [hstep]
      exact ih hklt (fun i hi1 hi2 => hhi i hi1 (by omega))

private theorem getU_top_two {s : State} {addr L k : Nat} (hk1 : 1 ≤ k) (hkL : k < L)
    (hhi : ∀ i, k < i → i < L → (rdW s (addr + 8 * i)).toNat = 0) :
    getU s addr L =
      (rdW s (addr + 8 * k)).toNat * 2 ^ (64 * k) +
      (rdW s (addr + 8 * (k - 1))).toNat * 2 ^ (64 * (k - 1)) +
      getU s addr (k - 1) := by
  rw [ce_getU_split_top hkL hhi]
  have h1 : getU s addr (k + 1) = getU s addr k + (rdW s (addr + 8 * k)).toNat * 2 ^ (64 * k) := by
    unfold getU; exact Finset.sum_range_succ _ k
  have hk_eq : k = (k - 1) + 1 := by omega
  have h2 : getU s addr k = getU s addr (k - 1) + (rdW s (addr + 8 * (k - 1))).toNat * 2 ^ (64 * (k - 1)) := by
    conv_lhs => rw [hk_eq]
    unfold getU; exact Finset.sum_range_succ _ (k - 1)
  rw [h1, h2]; ring

/-! ## Section 3: `run_ce_top_limb` (`3555..3564`), `run_ce_msb` (`3565..3589`), `run_ce_log6` (`3590..3616`) -/

private theorem ce_scan_loop {regions : MemoryRegions} {addr : Nat} {s0 : State}
    (hbuf : BufOk regions addr FP_ENUM_L_W false)
    (hv_lo : 2 ^ 64 ≤ getU s0 addr FP_ENUM_L_W) :
    ∀ (k : Nat) (s : State), k < FP_ENUM_L_W →
      s.mem = s0.mem →
      (∀ i, k < i → i < FP_ENUM_L_W → (rdW s (addr + 8 * i)).toNat = 0) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 3556) →
      s.getReg .x5 = BitVec.ofNat 64 k →
      s.getReg .x14 = BitVec.ofNat 64 addr →
      ∃ sf : State, ∃ t : Nat,
        GuardedRunsLe regions s sf (6 * (k + 1)) (6 * (k + 1)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3562) ∧
        sf.mem = s.mem ∧
        1 ≤ t ∧ t ≤ k ∧ t < FP_ENUM_L_W ∧
        (rdW s (addr + 8 * t)).toNat ≠ 0 ∧
        (∀ i, t < i → i < FP_ENUM_L_W → (rdW s (addr + 8 * i)).toNat = 0) ∧
        sf.getReg .x5 = BitVec.ofNat 64 t ∧
        sf.getReg .x6 = BitVec.ofNat 64 (addr + 8 * t) ∧
        sf.getReg .x7 = rdW s (addr + 8 * t) ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → sf.getReg r = s.getReg r) := by
  intro k
  induction k with
  | zero =>
    intro s _ hmem hhi _ _ _
    have hlt : getU s0 addr FP_ENUM_L_W < 2 ^ 64 := by
      have hsplit : getU s0 addr FP_ENUM_L_W = getU s0 addr 1 := by
        have hhi0 : ∀ i, 0 < i → i < FP_ENUM_L_W → (rdW s0 (addr + 8 * i)).toNat = 0 := fun i hi1 hi2 => by
          simpa [rdW_of_mem_eq hmem] using hhi i hi1 hi2
        exact ce_getU_split_top (by decide : 0 < FP_ENUM_L_W) hhi0
      rw [hsplit]
      exact getU_lt s0 addr 1
    omega
  | succ k ih =>
    intro s hk hmem hhi hpc hx5 hx14
    have hlt64 := hbuf.lt_pow64
    have hwk := hbuf.word hk
    have hLW : FP_ENUM_L_W = 8 := rfl
    obtain ⟨s1, r1, hpc1, hm1, hx6_1, hr1⟩ := step_slli3_nat_ex (idx := 3556) (by decide) hpc dec_3556 hx5 (by omega) (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_add_nat_ex (idx := 3557) (by decide) hpc1 dec_3557
      ((hr1 .x14 (by decide)).trans hx14) hx6_1 (by decide)
    have hm2s : s2.mem = s.mem := hm2.trans hm1
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 3558) (addr := addr + 8 * (k + 1)) (by decide) hpc2 dec_3558
      (by rw [hx6_2, sext12_zero, BitVec.add_zero])
      hwk.1 hwk.2.1 hwk.2.2 (by decide)
    have hm3s : s3.mem = s.mem := hm3.trans hm2s
    rw [rdW_of_mem_eq hm2s] at hx7_3
    by_cases hnz : (rdW s (addr + 8 * (k + 1))).toNat = 0
    · have hzw : rdW s (addr + 8 * (k + 1)) = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hnz)
      obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 3559) (target := 3560) (by decide) hpc3 dec_3559
        (Or.inr ⟨by rw [hx7_3, hzw, getReg_x0], rfl⟩)
      obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_addi_neg1_ex (idx := 3560) (by decide) hpc4 dec_3560
        ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5 (by decide)).trans hx5))))
        (by omega) (by omega) (by decide)
      rw [show k + 1 - 1 = k by omega] at hx5_5
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bge_ex (idx := 3561) (target := 3556) (by decide) hpc5 dec_3561
        (Or.inl ⟨by rw [hx5_5, getReg_x0, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
            bv64_slt_ofNat (by omega) (by decide)]; simp,
          pc_branch_bwd (idx := 3561) (off := 8172) (target := 3556) (by decide) (by decide) (by decide) (by decide)⟩)
      have hm6s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans hm3s))
      have hhi' : ∀ i, k < i → i < FP_ENUM_L_W → (rdW s6 (addr + 8 * i)).toNat = 0 := fun i hi1 hi2 => by
        rw [rdW_of_mem_eq hm6s]
        by_cases heq : i = k + 1
        · subst heq; exact hnz
        · exact hhi i (by omega) hi2
      have hkeep6 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s6.getReg r = s.getReg r := fun r h5 h6 h7 =>
        (hr6 r).trans ((hr5 r h5).trans ((hr4 r).trans ((hr3 r h7).trans ((hr2 r h6).trans (hr1 r h6)))))
      obtain ⟨sf, t, rtail, hpcf, hmf, ht1, htk, htL, htnz, hthi, hx5f, hx6f, hx7f, hrf⟩ :=
        ih s6 (by omega) (hm6s.trans hmem) hhi' hpc6 ((hr6 .x5).trans hx5_5)
          (hkeep6 .x14 (by decide) (by decide) (by decide) |>.trans hx14)
      have hrun_step : GuardedRunsLe regions s s6 6 6 :=
        ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
          (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
          (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by decide) (by decide)
      refine ⟨sf, t, (hrun_step.thenDo rtail).mono (by omega) (by omega), hpcf, hmf.trans hm6s,
        ht1, by omega, htL, by rwa [rdW_of_mem_eq hm6s] at htnz,
        fun i hi1 hi2 => by simpa [rdW_of_mem_eq hm6s] using hthi i hi1 hi2,
        hx5f, hx6f, by rwa [rdW_of_mem_eq hm6s] at hx7f,
        fun r h5 h6 h7 => (hrf r h5 h6 h7).trans (hkeep6 r h5 h6 h7)⟩
    · have hne0 : rdW s (addr + 8 * (k + 1)) ≠ 0#64 := fun hc => hnz (by rw [hc]; rfl)
      obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 3559) (target := 3562) (by decide) hpc3 dec_3559
        (Or.inl ⟨by rw [hx7_3, getReg_x0]; exact hne0,
          pc_branch_fwd (idx := 3559) (off := 12) (target := 3562) (by decide) (by decide)⟩)
      have hrun : GuardedRunsLe regions s s4 4 4 :=
        ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
          (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide)
      refine ⟨s4, k + 1, hrun.mono (by omega) (by omega), hpc4, hm4.trans hm3s,
        by omega, le_rfl, hk, hnz, hhi,
        (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5 (by decide)).trans hx5))),
        by rw [hr4 .x6, hr3 .x6 (by decide), hx6_2],
        (hr4 .x7).trans hx7_3,
        fun r h5 h6 h7 => (hr4 r).trans ((hr3 r h7).trans ((hr2 r h6).trans (hr1 r h6)))⟩

private theorem run_ce_top_limb {regions : MemoryRegions} {s : State} {addr : Nat}
    (hbuf : BufOk regions addr FP_ENUM_L_W false)
    (hv_lo : 2 ^ 64 ≤ getU s addr FP_ENUM_L_W)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3555))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 FP_ENUM_L_W)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 addr) :
    ∃ sf : State, ∃ t : Nat,
      GuardedRunsLe regions s sf (4 + 6 * FP_ENUM_L_W) (4 + 6 * FP_ENUM_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 3565) ∧
      sf.mem = s.mem ∧
      1 ≤ t ∧ t < FP_ENUM_L_W ∧
      (rdW s (addr + 8 * t)).toNat ≠ 0 ∧
      (∀ i, t < i → i < FP_ENUM_L_W → (rdW s (addr + 8 * i)).toNat = 0) ∧
      sf.getReg .x5 = BitVec.ofNat 64 t ∧
      sf.getReg .x7 = rdW s (addr + 8 * t) ∧
      sf.getReg .x28 = rdW s (addr + 8 * (t - 1)) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → sf.getReg r = s.getReg r) := by
  have hlt64 := hbuf.lt_pow64
  have hLW : FP_ENUM_L_W = 8 := rfl
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_addi_neg1_ex (idx := 3555) (by decide) hpc dec_3555
    hx9 (by omega) (by omega) (by decide)
  obtain ⟨s2, t, r2, hpc2, hm2, ht1, _, htL, htnz, hthi, hx5_2, hx6_2, hx7_2, hr2⟩ :=
    ce_scan_loop (s0 := s) hbuf hv_lo (FP_ENUM_L_W - 1) s1 (by omega) hm1 (fun i hi1 hi2 => by omega)
      hpc1 hx5_1 ((hr1 .x14 (by decide)).trans hx14)
  have hm2s : s2.mem = s.mem := hm2.trans hm1
  obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_li_nat_ex (idx := 3562) (rd := .x28) (rd_nat := 0)
    (by decide) hpc2 dec_3562 (by decide) (by decide) (by decide)
  have hne_s3 : s3.getReg .x5 ≠ s3.getReg .x0 := by
    rw [hr3 .x5 (by decide), hx5_2, getReg_x0]; intro hc
    have htn := congrArg BitVec.toNat hc
    rw [bv64_toNat_eq (by omega)] at htn; simp at htn; omega
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_beq_ex (idx := 3563) (target := 3564) (by decide) hpc3 dec_3563
    (Or.inr ⟨hne_s3, rfl⟩)
  have hwm1 := hbuf.word (show t - 1 < FP_ENUM_L_W by omega)
  have haddr_m1 : addr + 8 * t - 8 = addr + 8 * (t - 1) := by omega
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_ld_ex (idx := 3564) (addr := addr + 8 * (t - 1)) (by decide) hpc4 dec_3564
    (by rw [hr4 .x6, hr3 .x6 (by decide), hx6_2, bv64_add_sext12_neg8_ce (by omega) (by omega), haddr_m1])
    hwm1.1 hwm1.2.1 hwm1.2.2 (by decide)
  have hm4s : s4.mem = s.mem := hm4.trans (hm3.trans hm2s)
  rw [rdW_of_mem_eq hm4s] at hx28_5
  have hrun : GuardedRunsLe regions s s5 (4 + 6 * FP_ENUM_L_W) (4 + 6 * FP_ENUM_L_W) :=
    (((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega)
  refine ⟨s5, t, hrun, hpc5, hm5.trans hm4s, ht1, htL,
    by rwa [rdW_of_mem_eq hm1] at htnz,
    fun i hi1 hi2 => by simpa [rdW_of_mem_eq hm1] using hthi i hi1 hi2,
    (hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans hx5_2)),
    by rw [hr5 .x7 (by decide), hr4 .x7, hr3 .x7 (by decide), hx7_2, rdW_of_mem_eq hm1],
    hx28_5,
    fun r h5 h6 h7 h28 => (hr5 r h28).trans ((hr4 r).trans ((hr3 r h28).trans ((hr2 r h5 h6 h7).trans (hr1 r h5))))⟩

/-- Single binary-search stage (`PC idx..idx+3 → idx+4`) for `run_ce_msb`:
if `x30 ≥ 2^sh` then `x29 += sh, x30 := x30 / 2^sh`, else unchanged. -/
private theorem ce_msb_stage {regions : MemoryRegions} {s : State} {idx sh acc v : Nat}
    (hidx : idx + 4 < 2 ^ 40) (hsh0 : 0 < sh) (hsh : sh ≤ 32)
    (hacc : acc + sh < 64) (hv0 : 0 < v) (hv : v < 2 ^ (2 * sh))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI .x31 .x30 (BitVec.ofNat 6 sh))))
    (hdec1 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (12 : BitVec 13))))
    (hdec2 : (image.code[idx + 2]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (BitVec.ofNat 12 sh))))
    (hdec3 : (image.code[idx + 3]?).bind decodeInstruction = some (.base (.ADDI .x30 .x31 (0 : BitVec 12))))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 acc)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 v) :
    ∃ sf : State, ∃ acc' v' : Nat,
      GuardedRunsLe regions s sf 4 4 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 4)) ∧
      sf.mem = s.mem ∧
      0 < v' ∧ v' < 2 ^ sh ∧
      acc' + Nat.log2 v' = acc + Nat.log2 v ∧
      acc' ≤ acc + sh ∧
      sf.getReg .x29 = BitVec.ofNat 64 acc' ∧
      sf.getReg .x30 = BitVec.ofNat 64 v' ∧
      (∀ r, r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  have hv64 : v < 2 ^ 64 := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨s1, r1, hpc1, hm1, hx31_1, hr1⟩ := step_srli_nat_ex (idx := idx) (a := v) (sh := sh)
    (by omega) hpc hdec0 hx30 rfl (by omega) hv64 (by decide)
  by_cases hq0 : v / 2 ^ sh = 0
  · have hlt : v < 2 ^ sh := by
      by_contra hge; push Not at hge
      have : 1 ≤ v / 2 ^ sh := Nat.div_pos hge (by positivity)
      omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_beq_ex (idx := idx + 1) (target := idx + 4)
      (by omega) hpc1 hdec1 (Or.inl ⟨by rw [hx31_1, hq0, getReg_x0],
        pc_branch_fwd (idx := idx + 1) (off := 12) (target := idx + 4) (by decide) (by omega)⟩)
    exact ⟨s2, acc, v, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by decide) (by decide),
      hpc2, hm2.trans hm1, hv0, hlt, rfl, by omega,
      (hr2 .x29).trans ((hr1 .x29 (by decide)).trans hx29),
      (hr2 .x30).trans ((hr1 .x30 (by decide)).trans hx30),
      fun r h29 h30 h31 => (hr2 r).trans (hr1 r h31)⟩
  · have hge : 2 ^ sh ≤ v := by
      by_contra hlt; push Not at hlt
      exact hq0 (Nat.div_eq_of_lt hlt)
    have hq_pos : 0 < v / 2 ^ sh := Nat.pos_of_ne_zero hq0
    have hq_lt : v / 2 ^ sh < 2 ^ sh := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show sh + sh = 2 * sh by omega]; exact hv
    have hne : BitVec.ofNat 64 (v / 2 ^ sh) ≠ 0#64 := fun hc => by
      have htn := congrArg BitVec.toNat hc
      rw [bv64_toNat_eq (lt_of_le_of_lt (Nat.div_le_self _ _) hv64)] at htn; simp at htn; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_beq_ex (idx := idx + 1) (target := idx + 2)
      (by omega) hpc1 hdec1 (Or.inr ⟨by rw [hx31_1, getReg_x0]; exact hne, by omega⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_addi_nat_ex (idx := idx + 2) (rd := .x29) (off := sh)
      (by omega) hpc2 hdec2 ((hr2 .x29).trans ((hr1 .x29 (by decide)).trans hx29))
      (by decide) rfl (by omega)
    obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_addi_nat_ex (idx := idx + 3) (rd := .x30) (off := 0)
      (by omega) hpc3 hdec3 ((hr3 .x31 (by decide)).trans ((hr2 .x31).trans hx31_1)) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx30_4
    have hlog : sh + Nat.log2 (v / 2 ^ sh) = Nat.log2 v := by
      have h1 : 2 ^ Nat.log2 (v / 2 ^ sh) ≤ v / 2 ^ sh := Nat.log2_self_le hq0
      have h2 : v / 2 ^ sh < 2 ^ (Nat.log2 (v / 2 ^ sh) + 1) := Nat.lt_log2_self
      have hlo : 2 ^ (sh + Nat.log2 (v / 2 ^ sh)) ≤ v := by
        rw [Nat.pow_add, Nat.mul_comm]
        exact (Nat.mul_le_mul_right (2 ^ sh) h1).trans (Nat.div_mul_le_self v (2 ^ sh))
      have hhi : v < 2 ^ (sh + Nat.log2 (v / 2 ^ sh) + 1) := by
        have : v / 2 ^ sh < 2 ^ (Nat.log2 (v / 2 ^ sh) + 1) := h2
        have hltm := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ sh)).mp this
        rwa [← Nat.pow_add, show Nat.log2 (v / 2 ^ sh) + 1 + sh = sh + Nat.log2 (v / 2 ^ sh) + 1 by omega] at hltm
      have hle1 : sh + Nat.log2 (v / 2 ^ sh) ≤ Nat.log2 v := (Nat.le_log2 (by omega)).mpr hlo
      have hlt2 : Nat.log2 v < sh + Nat.log2 (v / 2 ^ sh) + 1 := Nat.log2_lt (by omega) |>.mpr hhi
      omega
    have hrun : GuardedRunsLe regions s s4 4 4 :=
      ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide)
    refine ⟨s4, acc + sh, v / 2 ^ sh, hrun, hpc4, hm4.trans (hm3.trans (hm2.trans hm1)),
      hq_pos, hq_lt, by omega, le_rfl, (hr4 .x29 (by decide)).trans hx29_3, hx30_4,
      fun r h29 h30 h31 => (hr4 r h30).trans ((hr3 r h29).trans ((hr2 r).trans (hr1 r h31)))⟩

private theorem run_ce_msb {regions : MemoryRegions} {s : State} {w : Nat}
    (hw0 : 0 < w) (hw64 : w < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3565))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 w) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 25 25 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 3590) ∧
      sf.mem = s.mem ∧
      sf.getReg .x29 = BitVec.ofNat 64 (Nat.log2 w) ∧
      (∀ r, r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_li_nat_ex (idx := 3565) (rd := .x29) (rd_nat := 0)
    (by decide) hpc dec_3565 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_addi_nat_ex (idx := 3566) (rd := .x30) (off := 0)
    (by decide) hpc1 dec_3566 ((hr1 .x7 (by decide)).trans hx7) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx30_2
  obtain ⟨s3, a1, v1, r3, hpc3, hm3, hv1_0, hv1_lt, hlog1, ha1, hx29_3, hx30_3, hr3⟩ :=
    ce_msb_stage (idx := 3567) (sh := 32) (acc := 0) (v := w) (by decide) (by decide) (by decide) (by decide)
      hw0 hw64 hpc2 dec_3567 dec_3568 dec_3569 dec_3570 ((hr2 .x29 (by decide)).trans hx29_1) hx30_2
  obtain ⟨s4, a2, v2, r4, hpc4, hm4, hv2_0, hv2_lt, hlog2, ha2, hx29_4, hx30_4, hr4⟩ :=
    ce_msb_stage (idx := 3571) (sh := 16) (acc := a1) (v := v1) (by decide) (by decide) (by decide) (by omega)
      hv1_0 hv1_lt hpc3 dec_3571 dec_3572 dec_3573 dec_3574 hx29_3 hx30_3
  obtain ⟨s5, a3, v3, r5, hpc5, hm5, hv3_0, hv3_lt, hlog3, ha3, hx29_5, hx30_5, hr5⟩ :=
    ce_msb_stage (idx := 3575) (sh := 8) (acc := a2) (v := v2) (by decide) (by decide) (by decide) (by omega)
      hv2_0 hv2_lt hpc4 dec_3575 dec_3576 dec_3577 dec_3578 hx29_4 hx30_4
  obtain ⟨s6, a4, v4, r6, hpc6, hm6, hv4_0, hv4_lt, hlog4, ha4, hx29_6, hx30_6, hr6⟩ :=
    ce_msb_stage (idx := 3579) (sh := 4) (acc := a3) (v := v3) (by decide) (by decide) (by decide) (by omega)
      hv3_0 hv3_lt hpc5 dec_3579 dec_3580 dec_3581 dec_3582 hx29_5 hx30_5
  obtain ⟨s7, a5, v5, r7, hpc7, hm7, hv5_0, hv5_lt, hlog5, ha5, hx29_7, hx30_7, hr7⟩ :=
    ce_msb_stage (idx := 3583) (sh := 2) (acc := a4) (v := v4) (by decide) (by decide) (by decide) (by omega)
      hv4_0 hv4_lt hpc6 dec_3583 dec_3584 dec_3585 dec_3586 hx29_6 hx30_6
  -- Final stage (sh = 1): PC 3587..3589 -> 3590 (v5 ∈ {1, 2, 3})
  obtain ⟨s8, r8, hpc8, hm8, hx31_8, hr8⟩ := step_srli_nat_ex (idx := 3587) (a := v5) (sh := 1)
    (by decide) hpc7 dec_3587 hx30_7 (by decide) (by decide) (by omega) (by decide)
  have hkeep7 : ∀ r, r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s7.getReg r = s.getReg r := fun r h29 h30 h31 =>
    (hr7 r h29 h30 h31).trans ((hr6 r h29 h30 h31).trans ((hr5 r h29 h30 h31).trans
      ((hr4 r h29 h30 h31).trans ((hr3 r h29 h30 h31).trans ((hr2 r h30).trans (hr1 r h29))))))
  have hr_pre : GuardedRunsLe regions s s8 23 23 :=
    ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo r4).thenDo
      r5).thenDo r6).thenDo r7).thenDo (GuardedRunsLe.of_exact r8)).mono (by decide) (by decide)
  have hm8s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  by_cases hv5_1 : v5 = 1
  · have hq0 : v5 / 2 ^ 1 = 0 := by omega
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_beq_ex (idx := 3588) (target := 3590) (by decide) hpc8 dec_3588
      (Or.inl ⟨by rw [hx31_8, hq0, getReg_x0],
        pc_branch_fwd (idx := 3588) (off := 8) (target := 3590) (by decide) (by decide)⟩)
    have hlogv5 : Nat.log2 v5 = 0 := by rw [hv5_1]; decide
    refine ⟨s9, (hr_pre.thenDo (GuardedRunsLe.of_exact r9)).mono (by decide) (by decide),
      hpc9, hm9.trans hm8s, ?_, fun r h29 h30 h31 => (hr9 r).trans ((hr8 r h31).trans (hkeep7 r h29 h30 h31))⟩
    rw [hr9 .x29, hr8 .x29 (by decide), hx29_7]; congr 1; omega
  · have hq1 : v5 / 2 ^ 1 = 1 := by omega
    have hlogv5 : Nat.log2 v5 = 1 := by
      have : v5 = 2 ∨ v5 = 3 := by omega
      rcases this with rfl | rfl <;> decide
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_beq_ex (idx := 3588) (target := 3589) (by decide) hpc8 dec_3588
      (Or.inr ⟨by rw [hx31_8, hq1, getReg_x0]; decide, rfl⟩)
    obtain ⟨s10, r10, hpc10, hm10, hx29_10, hr10⟩ := step_addi_nat_ex (idx := 3589) (rd := .x29) (off := 1)
      (by decide) hpc9 dec_3589 ((hr9 .x29).trans ((hr8 .x29 (by decide)).trans hx29_7))
      (by decide) (by decide) (by decide)
    refine ⟨s10, ((hr_pre.thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono (by decide) (by decide),
      hpc10, hm10.trans (hm9.trans hm8s), ?_,
      fun r h29 h30 h31 => (hr10 r h29).trans ((hr9 r).trans ((hr8 r h31).trans (hkeep7 r h29 h30 h31)))⟩
    rw [hx29_10]; congr 1; omega

private theorem nat_mul_pow2_or_eq_add (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp
  | succ k ih =>
    have hb2 : b / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.pow_succ] at hb; omega
    have hdiv : ((a * 2 ^ (k + 1)) ||| b) / 2 = (a * 2 ^ k) ||| (b / 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, ← Nat.testBit_div_two, ← Nat.testBit_div_two]
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    have hmod : ((a * 2 ^ (k + 1)) ||| b) % 2 = b % 2 := by
      have h0 : ((a * 2 ^ (k + 1)) ||| b).testBit 0 = b.testBit 0 := by
        rw [Nat.testBit_or, Nat.pow_succ, ← Nat.mul_assoc, Nat.testBit_zero, Nat.mul_mod_left]
        simp [Nat.testBit_zero]
      simp only [Nat.testBit_zero] at h0
      have h1 : ((a * 2 ^ (k + 1)) ||| b) % 2 < 2 := Nat.mod_lt _ (by decide)
      have h2 : b % 2 < 2 := Nat.mod_lt _ (by decide)
      cases h1' : ((a * 2 ^ (k + 1)) ||| b) % 2 <;> cases h2' : b % 2 <;> simp_all <;> omega
    have hrecon := (Nat.div_add_mod ((a * 2 ^ (k + 1)) ||| b) 2).symm
    rw [hdiv, hmod, ih (b / 2) hb2] at hrecon
    have hbm := Nat.div_add_mod b 2
    rw [hrecon, Nat.pow_succ]; linarith

private theorem log2_eq_of_top_two {v w wlo low k b : Nat}
    (hk1 : 1 ≤ k) (hb : b < 64) (hw_lo : 2 ^ b ≤ w) (hw_hi : w < 2 ^ (b + 1))
    (hwlo : wlo < 2 ^ 64) (hlow : low < 2 ^ (64 * (k - 1)))
    (hv : v = w * 2 ^ (64 * k) + wlo * 2 ^ (64 * (k - 1)) + low) :
    Nat.log2 v = 64 * k + b ∧
    (if 10 ≤ b then (w / 2 ^ (b - 10)) % 1024
     else ((w * 2 ^ (10 - b)) ||| (wlo / 2 ^ (54 + b))) % 1024) =
    (v / 2 ^ (64 * k + b - 10)) % 1024 := by
  have hrem_lt : wlo * 2 ^ (64 * (k - 1)) + low < 2 ^ (64 * k) := by
    have h1 : wlo * 2 ^ (64 * (k - 1)) + low < (wlo + 1) * 2 ^ (64 * (k - 1)) := by nlinarith
    have h2 : (wlo + 1) * 2 ^ (64 * (k - 1)) ≤ 2 ^ 64 * 2 ^ (64 * (k - 1)) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 ^ 64 * 2 ^ (64 * (k - 1)) = 2 ^ (64 * k) := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hv_lo : 2 ^ (64 * k + b) ≤ v := by
    rw [hv, Nat.pow_add, Nat.mul_comm]
    have := Nat.mul_le_mul_right (2 ^ (64 * k)) hw_lo
    omega
  have hv_hi : v < 2 ^ (64 * k + b + 1) := by
    have h1 : w + 1 ≤ 2 ^ (b + 1) := by omega
    have h2 : (w + 1) * 2 ^ (64 * k) ≤ 2 ^ (b + 1) * 2 ^ (64 * k) := Nat.mul_le_mul_right _ h1
    have h3 : 2 ^ (b + 1) * 2 ^ (64 * k) = 2 ^ (64 * k + b + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hv]; nlinarith
  have hv0 : v ≠ 0 := by
    have : 0 < 2 ^ (64 * k + b) := by positivity
    omega
  have hlog : Nat.log2 v = 64 * k + b := by
    have h1 : 64 * k + b ≤ Nat.log2 v := (Nat.le_log2 hv0).mpr hv_lo
    have h2 : Nat.log2 v < 64 * k + b + 1 := (Nat.log2_lt hv0).mpr hv_hi
    omega
  refine ⟨hlog, ?_⟩
  by_cases hb10 : 10 ≤ b
  · rw [if_pos hb10]
    have hexp : 64 * k + b - 10 = 64 * k + (b - 10) := by omega
    rw [hexp, hv, show w * 2 ^ (64 * k) + wlo * 2 ^ (64 * (k - 1)) + low =
        (wlo * 2 ^ (64 * (k - 1)) + low) + w * 2 ^ (64 * k) by omega]
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (64 * k))]
    rw [Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  · rw [if_neg hb10]
    have hexp : 64 * k + b - 10 = 64 * (k - 1) + (54 + b) := by omega
    have h64k : 64 * k = 64 * (k - 1) + 64 := by omega
    have hq_lo : wlo / 2 ^ (54 + b) < 2 ^ (10 - b) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 10 - b + (54 + b) = 64 by omega]
      exact hwlo
    have hor_eq : (w * 2 ^ (10 - b)) ||| (wlo / 2 ^ (54 + b)) = w * 2 ^ (10 - b) + wlo / 2 ^ (54 + b) :=
      nat_mul_pow2_or_eq_add w (wlo / 2 ^ (54 + b)) (10 - b) hq_lo
    have hstep1 : (w * 2 ^ (64 * k) + wlo * 2 ^ (64 * (k - 1)) + low) / 2 ^ (64 * (k - 1)) =
        w * 2 ^ 64 + wlo := by
      have hre : w * 2 ^ (64 * k) + wlo * 2 ^ (64 * (k - 1)) + low =
          low + (w * 2 ^ 64 + wlo) * 2 ^ (64 * (k - 1)) := by
        rw [h64k, Nat.pow_add]; ring
      rw [hre, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
    rw [hor_eq]
    conv_rhs => rw [hexp, hv, Nat.pow_add, ← Nat.div_div_eq_div_mul, hstep1]
    have h64_split : (2 : Nat) ^ 64 = 2 ^ (10 - b) * 2 ^ (54 + b) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h64_split, show w * (2 ^ (10 - b) * 2 ^ (54 + b)) + wlo = wlo + (w * 2 ^ (10 - b)) * 2 ^ (54 + b) by ring]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]

private theorem run_ce_log10 {regions : MemoryRegions} {s : State} {v w wlo low k acc : Nat}
    (hk1 : 1 ≤ k) (hkL : k < FP_ENUM_L_W) (hw0 : 0 < w) (hw64 : w < 2 ^ 64)
    (hwlo64 : wlo < 2 ^ 64) (hlow : low < 2 ^ (64 * (k - 1)))
    (hv : v = w * 2 ^ (64 * k) + wlo * 2 ^ (64 * (k - 1)) + low)
    (hacc : acc < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3590))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 k)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 w)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 acc)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 wlo)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (Nat.log2 w)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 34 34 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 3617) ∧
      sf.mem = s.mem ∧
      sf.getReg .x17 = BitVec.ofNat 64 (acc + ceLog10 v) ∧
      (∀ r, r ≠ .x7 → r ≠ .x17 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  set b := Nat.log2 w with hb_def
  have hb64 : b < 64 := (Nat.log2_lt (by omega)).mpr hw64
  have hw_lo : 2 ^ b ≤ w := Nat.log2_self_le (by omega)
  have hw_hi : w < 2 ^ (b + 1) := Nat.lt_log2_self
  obtain ⟨hlogv, hf_eq⟩ := log2_eq_of_top_two hk1 hb64 hw_lo hw_hi hwlo64 hlow hv
  set f := (v / 2 ^ (Nat.log2 v - 10)) % 1024 with hf_def
  have hf1024 : f < 1024 := Nat.mod_lt _ (by decide)
  -- PC 3590 -> JAL 3754 -> 3754..3765 -> 3766: compute x7 = f
  obtain ⟨s0, r0, hpc0, hm0, hr0⟩ := step_j_ex (idx := 3590) (target := 3754) (by decide) hpc dec_3590
    (pc_jal_fwd (idx := 3590) (off := 656) (target := 3754) (by decide) (by decide))
  obtain ⟨s1, r1, hpc1, hm1, hx30_1, hr1⟩ := step_li_nat_ex (idx := 3754) (rd := .x30) (rd_nat := 10)
    (by decide) hpc0 dec_3754 (by decide) (by decide) (by decide)
  have hbranch : ∃ sb : State, GuardedRunsLe regions s1 sb 10 10 ∧
      sb.pc = BitVec.ofNat 64 (4096 + 4 * 3766) ∧ sb.mem = s1.mem ∧
      sb.getReg .x7 = BitVec.ofNat 64 f ∧
      sb.getReg .x5 = BitVec.ofNat 64 k ∧
      sb.getReg .x17 = BitVec.ofNat 64 acc ∧
      sb.getReg .x29 = BitVec.ofNat 64 b ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → sb.getReg r = s1.getReg r) := by
    by_cases hb10 : 10 ≤ b
    · have hf_val : f = (w / 2 ^ (b - 10)) % 1024 := by rw [hf_def, hlogv, ← hf_eq, if_pos hb10]
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_blt_ex (idx := 3755) (target := 3756) (by decide) hpc1 dec_3755
        (Or.inr ⟨by rw [hr1 .x29 (by decide), hr0 .x29, hx29, hx30_1, bv64_slt_ofNat (by omega) (by decide)]
                    exact Bool.eq_false_iff.mp (decide_eq_false (by omega)), rfl⟩)
      obtain ⟨s3, r3, hpc3, hm3, hx31_3, hr3⟩ := step_sub_nat_ex (idx := 3756) (by decide) hpc2 dec_3756
        ((hr2 .x29).trans ((hr1 .x29 (by decide)).trans ((hr0 .x29).trans hx29))) ((hr2 .x30).trans hx30_1) hb10 (by omega) (by decide)
      obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_srl_nat_ex (idx := 3757) (by decide) hpc3 dec_3757
        ((hr3 .x7 (by decide)).trans ((hr2 .x7).trans ((hr1 .x7 (by decide)).trans ((hr0 .x7).trans hx7)))) hx31_3 hw64 (by omega) (by decide)
      obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_andi_nat_ex (idx := 3758) (mask := 1023)
        (by decide) hpc4 dec_3758 hx7_4 (by decide) (by decide) (by decide)
      rw [bv64_and_1023, ← hf_val] at hx7_5
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (idx := 3759) (target := 3766) (by decide) hpc5 dec_3759
        (pc_jal_fwd (idx := 3759) (off := 28) (target := 3766) (by decide) (by decide))
      have hk_r : ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → s6.getReg r = s1.getReg r := fun r h7 _ _ h31 =>
        (hr6 r).trans ((hr5 r h7).trans ((hr4 r h7).trans ((hr3 r h31).trans (hr2 r))))
      exact ⟨s6, (((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
          (GuardedRunsLe.of_exact r6)).mono (by decide) (by decide),
        hpc6, hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))),
        (hr6 .x7).trans hx7_5,
        (hk_r .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hr1 .x5 (by decide)).trans ((hr0 .x5).trans hx5)),
        (hk_r .x17 (by decide) (by decide) (by decide) (by decide)).trans ((hr1 .x17 (by decide)).trans ((hr0 .x17).trans hx17)),
        (hk_r .x29 (by decide) (by decide) (by decide) (by decide)).trans ((hr1 .x29 (by decide)).trans ((hr0 .x29).trans hx29)),
        hk_r⟩
    · have hf_val : f = ((w * 2 ^ (10 - b)) ||| (wlo / 2 ^ (54 + b))) % 1024 := by
        rw [hf_def, hlogv, ← hf_eq, if_neg hb10]
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_blt_ex (idx := 3755) (target := 3760) (by decide) hpc1 dec_3755
        (Or.inl ⟨by rw [hr1 .x29 (by decide), hr0 .x29, hx29, hx30_1, bv64_slt_ofNat (by omega) (by decide)]; exact decide_eq_true (by omega),
          pc_branch_fwd (idx := 3755) (off := 20) (target := 3760) (by decide) (by decide)⟩)
      obtain ⟨s3, r3, hpc3, hm3, hx31_3, hr3⟩ := step_sub_nat_ex (idx := 3760) (by decide) hpc2 dec_3760
        ((hr2 .x30).trans hx30_1) ((hr2 .x29).trans ((hr1 .x29 (by decide)).trans ((hr0 .x29).trans hx29))) (by omega) (by decide) (by decide)
      obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_sll_nat_ex (idx := 3761) (by decide) hpc3 dec_3761
        ((hr3 .x7 (by decide)).trans ((hr2 .x7).trans ((hr1 .x7 (by decide)).trans ((hr0 .x7).trans hx7)))) hx31_3 (by omega) (by decide)
      obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_addi_nat_ex (idx := 3762) (rd := .x30) (off := 54)
        (by decide) hpc4 dec_3762 ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans ((hr2 .x29).trans ((hr1 .x29 (by decide)).trans ((hr0 .x29).trans hx29)))))
        (by decide) (by decide) (by decide)
      rw [show b + 54 = 54 + b by omega] at hx30_5
      obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_srl_nat_ex (idx := 3763) (by decide) hpc5 dec_3763
        ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28).trans ((hr1 .x28 (by decide)).trans ((hr0 .x28).trans hx28))))))
        hx30_5 hwlo64 (by omega) (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_or_bv_ex (idx := 3764) (by decide) hpc6 dec_3764
        ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans hx7_4)) hx28_6 (by decide)
      have hx7_7n : s7.getReg .x7 = BitVec.ofNat 64 ((w * 2 ^ (10 - b)) ||| (wlo / 2 ^ (54 + b))) := by
        rw [hx7_7]; apply BitVec.eq_of_toNat_eq
        have hw_sll_lt : w * 2 ^ (10 - b) < 2 ^ 64 := by
          have : w * 2 ^ (10 - b) < 2 ^ (b + 1) * 2 ^ (10 - b) := Nat.mul_lt_mul_of_pos_right hw_hi (by positivity)
          rw [← Nat.pow_add, show b + 1 + (10 - b) = 11 by omega] at this
          omega
        have hwlo_srl_lt : wlo / 2 ^ (54 + b) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hwlo64
        simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_sll_lt, Nat.mod_eq_of_lt hwlo_srl_lt]
        have hor_lt : (w * 2 ^ (10 - b)) ||| (wlo / 2 ^ (54 + b)) < 2 ^ 64 :=
          Nat.or_lt_two_pow hw_sll_lt hwlo_srl_lt
        rw [Nat.mod_eq_of_lt hor_lt]
      obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_andi_nat_ex (idx := 3765) (mask := 1023)
        (by decide) hpc7 dec_3765 hx7_7n (by decide) (by decide) (by decide)
      rw [bv64_and_1023, ← hf_val] at hx7_8
      have hk_r : ∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → s8.getReg r = s1.getReg r := fun r h7 h28 h30 h31 =>
        (hr8 r h7).trans ((hr7 r h7).trans ((hr6 r h28).trans ((hr5 r h30).trans ((hr4 r h7).trans ((hr3 r h31).trans (hr2 r))))))
      exact ⟨s8, (((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
          (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
          (GuardedRunsLe.of_exact r8)).mono (by decide) (by decide),
        hpc8, hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))),
        hx7_8,
        (hk_r .x5 (by decide) (by decide) (by decide) (by decide)).trans ((hr1 .x5 (by decide)).trans ((hr0 .x5).trans hx5)),
        (hk_r .x17 (by decide) (by decide) (by decide) (by decide)).trans ((hr1 .x17 (by decide)).trans ((hr0 .x17).trans hx17)),
        (hk_r .x29 (by decide) (by decide) (by decide) (by decide)).trans ((hr1 .x29 (by decide)).trans ((hr0 .x29).trans hx29)),
        hk_r⟩
  obtain ⟨sb, rb, hpcb, hmb, hx7b, hx5b, hx17b, hx29b, hrb⟩ := hbranch
  -- PC 3766..3783 -> JAL 3616 -> 3616 -> 3617: compute ceLog10 v and add into x17
  have hLW : FP_ENUM_L_W = 8 := rfl
  obtain ⟨c1, rc1, hpcc1, hmc1, hx30_c1, hrc1⟩ := step_slli_nat_ex (idx := 3766) (sh := 6) (by decide) hpcb dec_3766
    hx5b (by decide) (by decide) (by omega) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx30_c2, hrc2⟩ := step_add_nat_ex (idx := 3767) (by decide) hpcc1 dec_3767
    hx30_c1 ((hrc1 .x29 (by decide)).trans hx29b) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx7_c3, hrc3⟩ := step_addi_nat_ex (idx := 3768) (rd := .x7) (off := 1)
    (by decide) hpcc2 dec_3768 ((hrc2 .x7 (by decide)).trans ((hrc1 .x7 (by decide)).trans hx7b))
    (by decide) (by decide) (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx28_c4, hrc4⟩ := step_li_nat_ex (idx := 3769) (rd := .x28) (rd_nat := 1024)
    (by decide) hpcc3 dec_3769 (by decide) (by decide) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx28_c5, hrc5⟩ := step_sub_nat_ex (idx := 3770) (by decide) hpcc4 dec_3770
    hx28_c4 ((hrc4 .x7 (by decide)).trans hx7_c3) (by omega) (by decide) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx28_c6, hrc6⟩ := step_mul_nat_ex (idx := 3771) (by decide) hpcc5 dec_3771
    ((hrc5 .x7 (by decide)).trans ((hrc4 .x7 (by decide)).trans hx7_c3)) hx28_c5 (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx29_c7, hrc7⟩ := step_li_nat_ex (idx := 3772) (rd := .x29) (rd_nat := 863)
    (by decide) hpcc6 dec_3772 (by decide) (by decide) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx29_c8, hrc8⟩ := step_slli_nat_ex (idx := 3773) (sh := 4)
    (by decide) hpcc7 dec_3773 hx29_c7 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx31_c9, hrc9⟩ := step_li_nat_ex (idx := 3774) (rd := .x31) (rd_nat := 5)
    (by decide) hpcc8 dec_3774 (by decide) (by decide) (by decide)
  have hx7_c9 : c9.getReg .x7 = BitVec.ofNat 64 (f + 1) := by
    rw [hrc9 .x7 (by decide), hrc8 .x7 (by decide), hrc7 .x7 (by decide), hrc6 .x7 (by decide),
        hrc5 .x7 (by decide), hrc4 .x7 (by decide), hx7_c3]
  obtain ⟨c10, rc10, hpcc10, hmc10, hx31_c10, hrc10⟩ := step_mul_nat_ex (idx := 3775) (by decide) hpcc9 dec_3775
    hx7_c9 hx31_c9 (by decide)
  obtain ⟨c11, rc11, hpcc11, hmc11, hx29_c11, hrc11⟩ := step_sub_nat_ex (idx := 3776) (by decide) hpcc10 dec_3776
    ((hrc10 .x29 (by decide)).trans ((hrc9 .x29 (by decide)).trans hx29_c8)) hx31_c10 (by omega) (by decide) (by decide)
  obtain ⟨c12, rc12, hpcc12, hmc12, hx28_c12, hrc12⟩ := step_mul_nat_ex (idx := 3777) (by decide) hpcc11 dec_3777
    ((hrc11 .x28 (by decide)).trans ((hrc10 .x28 (by decide)).trans ((hrc9 .x28 (by decide)).trans
      ((hrc8 .x28 (by decide)).trans ((hrc7 .x28 (by decide)).trans hx28_c6))))) hx29_c11 (by decide)
  have hprod_lt : (f + 1) * (1024 - (f + 1)) * (863 * 2 ^ 4 - (f + 1) * 5) < 2 ^ 64 := by
    have h1 : (f + 1) * (1024 - (f + 1)) ≤ 1024 * 1024 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 863 * 2 ^ 4 - (f + 1) * 5 ≤ 13808 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    omega
  obtain ⟨c13, rc13, hpcc13, hmc13, hx28_c13, hrc13⟩ := step_srli_nat_ex (idx := 3778) (sh := 25)
    (by decide) hpcc12 dec_3778 hx28_c12 (by decide) (by decide) hprod_lt (by decide)
  obtain ⟨c14, rc14, hpcc14, hmc14, hx28_c14, hrc14⟩ := step_addi_nat_ex (idx := 3779) (rd := .x28) (off := 2)
    (by decide) hpcc13 dec_3779 hx28_c13 (by decide) (by decide) (by decide)
  have hx30_c14 : c14.getReg .x30 = BitVec.ofNat 64 (k * 64 + b) := by
    rw [hrc14 .x30 (by decide), hrc13 .x30 (by decide), hrc12 .x30 (by decide), hrc11 .x30 (by decide),
        hrc10 .x30 (by decide), hrc9 .x30 (by decide), hrc8 .x30 (by decide), hrc7 .x30 (by decide),
        hrc6 .x30 (by decide), hrc5 .x30 (by decide), hrc4 .x30 (by decide), hrc3 .x30 (by decide), hx30_c2]; rfl
  obtain ⟨c15, rc15, hpcc15, hmc15, hx30_c15, hrc15⟩ := step_slli_nat_ex (idx := 3780) (sh := 10)
    (by decide) hpcc14 dec_3780 hx30_c14 (by decide) (by decide) (by omega) (by decide)
  have hx7_c15 : c15.getReg .x7 = BitVec.ofNat 64 (f + 1) := by
    rw [hrc15 .x7 (by decide), hrc14 .x7 (by decide), hrc13 .x7 (by decide), hrc12 .x7 (by decide),
        hrc11 .x7 (by decide), hrc10 .x7 (by decide), hx7_c9]
  obtain ⟨c16, rc16, hpcc16, hmc16, hx30_c16, hrc16⟩ := step_add_nat_ex (idx := 3781) (by decide) hpcc15 dec_3781
    hx30_c15 hx7_c15 (by decide)
  obtain ⟨c17, rc17, hpcc17, hmc17, hx30_c17, hrc17⟩ := step_add_nat_ex (idx := 3782) (by decide) hpcc16 dec_3782
    hx30_c16 ((hrc16 .x28 (by decide)).trans ((hrc15 .x28 (by decide)).trans hx28_c14)) (by decide)
  obtain ⟨c18, rc18, hpcc18, hmc18, hrc18⟩ := step_j_ex (idx := 3783) (target := 3616) (by decide) hpcc17 dec_3783
    (pc_jal_bwd (idx := 3783) (off := 2096484) (target := 3616) (by decide) (by decide) (by decide) (by decide))
  have hx17_c18 : c18.getReg .x17 = BitVec.ofNat 64 acc := by
    rw [hrc18 .x17, hrc17 .x17 (by decide), hrc16 .x17 (by decide), hrc15 .x17 (by decide),
        hrc14 .x17 (by decide), hrc13 .x17 (by decide), hrc12 .x17 (by decide), hrc11 .x17 (by decide),
        hrc10 .x17 (by decide), hrc9 .x17 (by decide), hrc8 .x17 (by decide), hrc7 .x17 (by decide),
        hrc6 .x17 (by decide), hrc5 .x17 (by decide), hrc4 .x17 (by decide), hrc3 .x17 (by decide),
        hrc2 .x17 (by decide), hrc1 .x17 (by decide), hx17b]
  obtain ⟨c19, rc19, hpcc19, hmc19, hx17_c19, hrc19⟩ := step_add_nat_ex (idx := 3616) (by decide) hpcc18 dec_3616
    hx17_c18 ((hrc18 .x30).trans hx30_c17) (by decide)
  have hce_eq : (k * 64 + b) * 2 ^ 10 + (f + 1) + (((f + 1) * (1024 - (f + 1)) * (863 * 2 ^ 4 - (f + 1) * 5)) / 2 ^ 25 + 2) = ceLog10 v := by
    unfold ceLog10; dsimp only []
    rw [← Nat.log2_eq_log_two, ← hf_def, hlogv]
    have h210 : (2 : Nat) ^ 10 = 1024 := rfl
    have h225 : (2 : Nat) ^ 25 = 33554432 := rfl
    have h863 : 863 * 2 ^ 4 = 13808 := rfl
    have h5u : (f + 1) * 5 = 5 * (f + 1) := by ring
    rw [h210, h225, h863, h5u]; ring
  rw [hce_eq] at hx17_c19
  have hrun_a : GuardedRunsLe regions s c6 19 19 :=
    (((((((((GuardedRunsLe.of_exact r0).thenDo (GuardedRunsLe.of_exact r1)).thenDo rb).thenDo
      (GuardedRunsLe.of_exact rc1)).thenDo (GuardedRunsLe.of_exact rc2)).thenDo
      (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo
      (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).mono (by decide) (by decide)
  have hrun_b : GuardedRunsLe regions c6 c13 9 9 :=
    (((((((GuardedRunsLe.of_exact rc7).thenDo (GuardedRunsLe.of_exact rc8)).thenDo
      (GuardedRunsLe.of_exact rc9)).thenDo (GuardedRunsLe.of_exact rc10)).thenDo
      (GuardedRunsLe.of_exact rc11)).thenDo (GuardedRunsLe.of_exact rc12)).thenDo
      (GuardedRunsLe.of_exact rc13)).mono (by decide) (by decide)
  have hrun_c : GuardedRunsLe regions c13 c19 6 6 :=
    ((((((GuardedRunsLe.of_exact rc14).thenDo (GuardedRunsLe.of_exact rc15)).thenDo
      (GuardedRunsLe.of_exact rc16)).thenDo (GuardedRunsLe.of_exact rc17)).thenDo
      (GuardedRunsLe.of_exact rc18)).thenDo (GuardedRunsLe.of_exact rc19)).mono (by decide) (by decide)
  refine ⟨c19, ((hrun_a.thenDo hrun_b).thenDo hrun_c).mono (by decide) (by decide), hpcc19,
    hmc19.trans (hmc18.trans (hmc17.trans (hmc16.trans (hmc15.trans (hmc14.trans (hmc13.trans
      (hmc12.trans (hmc11.trans (hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans
      (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans (hmb.trans (hm1.trans hm0)))))))))))))))))))),
    hx17_c19, fun r h7 h17 h28 h29 h30 h31 =>
      (hrc19 r h17).trans ((hrc18 r).trans ((hrc17 r h30).trans ((hrc16 r h30).trans ((hrc15 r h30).trans
      ((hrc14 r h28).trans ((hrc13 r h28).trans ((hrc12 r h28).trans ((hrc11 r h29).trans ((hrc10 r h31).trans
      ((hrc9 r h31).trans ((hrc8 r h29).trans ((hrc7 r h29).trans ((hrc6 r h28).trans ((hrc5 r h28).trans
      ((hrc4 r h28).trans ((hrc3 r h7).trans ((hrc2 r h30).trans ((hrc1 r h30).trans
      ((hrb r h7 h28 h30 h31).trans ((hr1 r h30).trans (hr0 r)))))))))))))))))))))⟩

/-! ## Section 4: `run_ce_cand_cmp` (`3617..3656` + `lbl_ce_exp_pwl5` `3784..3827` → `3657`) & `run_ce_loop` (`3555..3658 → 3659`) -/

def ceBestUpdate (best : Nat × Nat) (cM cSh : Nat) : Nat × Nat :=
  if best.1 = 0 then (cM, cSh)
  else if cM * 2 ^ (cSh - 22) < best.1 * 2 ^ (best.2 - 22) then (cM, cSh)
  else best

private theorem ceExp2_10_bounds {r : Nat} (hr : r < 1024) :
    4096 ≤ ceExp2_10 r ∧ ceExp2_10 r ≤ 8198 := by
  unfold ceExp2_10
  have hr2 : r * r ≤ 1023 * 1023 := Nat.mul_le_mul (by omega) (by omega)
  have hprod : r * r * (31968 + 8 * r) ≤ 1023 * 1023 * (31968 + 8 * 1023) := Nat.mul_le_mul hr2 (by omega)
  omega

private theorem ceCandMant_bounds {S m : Nat} (hm2 : 2 ≤ m) (hm160 : m ≤ 160) :
    4956160 ≤ ceCandMant S m ∧ ceCandMant S m ≤ 171256220 := by
  unfold ceCandMant ceGammaNum144
  have ⟨he1, he2⟩ := ceExp2_10_bounds (r := ceCandRem S m) (Nat.mod_lt _ (by decide : 0 < 1024))
  have hgl : 1210 ≤ (if m < 9 then 147 * m + 916 else if m < 19 then 132 * m + 1031
      else if m < 41 then 124 * m + 1181 else if m < 85 then 120 * m + 1357 else 125 * m + 890) := by
    split_ifs <;> omega
  have hgu : (if m < 9 then 147 * m + 916 else if m < 19 then 132 * m + 1031
      else if m < 41 then 124 * m + 1181 else if m < 85 then 120 * m + 1357 else 125 * m + 890) ≤ 20890 := by
    split_ifs <;> omega
  constructor
  · calc 4956160 = 1210 * 4096 := by decide
      _ ≤ _ := Nat.mul_le_mul hgl he1
  · calc _ ≤ 20890 * 8198 := Nat.mul_le_mul hgu he2
      _ = 171256220 := by decide

private theorem step_li_neg10_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (4086 : BitVec 12)))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg .x29 = BitVec.ofInt 64 (-10) ∧ (∀ r, r ≠ .x29 → s'.getReg r = s.getReg r) := by
  have hval : (0#64 : BitVec 64) + signExtend12 (4086 : BitVec 12) = BitVec.ofInt 64 (-10) := by decide
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := .x29)
    (val := BitVec.ofInt 64 (-10)) hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [getReg_x0, hval]) (by decide)
  simpa only [instructionCycles] using h

private theorem run_ce_cmp_branch {regions : MemoryRegions} {s : State}
    {bestM bestSh candM candSh : Nat}
    (hbest_ok : bestM = 0 ∨ (4956160 ≤ bestM ∧ bestM ≤ 171256220 ∧ 22 ≤ bestSh ∧ bestSh < 6016))
    (hcandM_lo : 4956160 ≤ candM) (hcandM_hi : candM ≤ 171256220)
    (hcandSh_lo : 22 ≤ candSh) (hcandSh_hi : candSh < 6016)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3641))
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 bestM)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 bestSh)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 candM)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 candSh) :
    ∃ sf : State, GuardedRunsLe regions s sf 14 14 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 3657) ∧ sf.mem = s.mem ∧
      sf.getReg .x2 = BitVec.ofNat 64 (ceBestUpdate (bestM, bestSh) candM candSh).1 ∧
      sf.getReg .x4 = BitVec.ofNat 64 (ceBestUpdate (bestM, bestSh) candM candSh).2 ∧
      (∀ r, r ≠ .x2 → r ≠ .x4 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → sf.getReg r = s.getReg r) := by
  have do_upd : ∀ {su : State}, su.pc = BitVec.ofNat 64 (4096 + 4 * 3655) → su.mem = s.mem →
      su.getReg .x5 = BitVec.ofNat 64 candM → su.getReg .x6 = BitVec.ofNat 64 candSh →
      (∀ r, r ≠ .x2 → r ≠ .x4 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → su.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRunsLe regions su sf 2 2 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3657) ∧ sf.mem = s.mem ∧
        sf.getReg .x2 = BitVec.ofNat 64 candM ∧ sf.getReg .x4 = BitVec.ofNat 64 candSh ∧
        (∀ r, r ≠ .x2 → r ≠ .x4 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → sf.getReg r = s.getReg r) := by
    intro su hpcu hmu hx5u hx6u hru
    obtain ⟨u1, ru1, hpcu1, hmu1, hx2u1, hru1⟩ := step_addi_nat_ex (idx := 3655) (rd := .x2) (off := 0)
      (by decide) hpcu dec_3655 hx5u (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx2u1
    obtain ⟨u2, ru2, hpcu2, hmu2, hx4u2, hru2⟩ := step_addi_nat_ex (idx := 3656) (rd := .x4) (off := 0)
      (by decide) hpcu1 dec_3656 ((hru1 .x6 (by decide)).trans hx6u) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx4u2
    exact ⟨u2, ((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).mono (by decide) (by decide),
      hpcu2, hmu2.trans (hmu1.trans hmu), (hru2 .x2 (by decide)).trans hx2u1, hx4u2,
      fun r h2 h4 h28 h29 h30 => (hru2 r h4).trans ((hru1 r h2).trans (hru r h2 h4 h28 h29 h30))⟩
  rcases hbest_ok with rfl | ⟨hbM_lo, hbM_hi, hbSh_lo, hbSh_hi⟩
  · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 3641) (target := 3655) (by decide) hpc dec_3641
      (Or.inl ⟨by rw [hx2, getReg_x0],
        pc_branch_fwd (idx := 3641) (off := 56) (target := 3655) (by decide) (by decide)⟩)
    obtain ⟨sf, rf, hpcf, hmf, hx2f, hx4f, hrf⟩ := do_upd hpc1 hm1 ((hr1 .x5).trans hx5) ((hr1 .x6).trans hx6)
      (fun r _ _ _ _ _ => hr1 r)
    exact ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rf).mono (by decide) (by decide),
      hpcf, hmf, by simpa [ceBestUpdate] using hx2f, by simpa [ceBestUpdate] using hx4f, hrf⟩
  · have hbM_ne : bestM ≠ 0 := by omega
    have hx2_ne : s.getReg .x2 ≠ s.getReg .x0 := by
      rw [hx2, getReg_x0]; intro hc
      have htn := congrArg BitVec.toNat hc
      rw [bv64_toNat_eq (by omega)] at htn; simp at htn; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 3641) (target := 3642) (by decide) hpc dec_3641
      (Or.inr ⟨hx2_ne, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_sub_int_ex (idx := 3642) (x := (candSh : Int)) (y := (bestSh : Int))
      (by decide) hpc1 dec_3642
      (by rw [hr1 .x6, hx6]; exact (bv64_ofInt_natCast candSh).symm)
      (by rw [hr1 .x4, hx4]; exact (bv64_ofInt_natCast bestSh).symm) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (idx := 3643) (rd := .x29) (rd_nat := 10)
      (by decide) hpc2 dec_3643 (by decide) (by decide) (by decide)
    have hrun3 : GuardedRunsLe regions s s3 3 3 :=
      (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by decide) (by decide)
    have hm3s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hr3s : ∀ r, r ≠ .x28 → r ≠ .x29 → s3.getReg r = s.getReg r := fun r h28 h29 =>
      (hr3 r h29).trans ((hr2 r h28).trans (hr1 r))
    have hx28_3 : s3.getReg .x28 = BitVec.ofInt 64 ((candSh : Int) - (bestSh : Int)) :=
      (hr3 .x28 (by decide)).trans hx28_2
    have hx29_3i : s3.getReg .x29 = BitVec.ofInt 64 10 := by rw [hx29_3]; rfl
    by_cases hge10 : (10 : Int) ≤ (candSh : Int) - (bestSh : Int)
    · have hnotlt : ¬ (candM * 2 ^ (candSh - 22) < bestM * 2 ^ (bestSh - 22)) := by
        have hpow : 2 ^ 10 * 2 ^ (bestSh - 22) ≤ 2 ^ (candSh - 22) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : 4956160 * 2 ^ 10 * 2 ^ (bestSh - 22) ≤ candM * 2 ^ (candSh - 22) := by
          calc 4956160 * 2 ^ 10 * 2 ^ (bestSh - 22) = 4956160 * (2 ^ 10 * 2 ^ (bestSh - 22)) := by ring
            _ ≤ candM * 2 ^ (candSh - 22) := Nat.mul_le_mul hcandM_lo hpow
        have h2 : bestM * 2 ^ (bestSh - 22) < 4956160 * 2 ^ 10 * 2 ^ (bestSh - 22) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        omega
      have hge10_br : BitVec.slt (s3.getReg .x28) (s3.getReg .x29) ≠ true := by
        rw [hx28_3, hx29_3i, bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega)]
        exact Bool.eq_false_iff.mp (decide_eq_false (by omega))
      obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 3644) (target := 3657) (by decide) hpc3 dec_3644
        (Or.inl ⟨hge10_br,
          pc_branch_fwd (idx := 3644) (off := 52) (target := 3657) (by decide) (by decide)⟩)
      exact ⟨s4, (hrun3.thenDo (GuardedRunsLe.of_exact r4)).mono (by decide) (by decide),
        hpc4, hm4.trans hm3s,
        by simp [ceBestUpdate, hbM_ne, hnotlt, hr4 .x2, hr3s .x2 (by decide) (by decide), hx2],
        by simp [ceBestUpdate, hbM_ne, hnotlt, hr4 .x4, hr3s .x4 (by decide) (by decide), hx4],
        fun r h2 h4 h28 h29 _ => (hr4 r).trans (hr3s r h28 h29)⟩
    · have hlt10_br : BitVec.slt (s3.getReg .x28) (s3.getReg .x29) = true := by
        rw [hx28_3, hx29_3i, bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega)]
        exact decide_eq_true (by omega)
      obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 3644) (target := 3645) (by decide) hpc3 dec_3644
        (Or.inr ⟨hlt10_br, rfl⟩)
      obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_li_neg10_ex (idx := 3645) (by decide) hpc4 dec_3645
      have hrun5 : GuardedRunsLe regions s s5 5 5 :=
        ((hrun3.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by decide) (by decide)
      have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans hm3s)
      have hr5s : ∀ r, r ≠ .x28 → r ≠ .x29 → s5.getReg r = s.getReg r := fun r h28 h29 =>
        (hr5 r h29).trans ((hr4 r).trans (hr3s r h28 h29))
      have hx28_5 : s5.getReg .x28 = BitVec.ofInt 64 ((candSh : Int) - (bestSh : Int)) :=
        (hr5 .x28 (by decide)).trans ((hr4 .x28).trans hx28_3)
      by_cases hlt_n10 : (candSh : Int) - (bestSh : Int) < -10
      · have hlt : candM * 2 ^ (candSh - 22) < bestM * 2 ^ (bestSh - 22) := by
          have hpow : 2 ^ 11 * 2 ^ (candSh - 22) ≤ 2 ^ (bestSh - 22) := by
            rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          have h1 : 4956160 * 2 ^ 11 * 2 ^ (candSh - 22) ≤ bestM * 2 ^ (bestSh - 22) := by
            calc 4956160 * 2 ^ 11 * 2 ^ (candSh - 22) = 4956160 * (2 ^ 11 * 2 ^ (candSh - 22)) := by ring
              _ ≤ bestM * 2 ^ (bestSh - 22) := Nat.mul_le_mul hbM_lo hpow
          have h2 : candM * 2 ^ (candSh - 22) < 4956160 * 2 ^ 11 * 2 ^ (candSh - 22) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          omega
        have hlt_n10_br : BitVec.slt (s5.getReg .x28) (s5.getReg .x29) = true := by
          rw [hx28_5, hx29_5, bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega)]
          exact decide_eq_true hlt_n10
        obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_blt_ex (idx := 3646) (target := 3655) (by decide) hpc5 dec_3646
          (Or.inl ⟨hlt_n10_br,
            pc_branch_fwd (idx := 3646) (off := 36) (target := 3655) (by decide) (by decide)⟩)
        obtain ⟨sf, rf, hpcf, hmf, hx2f, hx4f, hrf⟩ := do_upd hpc6 (hm6.trans hm5s)
          ((hr6 .x5).trans ((hr5s .x5 (by decide) (by decide)).trans hx5))
          ((hr6 .x6).trans ((hr5s .x6 (by decide) (by decide)).trans hx6))
          (fun r _ _ h28 h29 _ => (hr6 r).trans (hr5s r h28 h29))
        exact ⟨sf, ((hrun5.thenDo (GuardedRunsLe.of_exact r6)).thenDo rf).mono (by decide) (by decide),
          hpcf, hmf, by simpa [ceBestUpdate, hbM_ne, hlt] using hx2f,
          by simpa [ceBestUpdate, hbM_ne, hlt] using hx4f, hrf⟩
      · have hge_n10_br : BitVec.slt (s5.getReg .x28) (s5.getReg .x29) ≠ true := by
          rw [hx28_5, hx29_5, bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega)]
          exact Bool.eq_false_iff.mp (decide_eq_false hlt_n10)
        obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_blt_ex (idx := 3646) (target := 3647) (by decide) hpc5 dec_3646
          (Or.inr ⟨hge_n10_br, rfl⟩)
        have hrun6 : GuardedRunsLe regions s s6 6 6 :=
          (hrun5.thenDo (GuardedRunsLe.of_exact r6)).mono (by decide) (by decide)
        have hm6s : s6.mem = s.mem := hm6.trans hm5s
        have hr6s : ∀ r, r ≠ .x28 → r ≠ .x29 → s6.getReg r = s.getReg r := fun r h28 h29 =>
          (hr6 r).trans (hr5s r h28 h29)
        have hx28_6 : s6.getReg .x28 = BitVec.ofInt 64 ((candSh : Int) - (bestSh : Int)) :=
          (hr6 .x28).trans hx28_5
        by_cases hneg : (candSh : Int) - (bestSh : Int) < 0
        · set d : Nat := bestSh - candSh
          have hd_eq : -((candSh : Int) - (bestSh : Int)) = (d : Int) := by omega
          have hcmp_iff : candM * 2 ^ (candSh - 22) < bestM * 2 ^ (bestSh - 22) ↔ candM < bestM * 2 ^ d := by
            have hpow : 2 ^ (bestSh - 22) = 2 ^ d * 2 ^ (candSh - 22) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow, ← Nat.mul_assoc]
            exact Nat.mul_lt_mul_right (by positivity)
          have hneg_br : BitVec.slt (s6.getReg .x28) (s6.getReg .x0) = true := by
            rw [hx28_6, getReg_x0, show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
              bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega)]
            exact decide_eq_true hneg
          obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_blt_ex (idx := 3647) (target := 3651) (by decide) hpc6 dec_3647
            (Or.inl ⟨hneg_br,
              pc_branch_fwd (idx := 3647) (off := 16) (target := 3651) (by decide) (by decide)⟩)
          obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_neg_int_ex (idx := 3651) (by decide) hpc7 dec_3651
            ((hr7 .x28).trans hx28_6) (by decide)
          have hx28_8n : s8.getReg .x28 = BitVec.ofNat 64 d := by rw [hx28_8, hd_eq, bv64_ofInt_natCast]
          obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_sll_nat_ex (idx := 3652) (by decide) hpc8 dec_3652
            ((hr8 .x2 (by decide)).trans ((hr7 .x2).trans ((hr6s .x2 (by decide) (by decide)).trans hx2)))
            hx28_8n (by omega) (by decide)
          have hrun9 : GuardedRunsLe regions s s9 9 9 :=
            (((hrun6.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
              (GuardedRunsLe.of_exact r9)).mono (by decide) (by decide)
          have hm9s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans hm6s))
          have hr9s : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → s9.getReg r = s.getReg r := fun r h28 h29 h30 =>
            (hr9 r h30).trans ((hr8 r h28).trans ((hr7 r).trans (hr6s r h28 h29)))
          have hsh_lt : bestM * 2 ^ d < 2 ^ 64 := by
            have : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
            nlinarith
          by_cases hlt : candM < bestM * 2 ^ d
          · have hlt_br : BitVec.ult (s9.getReg .x5) (s9.getReg .x30) = true := by
              rw [hr9s .x5 (by decide) (by decide) (by decide), hx5, hx30_9,
                bv64_ult_ofNat (by omega) hsh_lt]; exact decide_eq_true hlt
            obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_bltu_ex (idx := 3653) (target := 3655) (by decide) hpc9 dec_3653
              (Or.inl ⟨hlt_br,
                pc_branch_fwd (idx := 3653) (off := 8) (target := 3655) (by decide) (by decide)⟩)
            obtain ⟨sf, rf, hpcf, hmf, hx2f, hx4f, hrf⟩ := do_upd hpc10 (hm10.trans hm9s)
              ((hr10 .x5).trans ((hr9s .x5 (by decide) (by decide) (by decide)).trans hx5))
              ((hr10 .x6).trans ((hr9s .x6 (by decide) (by decide) (by decide)).trans hx6))
              (fun r _ _ h28 h29 h30 => (hr10 r).trans (hr9s r h28 h29 h30))
            have hlt' := hcmp_iff.mpr hlt
            exact ⟨sf, ((hrun9.thenDo (GuardedRunsLe.of_exact r10)).thenDo rf).mono (by decide) (by decide),
              hpcf, hmf, by simpa [ceBestUpdate, hbM_ne, hlt'] using hx2f,
              by simpa [ceBestUpdate, hbM_ne, hlt'] using hx4f, hrf⟩
          · have hge_br : BitVec.ult (s9.getReg .x5) (s9.getReg .x30) = false := by
              rw [hr9s .x5 (by decide) (by decide) (by decide), hx5, hx30_9,
                bv64_ult_ofNat (by omega) hsh_lt]; exact decide_eq_false hlt
            obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_bltu_ex (idx := 3653) (target := 3654) (by decide) hpc9 dec_3653
              (Or.inr ⟨hge_br, rfl⟩)
            obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (idx := 3654) (target := 3657) (by decide) hpc10 dec_3654
              (pc_jal_fwd (idx := 3654) (off := 12) (target := 3657) (by decide) (by decide))
            have hnotlt' : ¬ (candM * 2 ^ (candSh - 22) < bestM * 2 ^ (bestSh - 22)) := fun h => hlt (hcmp_iff.mp h)
            exact ⟨s11, ((hrun9.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).mono (by decide) (by decide),
              hpc11, hm11.trans (hm10.trans hm9s),
              by simp [ceBestUpdate, hbM_ne, hnotlt', hr11 .x2, hr10 .x2, hr9s .x2 (by decide) (by decide) (by decide), hx2],
              by simp [ceBestUpdate, hbM_ne, hnotlt', hr11 .x4, hr10 .x4, hr9s .x4 (by decide) (by decide) (by decide), hx4],
              fun r _ _ h28 h29 h30 => (hr11 r).trans ((hr10 r).trans (hr9s r h28 h29 h30))⟩
        · set d : Nat := candSh - bestSh
          have hd_eq : (candSh : Int) - (bestSh : Int) = (d : Int) := by omega
          have hcmp_iff : candM * 2 ^ (candSh - 22) < bestM * 2 ^ (bestSh - 22) ↔ candM * 2 ^ d < bestM := by
            have hpow : 2 ^ (candSh - 22) = 2 ^ d * 2 ^ (bestSh - 22) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow, ← Nat.mul_assoc]
            exact Nat.mul_lt_mul_right (by positivity)
          have hnonneg_br : BitVec.slt (s6.getReg .x28) (s6.getReg .x0) ≠ true := by
            rw [hx28_6, getReg_x0, show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
              bv64_slt_ofInt (by omega) (by omega) (by omega) (by omega)]
            exact Bool.eq_false_iff.mp (decide_eq_false hneg)
          obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_blt_ex (idx := 3647) (target := 3648) (by decide) hpc6 dec_3647
            (Or.inr ⟨hnonneg_br, rfl⟩)
          have hx28_7n : s7.getReg .x28 = BitVec.ofNat 64 d := by rw [hr7 .x28, hx28_6, hd_eq, bv64_ofInt_natCast]
          obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_sll_nat_ex (idx := 3648) (by decide) hpc7 dec_3648
            ((hr7 .x5).trans ((hr6s .x5 (by decide) (by decide)).trans hx5)) hx28_7n (by omega) (by decide)
          have hrun8 : GuardedRunsLe regions s s8 8 8 :=
            ((hrun6.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono (by decide) (by decide)
          have hm8s : s8.mem = s.mem := hm8.trans (hm7.trans hm6s)
          have hr8s : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → s8.getReg r = s.getReg r := fun r h28 h29 h30 =>
            (hr8 r h30).trans ((hr7 r).trans (hr6s r h28 h29))
          have hsh_lt : candM * 2 ^ d < 2 ^ 64 := by
            have : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
            nlinarith
          by_cases hlt : candM * 2 ^ d < bestM
          · have hlt_br : BitVec.ult (s8.getReg .x30) (s8.getReg .x2) = true := by
              rw [hx30_8, hr8s .x2 (by decide) (by decide) (by decide), hx2,
                bv64_ult_ofNat hsh_lt (by omega)]; exact decide_eq_true hlt
            obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bltu_ex (idx := 3649) (target := 3655) (by decide) hpc8 dec_3649
              (Or.inl ⟨hlt_br,
                pc_branch_fwd (idx := 3649) (off := 24) (target := 3655) (by decide) (by decide)⟩)
            obtain ⟨sf, rf, hpcf, hmf, hx2f, hx4f, hrf⟩ := do_upd hpc9 (hm9.trans hm8s)
              ((hr9 .x5).trans ((hr8s .x5 (by decide) (by decide) (by decide)).trans hx5))
              ((hr9 .x6).trans ((hr8s .x6 (by decide) (by decide) (by decide)).trans hx6))
              (fun r _ _ h28 h29 h30 => (hr9 r).trans (hr8s r h28 h29 h30))
            have hlt' := hcmp_iff.mpr hlt
            exact ⟨sf, ((hrun8.thenDo (GuardedRunsLe.of_exact r9)).thenDo rf).mono (by decide) (by decide),
              hpcf, hmf, by simpa [ceBestUpdate, hbM_ne, hlt'] using hx2f,
              by simpa [ceBestUpdate, hbM_ne, hlt'] using hx4f, hrf⟩
          · have hge_br : BitVec.ult (s8.getReg .x30) (s8.getReg .x2) = false := by
              rw [hx30_8, hr8s .x2 (by decide) (by decide) (by decide), hx2,
                bv64_ult_ofNat hsh_lt (by omega)]; exact decide_eq_false hlt
            obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bltu_ex (idx := 3649) (target := 3650) (by decide) hpc8 dec_3649
              (Or.inr ⟨hge_br, rfl⟩)
            obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (idx := 3650) (target := 3657) (by decide) hpc9 dec_3650
              (pc_jal_fwd (idx := 3650) (off := 28) (target := 3657) (by decide) (by decide))
            have hnotlt' : ¬ (candM * 2 ^ (candSh - 22) < bestM * 2 ^ (bestSh - 22)) := fun h => hlt (hcmp_iff.mp h)
            exact ⟨s10, ((hrun8.thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono (by decide) (by decide),
              hpc10, hm10.trans (hm9.trans hm8s),
              by simp [ceBestUpdate, hbM_ne, hnotlt', hr10 .x2, hr9 .x2, hr8s .x2 (by decide) (by decide) (by decide), hx2],
              by simp [ceBestUpdate, hbM_ne, hnotlt', hr10 .x4, hr9 .x4, hr8s .x4 (by decide) (by decide) (by decide), hx4],
              fun r _ _ h28 h29 h30 => (hr10 r).trans ((hr9 r).trans (hr8s r h28 h29 h30))⟩

/-- Helper (`PC 3802..3823 → 3824`): 5-piece PWL5 coefficient selection for `ceGammaNum144 m`. -/
private theorem run_ce_pwl5_coeff {regions : MemoryRegions} {s : State} {m : Nat}
    (hm : m ≤ 160)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3802))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 m) :
    ∃ sf : State, ∃ a c : Nat, GuardedRunsLe regions s sf 12 12 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 3824) ∧ sf.mem = s.mem ∧
      a * m + c = ceGammaNum144 m ∧
      sf.getReg .x29 = BitVec.ofNat 64 a ∧
      sf.getReg .x30 = BitVec.ofNat 64 c ∧
      (∀ r, r ≠ .x29 → r ≠ .x30 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1, r1, hpc1, hm1, hx30_1, hr1⟩ := step_li_nat_ex (idx := 3802) (rd := .x30) (rd_nat := 9) (by decide) hpc dec_3802 (by decide) (by decide) (by decide)
  by_cases h9 : m < 9
  · obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_blt_ex (idx := 3803) (target := 3813) (by decide) hpc1 dec_3803
      (Or.inl ⟨by rw [hr1 .x16 (by decide), hx16, hx30_1, bv64_slt_ofNat (by omega) (by decide)]; exact decide_eq_true h9,
        pc_branch_fwd (idx := 3803) (off := 40) (target := 3813) (by decide) (by decide)⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (idx := 3813) (rd := .x29) (rd_nat := 147) (by decide) hpc2 dec_3813 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_li_nat_ex (idx := 3814) (rd := .x30) (rd_nat := 916) (by decide) hpc3 dec_3814 (by decide) (by decide) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_j_ex (idx := 3815) (target := 3824) (by decide) hpc4 dec_3815
      (pc_jal_fwd (idx := 3815) (off := 36) (target := 3824) (by decide) (by decide))
    exact ⟨s5, 147, 916, (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by decide) (by decide),
      hpc5, hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))), by unfold ceGammaNum144; rw [if_pos h9],
      (hr5 .x29).trans ((hr4 .x29 (by decide)).trans hx29_3), (hr5 .x30).trans hx30_4,
      fun r h29 h30 => (hr5 r).trans ((hr4 r h30).trans ((hr3 r h29).trans ((hr2 r).trans (hr1 r h30))))⟩
  · obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_blt_ex (idx := 3803) (target := 3804) (by decide) hpc1 dec_3803
      (Or.inr ⟨by rw [hr1 .x16 (by decide), hx16, hx30_1, bv64_slt_ofNat (by omega) (by decide)]; exact Bool.eq_false_iff.mp (decide_eq_false h9), rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_li_nat_ex (idx := 3804) (rd := .x30) (rd_nat := 19) (by decide) hpc2 dec_3804 (by decide) (by decide) (by decide)
    by_cases h19 : m < 19
    · obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (idx := 3805) (target := 3816) (by decide) hpc3 dec_3805
        (Or.inl ⟨by rw [hr3 .x16 (by decide), hr2 .x16, hr1 .x16 (by decide), hx16, hx30_3, bv64_slt_ofNat (by omega) (by decide)]; exact decide_eq_true h19,
          pc_branch_fwd (idx := 3805) (off := 44) (target := 3816) (by decide) (by decide)⟩)
      obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_li_nat_ex (idx := 3816) (rd := .x29) (rd_nat := 132) (by decide) hpc4 dec_3816 (by decide) (by decide) (by decide)
      obtain ⟨s6, r6, hpc6, hm6, hx30_6, hr6⟩ := step_li_nat_ex (idx := 3817) (rd := .x30) (rd_nat := 1031) (by decide) hpc5 dec_3817 (by decide) (by decide) (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_j_ex (idx := 3818) (target := 3824) (by decide) hpc6 dec_3818
        (pc_jal_fwd (idx := 3818) (off := 24) (target := 3824) (by decide) (by decide))
      exact ⟨s7, 132, 1031, (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
          (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
          (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).mono (by decide) (by decide),
        hpc7, hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
        by unfold ceGammaNum144; rw [if_neg h9, if_pos h19],
        (hr7 .x29).trans ((hr6 .x29 (by decide)).trans hx29_5), (hr7 .x30).trans hx30_6,
        fun r h29 h30 => (hr7 r).trans ((hr6 r h30).trans ((hr5 r h29).trans ((hr4 r).trans ((hr3 r h30).trans ((hr2 r).trans (hr1 r h30))))))⟩
    · obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (idx := 3805) (target := 3806) (by decide) hpc3 dec_3805
        (Or.inr ⟨by rw [hr3 .x16 (by decide), hr2 .x16, hr1 .x16 (by decide), hx16, hx30_3, bv64_slt_ofNat (by omega) (by decide)]; exact Bool.eq_false_iff.mp (decide_eq_false h19), rfl⟩)
      obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_li_nat_ex (idx := 3806) (rd := .x30) (rd_nat := 41) (by decide) hpc4 dec_3806 (by decide) (by decide) (by decide)
      by_cases h41 : m < 41
      · obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_blt_ex (idx := 3807) (target := 3819) (by decide) hpc5 dec_3807
          (Or.inl ⟨by rw [hr5 .x16 (by decide), hr4 .x16, hr3 .x16 (by decide), hr2 .x16, hr1 .x16 (by decide), hx16, hx30_5, bv64_slt_ofNat (by omega) (by decide)]; exact decide_eq_true h41,
            pc_branch_fwd (idx := 3807) (off := 48) (target := 3819) (by decide) (by decide)⟩)
        obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_li_nat_ex (idx := 3819) (rd := .x29) (rd_nat := 124) (by decide) hpc6 dec_3819 (by decide) (by decide) (by decide)
        obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_li_nat_ex (idx := 3820) (rd := .x30) (rd_nat := 1181) (by decide) hpc7 dec_3820 (by decide) (by decide) (by decide)
        obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (idx := 3821) (target := 3824) (by decide) hpc8 dec_3821
          (pc_jal_fwd (idx := 3821) (off := 12) (target := 3824) (by decide) (by decide))
        exact ⟨s9, 124, 1181, (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
            (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
            (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
            (GuardedRunsLe.of_exact r9)).mono (by decide) (by decide),
          hpc9, hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))),
          by unfold ceGammaNum144; rw [if_neg h9, if_neg h19, if_pos h41],
          (hr9 .x29).trans ((hr8 .x29 (by decide)).trans hx29_7), (hr9 .x30).trans hx30_8,
          fun r h29 h30 => (hr9 r).trans ((hr8 r h30).trans ((hr7 r h29).trans ((hr6 r).trans ((hr5 r h30).trans ((hr4 r).trans ((hr3 r h30).trans ((hr2 r).trans (hr1 r h30))))))))⟩
      · obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_blt_ex (idx := 3807) (target := 3808) (by decide) hpc5 dec_3807
          (Or.inr ⟨by rw [hr5 .x16 (by decide), hr4 .x16, hr3 .x16 (by decide), hr2 .x16, hr1 .x16 (by decide), hx16, hx30_5, bv64_slt_ofNat (by omega) (by decide)]; exact Bool.eq_false_iff.mp (decide_eq_false h41), rfl⟩)
        obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_li_nat_ex (idx := 3808) (rd := .x30) (rd_nat := 85) (by decide) hpc6 dec_3808 (by decide) (by decide) (by decide)
        by_cases h85 : m < 85
        · obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_blt_ex (idx := 3809) (target := 3822) (by decide) hpc7 dec_3809
            (Or.inl ⟨by rw [hr7 .x16 (by decide), hr6 .x16, hr5 .x16 (by decide), hr4 .x16, hr3 .x16 (by decide), hr2 .x16, hr1 .x16 (by decide), hx16, hx30_7, bv64_slt_ofNat (by omega) (by decide)]; exact decide_eq_true h85,
              pc_branch_fwd (idx := 3809) (off := 52) (target := 3822) (by decide) (by decide)⟩)
          obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_li_nat_ex (idx := 3822) (rd := .x29) (rd_nat := 120) (by decide) hpc8 dec_3822 (by decide) (by decide) (by decide)
          obtain ⟨s10, r10, hpc10, hm10, hx30_10, hr10⟩ := step_li_nat_ex (idx := 3823) (rd := .x30) (rd_nat := 1357) (by decide) hpc9 dec_3823 (by decide) (by decide) (by decide)
          exact ⟨s10, 120, 1357, ((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
              (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
              (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
              (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono (by decide) (by decide),
            hpc10, hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))),
            by unfold ceGammaNum144; rw [if_neg h9, if_neg h19, if_neg h41, if_pos h85],
            (hr10 .x29 (by decide)).trans hx29_9, hx30_10,
            fun r h29 h30 => (hr10 r h30).trans ((hr9 r h29).trans ((hr8 r).trans ((hr7 r h30).trans ((hr6 r).trans ((hr5 r h30).trans ((hr4 r).trans ((hr3 r h30).trans ((hr2 r).trans (hr1 r h30)))))))))⟩
        · obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_blt_ex (idx := 3809) (target := 3810) (by decide) hpc7 dec_3809
            (Or.inr ⟨by rw [hr7 .x16 (by decide), hr6 .x16, hr5 .x16 (by decide), hr4 .x16, hr3 .x16 (by decide), hr2 .x16, hr1 .x16 (by decide), hx16, hx30_7, bv64_slt_ofNat (by omega) (by decide)]; exact Bool.eq_false_iff.mp (decide_eq_false h85), rfl⟩)
          obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_li_nat_ex (idx := 3810) (rd := .x29) (rd_nat := 125) (by decide) hpc8 dec_3810 (by decide) (by decide) (by decide)
          obtain ⟨s10, r10, hpc10, hm10, hx30_10, hr10⟩ := step_li_nat_ex (idx := 3811) (rd := .x30) (rd_nat := 890) (by decide) hpc9 dec_3811 (by decide) (by decide) (by decide)
          obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (idx := 3812) (target := 3824) (by decide) hpc10 dec_3812
            (pc_jal_fwd (idx := 3812) (off := 48) (target := 3824) (by decide) (by decide))
          exact ⟨s11, 125, 890, (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
              (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
              (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
              (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).mono (by decide) (by decide),
            hpc11, hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))),
            by unfold ceGammaNum144; rw [if_neg h9, if_neg h19, if_neg h41, if_neg h85],
            (hr11 .x29).trans ((hr10 .x29 (by decide)).trans hx29_9), (hr11 .x30).trans hx30_10,
            fun r h29 h30 => (hr11 r).trans ((hr10 r h30).trans ((hr9 r h29).trans ((hr8 r).trans ((hr7 r h30).trans ((hr6 r).trans ((hr5 r h30).trans ((hr4 r).trans ((hr3 r h30).trans ((hr2 r).trans (hr1 r h30))))))))))⟩

private theorem run_ce_cand_cmp {regions : MemoryRegions} {s : State}
    {mPrev acc bestM bestSh : Nat}
    (hm_lt : mPrev < 160) (hacc_lo : 65536 * (mPrev + 1) ≤ acc) (hacc_hi : acc ≤ 458863 * (mPrev + 1))
    (hbest_ok : bestM = 0 ∨ (4956160 ≤ bestM ∧ bestM ≤ 171256220 ∧ 22 ≤ bestSh ∧ bestSh < 6016))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3617))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 mPrev)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 acc)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 bestM)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 bestSh) :
    ∃ sf : State, GuardedRunsLe regions s sf 66 66 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 3657) ∧ sf.mem = s.mem ∧
      sf.getReg .x16 = BitVec.ofNat 64 (mPrev + 1) ∧
      sf.getReg .x2 = BitVec.ofNat 64 (if mPrev + 1 < 2 then bestM else (ceBestUpdate (bestM, bestSh) (ceCandMant acc (mPrev + 1)) (ceCandSh acc (mPrev + 1))).1) ∧
      sf.getReg .x4 = BitVec.ofNat 64 (if mPrev + 1 < 2 then bestSh else (ceBestUpdate (bestM, bestSh) (ceCandMant acc (mPrev + 1)) (ceCandSh acc (mPrev + 1))).2) ∧
      (∀ r, r ≠ .x2 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x16 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  set m := mPrev + 1
  obtain ⟨s1, r1, hpc1, hm1, hx16_1, hr1⟩ := step_addi_nat_ex (idx := 3617) (rd := .x16) (off := 1)
    (by decide) hpc dec_3617 hx16 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx30_2, hr2⟩ := step_li_nat_ex (idx := 3618) (rd := .x30) (rd_nat := 2)
    (by decide) hpc1 dec_3618 (by decide) (by decide) (by decide)
  by_cases hlt2 : m < 2
  · have hlt_m2 : BitVec.slt (s2.getReg .x16) (s2.getReg .x30) = true := by
      rw [hr2 .x16 (by decide), hx16_1, hx30_2, bv64_slt_ofNat (by omega) (by decide)]
      exact decide_eq_true hlt2
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (idx := 3619) (target := 3657) (by decide) hpc2 dec_3619
      (Or.inl ⟨hlt_m2,
        pc_branch_fwd (idx := 3619) (off := 152) (target := 3657) (by decide) (by decide)⟩)
    exact ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by decide) (by decide),
      hpc3, hm3.trans (hm2.trans hm1),
      (hr3 .x16).trans ((hr2 .x16 (by decide)).trans hx16_1),
      by rw [if_pos hlt2, hr3 .x2, hr2 .x2 (by decide), hr1 .x2 (by decide), hx2],
      by rw [if_pos hlt2, hr3 .x4, hr2 .x4 (by decide), hr1 .x4 (by decide), hx4],
      fun r _ _ _ _ _ h16 _ _ h30 _ => (hr3 r).trans ((hr2 r h30).trans (hr1 r h16))⟩
  · have hm_ge2 : 2 ≤ m := by omega
    have hge_m2 : BitVec.slt (s2.getReg .x16) (s2.getReg .x30) ≠ true := by
      rw [hr2 .x16 (by decide), hx16_1, hx30_2, bv64_slt_ofNat (by omega) (by decide)]
      exact Bool.eq_false_iff.mp (decide_eq_false hlt2)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (idx := 3619) (target := 3620) (by decide) hpc2 dec_3619
      (Or.inr ⟨hge_m2, rfl⟩)
    have hx16_3 : s3.getReg .x16 = BitVec.ofNat 64 m := (hr3 .x16).trans ((hr2 .x16 (by decide)).trans hx16_1)
    have hx17_3 : s3.getReg .x17 = BitVec.ofNat 64 acc := (hr3 .x17).trans ((hr2 .x17 (by decide)).trans ((hr1 .x17 (by decide)).trans hx17))
    -- 3620..3622: x5 = (acc + m - 1) / m; 3623 -> JAL 3784 -> 3784..3801: x6 = ceCandSh, x7 = ceCandRem, x28 = ceExp2_10
    obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_add_nat_ex (idx := 3620) (by decide) hpc3 dec_3620 hx17_3 hx16_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_addi_neg1_ex (idx := 3621) (by decide) hpc4 dec_3621 hx5_4 (by omega) (by omega) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_divu_nat_ex (idx := 3622) (by decide) hpc5 dec_3622 hx5_5
      ((hr5 .x16 (by decide)).trans ((hr4 .x16 (by decide)).trans hx16_3)) (by omega) (by omega) (by omega) (by decide)
    set qm := (acc + m - 1) / m
    have hqm_lt : qm < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    obtain ⟨s6j, r6j, hpc6j, hm6j, hr6j⟩ := step_j_ex (idx := 3623) (target := 3784) (by decide) hpc6 dec_3623
      (pc_jal_fwd (idx := 3623) (off := 644) (target := 3784) (by decide) (by decide))
    obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_srli_nat_ex (idx := 3784) (sh := 10) (by decide) hpc6j dec_3784 ((hr6j .x5).trans hx5_6) (by decide) (by decide) hqm_lt (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_andi_nat_ex (idx := 3785) (mask := 1023) (by decide) hpc7 dec_3785
      ((hr7 .x5 (by decide)).trans ((hr6j .x5).trans hx5_6)) (by decide) (by decide) (by decide)
    rw [bv64_and_1023] at hx7_8
    have hrem_lt : qm % 1024 < 1024 := Nat.mod_lt _ (by decide)
    -- 3786..3801: x28 = ceExp2_10 (qm % 1024)
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_li_nat_ex (idx := 3786) (rd := .x28) (rd_nat := 355) (by decide) hpc8 dec_3786 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_slli_nat_ex (idx := 3787) (sh := 3) (by decide) hpc9 dec_3787 hx28_9 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_mul_nat_ex (idx := 3788) (by decide) hpc10 dec_3788 hx28_10 ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans hx7_8)) (by decide)
    have h2840_lt : 355 * 2 ^ 3 * (qm % 1024) < 2 ^ 64 := by omega
    obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ := step_srli_nat_ex (idx := 3789) (sh := 10) (by decide) hpc11 dec_3789 hx28_11 (by decide) (by decide) h2840_lt (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_li_nat_ex (idx := 3790) (rd := .x29) (rd_nat := 1) (by decide) hpc12 dec_3790 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx29_14, hr14⟩ := step_slli_nat_ex (idx := 3791) (sh := 12) (by decide) hpc13 dec_3791 hx29_13 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx29_15, hr15⟩ := step_addi_nat_ex (idx := 3792) (rd := .x29) (off := 3) (by decide) hpc14 dec_3792 hx29_14 (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx28_16, hr16⟩ := step_add_nat_ex (idx := 3793) (by decide) hpc15 dec_3793
      ((hr15 .x28 (by decide)).trans ((hr14 .x28 (by decide)).trans ((hr13 .x28 (by decide)).trans hx28_12))) hx29_15 (by decide)
    have hx7_16 : s16.getReg .x7 = BitVec.ofNat 64 (qm % 1024) :=
      (hr16 .x7 (by decide)).trans ((hr15 .x7 (by decide)).trans ((hr14 .x7 (by decide)).trans ((hr13 .x7 (by decide)).trans
        ((hr12 .x7 (by decide)).trans ((hr11 .x7 (by decide)).trans ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans hx7_8)))))))
    obtain ⟨s17, r17, hpc17, hm17, hx29_17, hr17⟩ := step_mul_nat_ex (idx := 3794) (by decide) hpc16 dec_3794 hx7_16 hx7_16 (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx30_18, hr18⟩ := step_slli_nat_ex (idx := 3795) (sh := 3) (by decide) hpc17 dec_3795
      ((hr17 .x7 (by decide)).trans hx7_16) (by decide) (by decide) (by omega) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx31_19, hr19⟩ := step_li_nat_ex (idx := 3796) (rd := .x31) (rd_nat := 1998) (by decide) hpc18 dec_3796 (by decide) (by decide) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx31_20, hr20⟩ := step_slli_nat_ex (idx := 3797) (sh := 4) (by decide) hpc19 dec_3797 hx31_19 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx30_21, hr21⟩ := step_add_nat_ex (idx := 3798) (by decide) hpc20 dec_3798
      hx31_20 ((hr20 .x30 (by decide)).trans ((hr19 .x30 (by decide)).trans hx30_18)) (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx29_22, hr22⟩ := step_mul_nat_ex (idx := 3799) (by decide) hpc21 dec_3799
      ((hr21 .x29 (by decide)).trans ((hr20 .x29 (by decide)).trans ((hr19 .x29 (by decide)).trans ((hr18 .x29 (by decide)).trans hx29_17)))) hx30_21 (by decide)
    have hr2_lt : qm % 1024 * (qm % 1024) * (1998 * 2 ^ 4 + qm % 1024 * 2 ^ 3) < 2 ^ 64 := by
      have h1 : qm % 1024 * (qm % 1024) ≤ 1023 * 1023 := Nat.mul_le_mul (by omega) (by omega)
      have h2 : 1998 * 2 ^ 4 + qm % 1024 * 2 ^ 3 ≤ 31968 + 8 * 1023 := by omega
      have h3 := Nat.mul_le_mul h1 h2
      omega
    obtain ⟨s23, r23, hpc23, hm23, hx29_23, hr23⟩ := step_srli_nat_ex (idx := 3800) (sh := 25) (by decide) hpc22 dec_3800 hx29_22 (by decide) (by decide) hr2_lt (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx28_24, hr24⟩ := step_add_nat_ex (idx := 3801) (by decide) hpc23 dec_3801
      ((hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans ((hr21 .x28 (by decide)).trans ((hr20 .x28 (by decide)).trans
        ((hr19 .x28 (by decide)).trans ((hr18 .x28 (by decide)).trans ((hr17 .x28 (by decide)).trans hx28_16))))))) hx29_23 (by decide)
    have hkeep24 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s24.getReg r = s3.getReg r :=
      fun r h5 h6 h7 h28 h29 h30 h31 =>
        (hr24 r h28).trans ((hr23 r h29).trans ((hr22 r h29).trans ((hr21 r h30).trans ((hr20 r h31).trans
        ((hr19 r h31).trans ((hr18 r h30).trans ((hr17 r h29).trans ((hr16 r h28).trans ((hr15 r h29).trans
        ((hr14 r h29).trans ((hr13 r h29).trans ((hr12 r h28).trans ((hr11 r h28).trans ((hr10 r h28).trans
        ((hr9 r h28).trans ((hr8 r h7).trans ((hr7 r h6).trans ((hr6j r).trans ((hr6 r h5).trans
        ((hr5 r h5).trans (hr4 r h5)))))))))))))))))))))
    have hx6_24 : s24.getReg .x6 = BitVec.ofNat 64 (ceCandSh acc m) := by
      rw [hr24 .x6 (by decide), hr23 .x6 (by decide), hr22 .x6 (by decide), hr21 .x6 (by decide),
          hr20 .x6 (by decide), hr19 .x6 (by decide), hr18 .x6 (by decide), hr17 .x6 (by decide),
          hr16 .x6 (by decide), hr15 .x6 (by decide), hr14 .x6 (by decide), hr13 .x6 (by decide),
          hr12 .x6 (by decide), hr11 .x6 (by decide), hr10 .x6 (by decide), hr9 .x6 (by decide),
          hr8 .x6 (by decide), hx6_7]; rfl
    -- 3802..3827 -> 3641: PWL5 ceGammaNum144 m * ceExp2_10 (qm % 1024)
    obtain ⟨s25, aG, cG, r25, hpc25, hm25, hpwl_eq, hx29_25, hx30_25, hr25⟩ :=
      run_ce_pwl5_coeff (m := m) (by omega) hpc24
        ((hkeep24 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16_3)
    obtain ⟨s26, r26, hpc26, hm26, hx29_26, hr26⟩ := step_mul_nat_ex (idx := 3824) (by decide) hpc25 dec_3824 hx29_25
      ((hr25 .x16 (by decide) (by decide)).trans ((hkeep24 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16_3)) (by decide)
    obtain ⟨s27, r27, hpc27, hm27, hx29_27, hr27⟩ := step_add_nat_ex (idx := 3825) (by decide) hpc26 dec_3825
      hx29_26 ((hr26 .x30 (by decide)).trans hx30_25) (by decide)
    obtain ⟨s28, r28, hpc28, hm28, hx5_28, hr28⟩ := step_mul_nat_ex (idx := 3826) (by decide) hpc27 dec_3826
      hx29_27 ((hr27 .x28 (by decide)).trans ((hr26 .x28 (by decide)).trans ((hr25 .x28 (by decide) (by decide)).trans hx28_24))) (by decide)
    obtain ⟨s29, r29, hpc29, hm29, hr29⟩ := step_j_ex (idx := 3827) (target := 3641) (by decide) hpc28 dec_3827
      (pc_jal_bwd (idx := 3827) (off := 2096408) (target := 3641) (by decide) (by decide) (by decide) (by decide))
    have hx5_29' : s29.getReg .x5 = BitVec.ofNat 64 (ceCandMant acc m) := by
      rw [hr29 .x5, hx5_28]; congr 1
      unfold ceCandMant ceExp2_10 ceCandRem
      rw [hpwl_eq]; congr 1
      have h355 : 355 * 2 ^ 3 = 2840 := rfl
      have h210 : (2 : Nat) ^ 10 = 1024 := rfl
      have h4099 : 1 * 2 ^ 12 + 3 = 4099 := rfl
      have h1998 : 1998 * 2 ^ 4 = 31968 := rfl
      have h23 : (2 : Nat) ^ 3 = 8 := rfl
      have h225 : (2 : Nat) ^ 25 = 33554432 := rfl
      rw [h355, h210, h4099, h1998, h23, h225, Nat.mul_comm (qm % 1024) 8]; ring
    have hkeep29 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s29.getReg r = s3.getReg r :=
      fun r h5 h6 h7 h28 h29 h30 h31 =>
        (hr29 r).trans ((hr28 r h5).trans ((hr27 r h29).trans ((hr26 r h29).trans ((hr25 r h29 h30).trans (hkeep24 r h5 h6 h7 h28 h29 h30 h31)))))
    have hx6_29 : s29.getReg .x6 = BitVec.ofNat 64 (ceCandSh acc m) :=
      (hr29 .x6).trans ((hr28 .x6 (by decide)).trans ((hr27 .x6 (by decide)).trans ((hr26 .x6 (by decide)).trans ((hr25 .x6 (by decide) (by decide)).trans hx6_24))))
    have hsh_lo : 22 ≤ ceCandSh acc m := by
      have : 65536 ≤ qm := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      unfold ceCandSh; omega
    have hsh_hi : ceCandSh acc m < 6016 := by
      have : qm ≤ 458863 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
      unfold ceCandSh; omega
    have ⟨hcM_lo, hcM_hi⟩ := ceCandMant_bounds (S := acc) hm_ge2 (by omega)
    obtain ⟨sf, rf, hpcf, hmf, hx2f, hx4f, hrf⟩ := run_ce_cmp_branch hbest_ok hcM_lo hcM_hi hsh_lo hsh_hi hpc29
      ((hkeep29 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr3 .x2).trans ((hr2 .x2 (by decide)).trans ((hr1 .x2 (by decide)).trans hx2))))
      ((hkeep29 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hr3 .x4).trans ((hr2 .x4 (by decide)).trans ((hr1 .x4 (by decide)).trans hx4))))
      hx5_29' hx6_29
    have hrun_a : GuardedRunsLe regions s s12 18 18 :=
      (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r6j)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
        (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
        (GuardedRunsLe.of_exact r12)).mono (by decide) (by decide)
    have hrun_b : GuardedRunsLe regions s12 s24 14 14 :=
      ((((((((((((GuardedRunsLe.of_exact r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo
        (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
        (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
        (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo
        (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)).mono (by decide) (by decide)
    have hrun_c : GuardedRunsLe regions s24 s29 18 18 :=
      (((((r25.thenDo (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo
        (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29))).mono (by decide) (by decide)
    have hm29s : s29.mem = s.mem :=
      hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans
      (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans
      (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6j.trans (hm6.trans (hm5.trans (hm4.trans
      (hm3.trans (hm2.trans hm1))))))))))))))))))))))))))))
    refine ⟨sf, (((hrun_a.thenDo hrun_b).thenDo hrun_c).thenDo rf).mono (by decide) (by decide),
      hpcf, hmf.trans hm29s,
      (hrf .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep29 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16_3),
      by rw [if_neg hlt2]; exact hx2f, by rw [if_neg hlt2]; exact hx4f,
      fun r h2 h4 h5 h6 h7 h16 h28 h29 h30 h31 =>
        (hrf r h2 h4 h28 h29 h30).trans ((hkeep29 r h5 h6 h7 h28 h29 h30 h31).trans
          ((hr3 r).trans ((hr2 r h30).trans (hr1 r h16))))⟩

private theorem ceLog10_nat_bounds {d : Nat} (hd_lo : 2 ^ 64 ≤ d) (hd_hi : d < 2 ^ (64 * (FP_ENUM_L_W - 1))) :
    65536 ≤ ceLog10 d ∧ ceLog10 d ≤ 458863 := by
  have he_lo : 64 ≤ Nat.log 2 d := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hd_lo
  have hLW : FP_ENUM_L_W = 8 := rfl
  have he_hi : Nat.log 2 d < 64 * (FP_ENUM_L_W - 1) := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hd_hi
  have hb := ceLog10_pow64_bounds hd_lo
  omega

private def ceBestInv (S : Nat → Nat) (done bestM bestSh : Nat) : Prop :=
  (done < 2 → bestM = 0) ∧
  (2 ≤ done →
    4956160 ≤ bestM ∧ bestM ≤ 171256220 ∧ 22 ≤ bestSh ∧ bestSh < 449 ∧
    (∀ m, 2 ≤ m → m ≤ done → bestM * 2 ^ (bestSh - 22) ≤ ceCandVal (S m) m) ∧
    (∃ m0, 2 ≤ m0 ∧ m0 ≤ done ∧ bestM = ceCandMant (S m0) m0 ∧ bestSh = ceCandSh (S m0) m0))

private theorem ceBestInv_step {S : Nat → Nat} {done bestM bestSh : Nat}
    (hd : done < 160) (hinv : ceBestInv S done bestM bestSh)
    (hS_lo : 65536 * (done + 1) ≤ S (done + 1)) (hS_hi : S (done + 1) ≤ 458863 * (done + 1)) :
    ceBestInv S (done + 1)
      (if done + 1 < 2 then bestM else (ceBestUpdate (bestM, bestSh) (ceCandMant (S (done + 1)) (done + 1)) (ceCandSh (S (done + 1)) (done + 1))).1)
      (if done + 1 < 2 then bestSh else (ceBestUpdate (bestM, bestSh) (ceCandMant (S (done + 1)) (done + 1)) (ceCandSh (S (done + 1)) (done + 1))).2) := by
  by_cases h1 : done + 1 < 2
  · rw [if_pos h1, if_pos h1]
    exact ⟨fun _ => hinv.1 (by omega), fun h => by omega⟩
  · rw [if_neg h1, if_neg h1]
    set m := done + 1
    set cM := ceCandMant (S m) m
    set cSh := ceCandSh (S m) m
    have hm2 : 2 ≤ m := by omega
    have ⟨hcM_lo, hcM_hi⟩ := ceCandMant_bounds (S := S m) hm2 (by omega)
    have hqm_lo : 65536 ≤ (S m + m - 1) / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hqm_hi : (S m + m - 1) / m ≤ 458863 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    have hcSh_lo : 22 ≤ cSh := by unfold cSh ceCandSh; omega
    have hcSh_hi : cSh < 449 := by unfold cSh ceCandSh; omega
    refine ⟨fun h => by omega, fun _ => ?_⟩
    by_cases hbm0 : bestM = 0
    · have hdone_lt2 : done < 2 := by
        by_contra hge; push Not at hge
        have := (hinv.2 hge).1; omega
      simp only [ceBestUpdate, hbm0, ↓reduceIte]
      refine ⟨hcM_lo, hcM_hi, hcSh_lo, hcSh_hi, ?_, ⟨m, hm2, le_rfl, rfl, rfl⟩⟩
      intro j hj2 hjm
      have hjeq : j = m := by omega
      subst hjeq; rfl
    · have hdone2 : 2 ≤ done := by
        by_contra hlt; push Not at hlt
        exact hbm0 (hinv.1 (by omega))
      obtain ⟨hbM_lo, hbM_hi, hbSh_lo, hbSh_hi, hmin, ⟨m0, hm0_2, hm0_d, hm0_M, hm0_Sh⟩⟩ := hinv.2 hdone2
      simp only [ceBestUpdate, hbm0, ↓reduceIte]
      split_ifs with hlt
      · refine ⟨hcM_lo, hcM_hi, hcSh_lo, hcSh_hi, ?_, ⟨m, hm2, le_rfl, rfl, rfl⟩⟩
        intro j hj2 hjm
        by_cases hjeq : j = m
        · subst hjeq; rfl
        · exact le_trans (le_of_lt hlt) (hmin j hj2 (by omega))
      · refine ⟨hbM_lo, hbM_hi, hbSh_lo, hbSh_hi, ?_, ⟨m0, hm0_2, by omega, hm0_M, hm0_Sh⟩⟩
        intro j hj2 hjm
        by_cases hjeq : j = m
        · subst hjeq; exact Nat.le_of_not_lt hlt
        · exact hmin j hj2 (by omega)

private theorem run_ce_loop {regions : MemoryRegions} {dBase q : Nat} {dVal : Nat → Nat}
    (hq_le : q ≤ FP_MAX_Q)
    (hbuf : ∀ j < q, BufOk regions (dBase + j * (8 * FP_ENUM_L_W)) FP_ENUM_L_W false)
    (hd_bounds : ∀ j < q, 2 ^ 64 ≤ dVal j ∧ dVal j < 2 ^ (64 * (FP_ENUM_L_W - 1))) :
    ∀ (rem done bestM bestSh : Nat) (s : State),
      done + rem = q → 0 < rem →
      (∀ j < q, getU s (dBase + j * (8 * FP_ENUM_L_W)) FP_ENUM_L_W = dVal j) →
      ceBestInv (fun m => ∑ j ∈ Finset.range m, ceLog10 (dVal j)) done bestM bestSh →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 3555) →
      s.getReg .x9 = BitVec.ofNat 64 FP_ENUM_L_W →
      s.getReg .x18 = BitVec.ofNat 64 (8 * FP_ENUM_L_W) →
      s.getReg .x14 = BitVec.ofNat 64 (dBase + done * (8 * FP_ENUM_L_W)) →
      s.getReg .x15 = BitVec.ofNat 64 q →
      s.getReg .x16 = BitVec.ofNat 64 done →
      s.getReg .x17 = BitVec.ofNat 64 (∑ j ∈ Finset.range done, ceLog10 (dVal j)) →
      s.getReg .x2 = BitVec.ofNat 64 bestM →
      s.getReg .x4 = BitVec.ofNat 64 bestSh →
      ∃ sf : State, ∃ outM outSh : Nat,
        GuardedRunsLe regions s sf (rem * (160 + 6 * FP_ENUM_L_W)) (rem * (160 + 6 * FP_ENUM_L_W)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3659) ∧ sf.mem = s.mem ∧
        ceBestInv (fun m => ∑ j ∈ Finset.range m, ceLog10 (dVal j)) q outM outSh ∧
        sf.getReg .x2 = BitVec.ofNat 64 outM ∧
        sf.getReg .x4 = BitVec.ofNat 64 outSh ∧
        (∀ r, r ≠ .x2 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x14 → r ≠ .x16 → r ≠ .x17 →
          r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → sf.getReg r = s.getReg r) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h0; omega
  | succ r ih =>
    intro done bestM bestSh s hsum _ hdmem hinv hpc hx9 hx18 hx14 hx15 hx16 hx17 hx2 hx4
    set S : Nat → Nat := fun m => ∑ j ∈ Finset.range m, ceLog10 (dVal j)
    have hdone_lt : done < q := by omega
    have hFPQ : FP_MAX_Q = 160 := rfl
    have hdb := hbuf done hdone_lt
    have hget_d : getU s (dBase + done * (8 * FP_ENUM_L_W)) FP_ENUM_L_W = dVal done := hdmem done hdone_lt
    -- 3555..3564: top limb & second limb
    obtain ⟨s1, t, r1, hpc1, hm1, ht1, htL, htnz, hthi, hx5_1, hx7_1, hx28_1, hr1⟩ :=
      run_ce_top_limb hdb (by rw [hget_d]; exact (hd_bounds done hdone_lt).1) hpc hx9 hx14
    -- 3565..3589: msb of top limb
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ :=
      run_ce_msb (w := (rdW s (dBase + done * (8 * FP_ENUM_L_W) + 8 * t)).toNat)
        (Nat.pos_of_ne_zero htnz) (rdW s _).isLt hpc1 (by rw [hx7_1, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    -- Bounds for S m (m ≤ q)
    have hS_bounds : ∀ m ≤ q, 65536 * m ≤ S m ∧ S m ≤ 458863 * m := by
      intro m hm
      induction m with
      | zero => simp [S]
      | succ k ihk =>
        have ⟨h1, h2⟩ := ihk (by omega)
        have ⟨hc1, hc2⟩ := ceLog10_nat_bounds (hd_bounds k (by omega)).1 (hd_bounds k (by omega)).2
        rw [show S (k + 1) = S k + ceLog10 (dVal k) from Finset.sum_range_succ _ k]
        omega
    have hS_done_lt : S done < 2 ^ 40 := by
      have := (hS_bounds done (by omega)).2; omega
    -- 3590 -> lbl_ce_log10 -> 3616: ceLog10 (dVal done) added to x17
    have hS_step : S (done + 1) = S done + ceLog10 (dVal done) := Finset.sum_range_succ _ done
    obtain ⟨s3, r3, hpc3, hm3, hx17_3, hr3⟩ :=
      run_ce_log10 (v := dVal done)
        (w := (rdW s (dBase + done * (8 * FP_ENUM_L_W) + 8 * t)).toNat)
        (wlo := (rdW s (dBase + done * (8 * FP_ENUM_L_W) + 8 * (t - 1))).toNat)
        (low := getU s (dBase + done * (8 * FP_ENUM_L_W)) (t - 1))
        (k := t) (acc := S done)
        ht1 htL (Nat.pos_of_ne_zero htnz) (rdW s _).isLt (rdW s _).isLt
        (getU_lt s (dBase + done * (8 * FP_ENUM_L_W)) (t - 1))
        (hget_d.symm.trans (getU_top_two ht1 htL hthi))
        hS_done_lt hpc2
        ((hr2 .x5 (by decide) (by decide) (by decide)).trans hx5_1)
        (by rw [hr2 .x7 (by decide) (by decide) (by decide), hx7_1, BitVec.ofNat_toNat, BitVec.setWidth_eq])
        ((hr2 .x17 (by decide) (by decide) (by decide)).trans ((hr1 .x17 (by decide) (by decide) (by decide) (by decide)).trans hx17))
        (by rw [hr2 .x28 (by decide) (by decide) (by decide), hx28_1, BitVec.ofNat_toNat, BitVec.setWidth_eq])
        hx29_2
    rw [← hS_step] at hx17_3
    have ⟨hS_lo, hS_hi⟩ := hS_bounds (done + 1) (by omega)
    have hbest_ok : bestM = 0 ∨ (4956160 ≤ bestM ∧ bestM ≤ 171256220 ∧ 22 ≤ bestSh ∧ bestSh < 6016) := by
      by_cases hlt2 : done < 2
      · exact Or.inl (hinv.1 hlt2)
      · have h2 := hinv.2 (by omega)
        exact Or.inr ⟨h2.1, h2.2.1, h2.2.2.1, by omega⟩
    have hkeep3 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x17 →
        reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s3.getReg reg = s.getReg reg :=
      fun reg h5 h6 h7 h17 h28 h29 h30 h31 =>
        (hr3 reg h7 h17 h28 h29 h30 h31).trans ((hr2 reg h29 h30 h31).trans (hr1 reg h5 h6 h7 h28))
    -- 3617..3656 -> 3657: candidate & best update
    obtain ⟨s4, r4, hpc4, hm4, hx16_4, hx2_4, hx4_4, hr4⟩ :=
      run_ce_cand_cmp (mPrev := done) (acc := S (done + 1)) (bestM := bestM) (bestSh := bestSh)
        (by omega) hS_lo hS_hi hbest_ok hpc3
        ((hkeep3 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16)
        hx17_3
        ((hkeep3 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2)
        ((hkeep3 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4)
    have hinv_step := ceBestInv_step (by omega) hinv hS_lo hS_hi
    generalize hM'_def : (if done + 1 < 2 then bestM else (ceBestUpdate (bestM, bestSh) (ceCandMant (S (done + 1)) (done + 1)) (ceCandSh (S (done + 1)) (done + 1))).1) = bestM' at hx2_4 hinv_step
    generalize hSh'_def : (if done + 1 < 2 then bestSh else (ceBestUpdate (bestM, bestSh) (ceCandMant (S (done + 1)) (done + 1)) (ceCandSh (S (done + 1)) (done + 1))).2) = bestSh' at hx4_4 hinv_step
    clear hM'_def hSh'_def
    have hinv' : ceBestInv S (done + 1) bestM' bestSh' := hinv_step
    -- 3657: add x14, x14, x18
    obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ := step_add_nat_ex (idx := 3657) (by decide) hpc4 dec_3657
      ((hr4 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep3 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14))
      ((hr4 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep3 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18))
      (by decide)
    have hx14_5' : s5.getReg .x14 = BitVec.ofNat 64 (dBase + (done + 1) * (8 * FP_ENUM_L_W)) :=
      hx14_5.trans (congrArg (BitVec.ofNat 64) (by ring))
    have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hkeep5 : ∀ reg, reg ≠ .x2 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 →
        reg ≠ .x14 → reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x28 → reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 →
        s5.getReg reg = s.getReg reg :=
      fun reg h2 h4 h5 h6 h7 h14 h16 h17 h28 h29 h30 h31 =>
        (hr5 reg h14).trans ((hr4 reg h2 h4 h5 h6 h7 h16 h28 h29 h30 h31).trans (hkeep3 reg h5 h6 h7 h17 h28 h29 h30 h31))
    have hrun_iter : GuardedRunsLe regions s s5 (150 + 6 * FP_ENUM_L_W) (150 + 6 * FP_ENUM_L_W) :=
      ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega)
    have hx16_5 : s5.getReg .x16 = BitVec.ofNat 64 (done + 1) := (hr5 .x16 (by decide)).trans hx16_4
    have hx15_5 : s5.getReg .x15 = BitVec.ofNat 64 q :=
      (hkeep5 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx15
    cases r with
    | zero =>
      have hqeq : done + 1 = q := by omega
      have hge_q : BitVec.slt (s5.getReg .x16) (s5.getReg .x15) ≠ true := by
        rw [hx16_5, hx15_5, bv64_slt_ofNat (by omega) (by omega)]
        exact Bool.eq_false_iff.mp (decide_eq_false (by omega))
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_blt_ex (idx := 3658) (target := 3659) (by decide) hpc5 dec_3658
        (Or.inr ⟨hge_q, rfl⟩)
      exact ⟨s6, bestM', bestSh', (hrun_iter.thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega),
        hpc6, hm6.trans hm5s, hqeq ▸ hinv',
        (hr6 .x2).trans ((hr5 .x2 (by decide)).trans hx2_4),
        (hr6 .x4).trans ((hr5 .x4 (by decide)).trans hx4_4),
        fun reg h2 h4 h5 h6 h7 h14 h16 h17 h28 h29 h30 h31 =>
          (hr6 reg).trans (hkeep5 reg h2 h4 h5 h6 h7 h14 h16 h17 h28 h29 h30 h31)⟩
    | succ r' =>
      have hlt_q : BitVec.slt (s5.getReg .x16) (s5.getReg .x15) = true := by
        rw [hx16_5, hx15_5, bv64_slt_ofNat (by omega) (by omega)]
        exact decide_eq_true (by omega)
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_blt_ex (idx := 3658) (target := 3555) (by decide) hpc5 dec_3658
        (Or.inl ⟨hlt_q,
          pc_branch_bwd (idx := 3658) (off := 7780) (target := 3555) (by decide) (by decide) (by decide) (by decide)⟩)
      have hm6s : s6.mem = s.mem := hm6.trans hm5s
      obtain ⟨sf, outM, outSh, rf, hpcf, hmf, hinvf, hx2f, hx4f, hrf⟩ :=
        ih (done + 1) bestM' bestSh' s6 (by omega) (by omega)
          (fun j hj => by rw [ce_getU_of_mem_eq hm6s]; exact hdmem j hj) hinv' hpc6
          ((hr6 .x9).trans ((hkeep5 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9))
          ((hr6 .x18).trans ((hkeep5 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18))
          ((hr6 .x14).trans hx14_5')
          ((hr6 .x15).trans hx15_5)
          ((hr6 .x16).trans hx16_5)
          ((hr6 .x17).trans ((hr5 .x17 (by decide)).trans ((hr4 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx17_3)))
          ((hr6 .x2).trans ((hr5 .x2 (by decide)).trans hx2_4))
          ((hr6 .x4).trans ((hr5 .x4 (by decide)).trans hx4_4))
      refine ⟨sf, outM, outSh, ((hrun_iter.thenDo (GuardedRunsLe.of_exact r6)).thenDo rf).mono ?_ ?_,
        hpcf, hmf.trans hm6s, hinvf, hx2f, hx4f,
        fun reg h2 h4 h5 h6 h7 h14 h16 h17 h28 h29 h30 h31 =>
          (hrf reg h2 h4 h5 h6 h7 h14 h16 h17 h28 h29 h30 h31).trans
            ((hr6 reg).trans (hkeep5 reg h2 h4 h5 h6 h7 h14 h16 h17 h28 h29 h30 h31))⟩
      · have : (r' + 1 + 1) * (160 + 6 * FP_ENUM_L_W) = (160 + 6 * FP_ENUM_L_W) + (r' + 1) * (160 + 6 * FP_ENUM_L_W) := by ring
        omega
      · have : (r' + 1 + 1) * (160 + 6 * FP_ENUM_L_W) = (160 + 6 * FP_ENUM_L_W) + (r' + 1) * (160 + 6 * FP_ENUM_L_W) := by ring
        omega

/-! ## Section 5: `getU_two_limb_write`, `run_ce_epilogue` (`3659..3690 → ret`), and `run_ce_clamp` (`3543..3690 → ret`) -/

private theorem getU_two_limb_write {s : State} {base L word bit mant : Nat}
    (hword : word + 1 < L) (hbit : bit < 64) (hmant : mant < 2 ^ 64)
    (hlo : (rdW s (base + 8 * word)).toNat = (mant * 2 ^ bit) % 2 ^ 64)
    (hhi : (rdW s (base + 8 * (word + 1))).toNat = if bit = 0 then 0 else mant / 2 ^ (64 - bit))
    (hoth : ∀ j, j < L → j ≠ word → j ≠ word + 1 → (rdW s (base + 8 * j)).toNat = 0) :
    getU s base L = mant * 2 ^ (64 * word + bit) := by
  have hsum : getU s base L =
      (rdW s (base + 8 * word)).toNat * 2 ^ (64 * word) +
      (rdW s (base + 8 * (word + 1))).toNat * 2 ^ (64 * (word + 1)) := by
    unfold getU
    have hmem1 : word ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have hmem2 : word + 1 ∈ (Finset.range L).erase word :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hword⟩
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ j ∈ ((Finset.range L).erase word).erase (word + 1),
        (rdW s (base + 8 * j)).toNat * 2 ^ (64 * j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have h1 := Finset.mem_erase.mp hj
      have h2 := Finset.mem_erase.mp h1.2
      rw [hoth j (Finset.mem_range.mp h2.2) h2.1 h1.1, zero_mul]
    rw [hrest, add_zero]
  rw [hsum, hlo, hhi]
  by_cases hb0 : bit = 0
  · subst hb0
    rw [if_pos rfl, Nat.zero_mul, add_zero, pow_zero, mul_one, Nat.mod_eq_of_lt hmant, add_zero]
  · rw [if_neg hb0]
    have hdiv : mant / 2 ^ (64 - bit) = (mant * 2 ^ bit) / 2 ^ 64 := by
      have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - bit) * 2 ^ bit := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h64, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ bit)]
    rw [hdiv, show 64 * (word + 1) = 64 + 64 * word by omega, Nat.pow_add, ← Nat.mul_assoc,
        ← Nat.add_mul, Nat.add_comm ((mant * 2 ^ bit) % 2 ^ 64), Nat.mul_comm _ (2 ^ 64),
        Nat.div_add_mod, Nat.pow_add, Nat.mul_comm (2 ^ (64 * word)), Nat.mul_assoc]

private theorem run_ce_epilogue {regions : MemoryRegions} {k ret outM outSh : Nat}
    {elay : EnumLocLayout regions k} {s : State} {rem0Val : Nat}
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hs0_ok : BufOk regions (elay.slot 0) FP_ENUM_L_W true)
    (hdisj_s0_r0 : elay.slot 0 + 8 * FP_ENUM_L_W ≤ elay.rem0Addr)
    (hs240_lt : elay.sb + 240 < elay.slot 0)
    (he14_disj : elay.slot 0 + 8 * FP_ENUM_L_W ≤ elay.eb + 112 ∧ elay.eb + 112 + 8 ≤ elay.rem0Addr)
    (hrem0_val : getU s elay.rem0Addr FP_ENUM_L_W = rem0Val)
    (hs240_val : rdW s (elay.sb + 240) = BitVec.ofNat 64 elay.eb)
    (he14_val : rdW s (elay.eb + 112) = BitVec.ofNat 64 elay.rem0Addr)
    (hcase : outM = 0 ∨ (4956160 ≤ outM ∧ outM ≤ 171256220 ∧ 22 ≤ outSh ∧ outSh < 449))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3659))
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 outM)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 outSh)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 FP_ENUM_L_W)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 elay.sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (elay.slot 0)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (38 + (3 + 6 * FP_ENUM_L_W) + (4 + 10 * FP_ENUM_L_W) + (3 + 8 * FP_ENUM_L_W))
        (38 + (3 + 6 * FP_ENUM_L_W) + (4 + 10 * FP_ENUM_L_W) + (3 + 8 * FP_ENUM_L_W)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, r ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) →
        sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun addr =>
        InRange addr (elay.slot 0) (elay.slot 0 + 8 * FP_ENUM_L_W) ∨
        InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_ENUM_L_W)) ∧
      getU sf elay.rem0Addr FP_ENUM_L_W =
        (if outM = 0 then rem0Val else min rem0Val (outM * 2 ^ (outSh - 22))) := by
  have hLW : FP_ENUM_L_W = 8 := rfl
  have hkeep_list : ∀ {s1 s2 : State},
      (∀ r, r ≠ .x1 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s2.getReg r = s1.getReg r) →
      ∀ r, r ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) → s2.getReg r = s1.getReg r := by
    intro s1 s2 h r hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hcase with rfl | ⟨hM_lo, hM_hi, hSh_lo, hSh_hi⟩
  · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 3659) (target := 3690) (by decide) hpc dec_3659
      (Or.inl ⟨by rw [hx2, getReg_x0],
        pc_branch_fwd (idx := 3659) (off := 124) (target := 3690) (by decide) (by decide)⟩)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_jalr_reg_ex (idx := 3690) (target := ret)
      (by decide) hpc1 dec_3690 ((hr1 .x3).trans hx3) hret
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, fun r _ => (hr2 r).trans (hr1 r),
      MemExcept.of_mem_eq (hm2.trans hm1) _, by rw [ce_getU_of_mem_eq (hm2.trans hm1), hrem0_val]; simp⟩
  · have hM_ne : outM ≠ 0 := by omega
    set sh := outSh - 22
    set word := sh / 64
    set bit := sh % 64
    have hword_lt : word + 1 < FP_ENUM_L_W := by omega
    have hbit_lt : bit < 64 := Nat.mod_lt _ (by decide)
    -- 3659..3669 -> bi_zero(slot 0, FP_ENUM_L_W)
    have hx2_ne : s.getReg .x2 ≠ s.getReg .x0 := by
      rw [hx2, getReg_x0]; intro hc
      have htn := congrArg BitVec.toNat hc
      rw [bv64_toNat_eq (by omega)] at htn; simp at htn; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 3659) (target := 3660) (by decide) hpc dec_3659
      (Or.inr ⟨hx2_ne, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_li_nat_ex (idx := 3660) (rd := .x28) (rd_nat := 22) (by decide) hpc1 dec_3660 (by decide) (by decide) (by decide)
    have hge18_br : BitVec.ult (s2.getReg .x4) (s2.getReg .x28) = false := by
      rw [hr2 .x4 (by decide), hr1 .x4, hx4, hx28_2, bv64_ult_ofNat (by omega) (by decide)]
      exact decide_eq_false (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bltu_ex (idx := 3661) (target := 3662) (by decide) hpc2 dec_3661
      (Or.inr ⟨hge18_br, rfl⟩)
    obtain ⟨s4, r4, hpc4, hm4, hx4_4, hr4⟩ := step_sub_nat_ex (idx := 3662) (by decide) hpc3 dec_3662
      ((hr3 .x4).trans ((hr2 .x4 (by decide)).trans ((hr1 .x4).trans hx4)))
      ((hr3 .x28).trans hx28_2) hSh_lo (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ := step_srli_nat_ex (idx := 3663) (sh := 6) (by decide) hpc4 dec_3663 hx4_4 (by decide) (by decide) (by omega) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ := step_andi_nat_ex (idx := 3664) (mask := 63) (by decide) hpc5 dec_3664
      ((hr5 .x4 (by decide)).trans hx4_4) (by decide) (by decide) (by decide)
    rw [bv64_and_63] at hx15_6
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_addi_nat_ex (idx := 3665) (rd := .x28) (off := 1) (by decide) hpc6 dec_3665
      ((hr6 .x14 (by decide)).trans hx14_5) (by decide) (by decide) (by decide)
    have hkeep7 : ∀ r, r ≠ .x4 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → s7.getReg r = s.getReg r := fun r h4 h14 h15 h28 =>
      (hr7 r h28).trans ((hr6 r h15).trans ((hr5 r h14).trans ((hr4 r h4).trans ((hr3 r).trans ((hr2 r h28).trans (hr1 r))))))
    have hword_br : BitVec.ult (s7.getReg .x28) (s7.getReg .x9) = true := by
      rw [hx28_7, hkeep7 .x9 (by decide) (by decide) (by decide) (by decide), hx9,
        bv64_ult_ofNat (by omega) (by omega)]; exact decide_eq_true hword_lt
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_bgeu_ex (idx := 3666) (target := 3667) (by decide) hpc7 dec_3666
      (Or.inr ⟨hword_br, rfl⟩)
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_addi_nat_ex (idx := 3667) (rd := .x10) (off := 0) (by decide) hpc8 dec_3667
      ((hr8 .x22).trans ((hkeep7 .x22 (by decide) (by decide) (by decide) (by decide)).trans hx22)) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx10_9
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_addi_nat_ex (idx := 3668) (rd := .x11) (off := 0) (by decide) hpc9 dec_3668
      ((hr9 .x9 (by decide)).trans ((hr8 .x9).trans ((hkeep7 .x9 (by decide) (by decide) (by decide) (by decide)).trans hx9))) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_10
    obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (idx := 3669) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc10 dec_3669
      (pc_jal_bwd (idx := 3669) (off := 2082840) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm11s : s11.mem = s.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))
    have hkeep11 : ∀ r, r ≠ .x1 → r ≠ .x4 → r ≠ .x10 → r ≠ .x11 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → s11.getReg r = s.getReg r :=
      fun r h1 h4 h10 h11 h14 h15 h28 =>
        (hr11 r h1).trans ((hr10 r h11).trans ((hr9 r h10).trans ((hr8 r).trans (hkeep7 r h4 h14 h15 h28))))
    have hx14_11 : s11.getReg .x14 = BitVec.ofNat 64 word :=
      (hr11 .x14 (by decide)).trans ((hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans ((hr8 .x14).trans ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans hx14_5)))))
    have hx15_11 : s11.getReg .x15 = BitVec.ofNat 64 bit :=
      (hr11 .x15 (by decide)).trans ((hr10 .x15 (by decide)).trans ((hr9 .x15 (by decide)).trans ((hr8 .x15).trans ((hr7 .x15 (by decide)).trans hx15_6))))
    obtain ⟨s12, r12, hpc12, hreg12, hmem12, hz12⟩ := run_bi_zero hs0_ok (by decide) (by decide) hpc11 hx1_11
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans hx10_9)) ((hr11 .x11 (by decide)).trans hx11_10)
    have hrun11 : GuardedRunsLe regions s s11 11 11 :=
      (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
        (GuardedRunsLe.of_exact r11)).mono (by decide) (by decide)
    -- 3670..3678 -> 3679: write 1 or 2 limbs into slot 0
    have hz12_limbs : ∀ j < FP_ENUM_L_W, (rdW s12 (elay.slot 0 + 8 * j)).toNat = 0 := by
      intro j hj
      have h0 := Finset.sum_eq_zero_iff.mp hz12 j (Finset.mem_range.mpr hj)
      have hpos : 0 < 2 ^ (64 * j) := by positivity
      exact (Nat.mul_eq_zero.mp h0).resolve_right (Nat.ne_of_gt hpos)
    obtain ⟨s13, r13, hpc13, hm13, hx5_13, hr13⟩ := step_slli_nat_ex (idx := 3670) (sh := 3) (by decide) hpc12 dec_3670
      ((hreg12 .x14 (by decide)).trans hx14_11) (by decide) (by decide) (by omega) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_add_nat_ex (idx := 3671) (by decide) hpc13 dec_3671
      ((hr13 .x22 (by decide)).trans ((hreg12 .x22 (by decide)).trans ((hkeep11 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22)))
      hx5_13 (by decide)
    have hmul8 : word * 2 ^ 3 = 8 * word := by ring
    rw [hmul8] at hx5_14
    obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_sll_nat_ex (idx := 3672) (by decide) hpc14 dec_3672
      ((hr14 .x2 (by decide)).trans ((hr13 .x2 (by decide)).trans ((hreg12 .x2 (by decide)).trans ((hkeep11 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2))))
      ((hr14 .x15 (by decide)).trans ((hr13 .x15 (by decide)).trans ((hreg12 .x15 (by decide)).trans hx15_11)))
      hbit_lt (by decide)
    have hw_lo := hs0_ok.word (show word < FP_ENUM_L_W by omega)
    have hw_hi := hs0_ok.word hword_lt
    have hs0_lt64 := hs0_ok.lt_pow64
    obtain ⟨s16, r16, hpc16, hwr16, hfr16, hr16⟩ := step_sd_ex (idx := 3673) (addr := elay.slot 0 + 8 * word) (by decide) hpc15 dec_3673
      (by rw [hr15 .x5 (by decide), hx5_14, sext12_zero, BitVec.add_zero]) hw_lo.1 hw_lo.2.1 hw_lo.2.2
    have hrun16 : GuardedRunsLe regions s12 s16 4 4 :=
      ((((GuardedRunsLe.of_exact r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo
        (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).mono (by decide) (by decide)
    have hkeep16 : ∀ r, r ≠ .x5 → r ≠ .x6 → s16.getReg r = s12.getReg r := fun r h5 h6 =>
      (hr16 r).trans ((hr15 r h6).trans ((hr14 r h5).trans (hr13 r h5)))
    have hm15_12 : s15.mem = s12.mem := hm15.trans (hm14.trans hm13)
    have hmem16_12 : MemExcept s12 s16 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 8 * FP_ENUM_L_W)) := fun addr ha hnot => by
      have hne : addr ≠ elay.slot 0 + 8 * word := fun heq => hnot ⟨by omega, by omega⟩
      rw [hfr16 addr ha hne, rdW_of_mem_eq hm15_12]
    have hs16_wr : rdW s16 (elay.slot 0 + 8 * word) = BitVec.ofNat 64 (outM * 2 ^ bit) := by
      rw [hwr16, hx6_15]
    have hwrite_tail : ∃ s17 : State, GuardedRunsLe regions s16 s17 5 5 ∧
        s17.pc = BitVec.ofNat 64 (4096 + 4 * 3679) ∧
        (∀ r, r ≠ .x6 → r ≠ .x7 → s17.getReg r = s16.getReg r) ∧
        MemExcept s12 s17 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 8 * FP_ENUM_L_W)) ∧
        getU s17 (elay.slot 0) FP_ENUM_L_W = outM * 2 ^ sh := by
      by_cases hb0 : bit = 0
      · obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_beq_ex (idx := 3674) (target := 3679) (by decide) hpc16 dec_3674
          (Or.inl ⟨by rw [hkeep16 .x15 (by decide) (by decide), hreg12 .x15 (by decide), hx15_11, hb0, getReg_x0],
            pc_branch_fwd (idx := 3674) (off := 20) (target := 3679) (by decide) (by decide)⟩)
        have hgetU : getU s17 (elay.slot 0) FP_ENUM_L_W = outM * 2 ^ sh := by
          rw [show sh = 64 * word + bit from (Nat.div_add_mod sh 64).symm]
          refine getU_two_limb_write hword_lt hbit_lt (by omega) ?_ ?_ ?_
          · rw [rdW_of_mem_eq hm17, hs16_wr]; simp
          · rw [if_pos hb0, rdW_of_mem_eq hm17, hfr16 _ (by omega) (by omega), rdW_of_mem_eq hm15_12, hz12_limbs _ hword_lt]
          · intro j hj hne1 hne2
            rw [rdW_of_mem_eq hm17, hfr16 _ (by omega) (by omega), rdW_of_mem_eq hm15_12, hz12_limbs j hj]
        exact ⟨s17, (GuardedRunsLe.of_exact r17).mono (by decide) (by decide), hpc17, fun r _ _ => hr17 r,
          hmem16_12.trans (MemExcept.of_mem_eq hm17 _), hgetU⟩
      · have hb_ne : s16.getReg .x15 ≠ s16.getReg .x0 := by
          rw [hkeep16 .x15 (by decide) (by decide), hreg12 .x15 (by decide), hx15_11, getReg_x0]
          intro hc; have htn := congrArg BitVec.toNat hc
          rw [bv64_toNat_eq (by omega)] at htn; simp at htn; omega
        obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_beq_ex (idx := 3674) (target := 3675) (by decide) hpc16 dec_3674
          (Or.inr ⟨hb_ne, rfl⟩)
        obtain ⟨s18, r18, hpc18, hm18, hx7_18, hr18⟩ := step_li_nat_ex (idx := 3675) (rd := .x7) (rd_nat := 64) (by decide) hpc17 dec_3675 (by decide) (by decide) (by decide)
        obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_sub_nat_ex (idx := 3676) (by decide) hpc18 dec_3676 hx7_18
          ((hr18 .x15 (by decide)).trans ((hr17 .x15).trans ((hkeep16 .x15 (by decide) (by decide)).trans ((hreg12 .x15 (by decide)).trans hx15_11))))
          (by omega) (by decide) (by decide)
        obtain ⟨s20, r20, hpc20, hm20, hx6_20, hr20⟩ := step_srl_nat_ex (idx := 3677) (by decide) hpc19 dec_3677
          ((hr19 .x2 (by decide)).trans ((hr18 .x2 (by decide)).trans ((hr17 .x2).trans ((hkeep16 .x2 (by decide) (by decide)).trans ((hreg12 .x2 (by decide)).trans ((hkeep11 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2))))))
          hx7_19 (by omega) (by omega) (by decide)
        have haddr8 : elay.slot 0 + 8 * word + 8 = elay.slot 0 + 8 * (word + 1) := by omega
        obtain ⟨s21, r21, hpc21, hwr21, hfr21, hr21⟩ := step_sd_ex (idx := 3678) (addr := elay.slot 0 + 8 * (word + 1)) (by decide) hpc20 dec_3678
          (by rw [hr20 .x5 (by decide), hr19 .x5 (by decide), hr18 .x5 (by decide), hr17 .x5, hr16 .x5, hr15 .x5 (by decide), hx5_14,
                  show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide), haddr8])
          hw_hi.1 hw_hi.2.1 hw_hi.2.2
        have hm20_16 : s20.mem = s16.mem := hm20.trans (hm19.trans (hm18.trans hm17))
        have hmem21_12 : MemExcept s12 s21 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 8 * FP_ENUM_L_W)) :=
          hmem16_12.trans fun addr ha hnot => by
            have hne : addr ≠ elay.slot 0 + 8 * (word + 1) := fun heq => hnot ⟨by omega, by omega⟩
            rw [hfr21 addr ha hne, rdW_of_mem_eq hm20_16]
        have hgetU : getU s21 (elay.slot 0) FP_ENUM_L_W = outM * 2 ^ sh := by
          rw [show sh = 64 * word + bit from (Nat.div_add_mod sh 64).symm]
          refine getU_two_limb_write hword_lt hbit_lt (by omega) ?_ ?_ ?_
          · rw [hfr21 _ (by omega) (by omega), rdW_of_mem_eq hm20_16, hs16_wr]; simp
          · rw [if_neg hb0, hwr21, hx6_20, bv64_toNat_eq (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
          · intro j hj hne1 hne2
            rw [hfr21 _ (by omega) (by omega), rdW_of_mem_eq hm20_16, hfr16 _ (by omega) (by omega), rdW_of_mem_eq hm15_12, hz12_limbs j hj]
        exact ⟨s21, (((((GuardedRunsLe.of_exact r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo
            (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
            (GuardedRunsLe.of_exact r21)).mono (by decide) (by decide),
          hpc21, fun r h6 h7 => (hr21 r).trans ((hr20 r h6).trans ((hr19 r h7).trans ((hr18 r h7).trans (hr17 r)))),
          hmem21_12, hgetU⟩
    obtain ⟨s17, r17, hpc17, hr17, hmem17_12, hs0_17⟩ := hwrite_tail
    have hmem17_s : MemExcept s s17 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 8 * FP_ENUM_L_W)) :=
      (MemExcept.of_mem_eq hm11s _).trans ((MemExcept.of_memOnlyIn_range hmem12).trans hmem17_12)
    have hkeep17 : ∀ r, r ≠ .x1 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s17.getReg r = s.getReg r :=
      fun r h1 h4 h5 h6 h7 h10 h11 h14 h15 h28 h29 h30 h31 =>
        (hr17 r h6 h7).trans ((hkeep16 r h5 h6).trans ((hreg12 r ⟨h5, h6, h7, h28, h29, h30, h31⟩).trans (hkeep11 r h1 h4 h10 h11 h14 h15 h28)))
    -- 3679..3684: bi_cmp_u(slot 0, rem0Addr, FP_ENUM_L_W)
    have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
    have he14 := elay.ehdr_ok.toRead.word (show 14 < 16 by decide)
    have hs240_lt64 : elay.sb + 240 < 2 ^ 64 := lt_of_lt_of_le (by omega) hs0_lt64
    have he14_lt64 : elay.eb + 112 < 2 ^ 64 := lt_of_lt_of_le (by omega) elay.rem0_ok.lt_pow64
    obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_ld_ex (idx := 3679) (addr := elay.sb + 240) (by decide) hpc17 dec_3679
      (by rw [hkeep17 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx14_19, hr19⟩ := step_ld_ex (idx := 3680) (addr := elay.eb + 112) (by decide) hpc18 dec_3680
      (by rw [hx5_18, hmem17_s _ hs240_lt64 (fun h => by unfold InRange at h; omega), hs240_val,
              show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
      he14.1 he14.2.1 he14.2.2 (by decide)
    have hx14_19v : s19.getReg .x14 = BitVec.ofNat 64 elay.rem0Addr := by
      rw [hx14_19, rdW_of_mem_eq hm18, hmem17_s _ he14_lt64 (fun h => by unfold InRange at h; omega), he14_val]
    obtain ⟨s20, r20, hpc20, hm20, hx10_20, hr20⟩ := step_addi_nat_ex (idx := 3681) (rd := .x10) (off := 0) (by decide) hpc19 dec_3681
      ((hr19 .x22 (by decide)).trans ((hr18 .x22 (by decide)).trans ((hkeep17 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22))) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx10_20
    obtain ⟨s21, r21, hpc21, hm21, hx11_21, hr21⟩ := step_addi_nat_ex (idx := 3682) (rd := .x11) (off := 0) (by decide) hpc20 dec_3682
      ((hr20 .x14 (by decide)).trans hx14_19v) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_21
    obtain ⟨s22, r22, hpc22, hm22, hx12_22, hr22⟩ := step_addi_nat_ex (idx := 3683) (rd := .x12) (off := 0) (by decide) hpc21 dec_3683
      ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans
        ((hkeep17 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9))))) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx12_22
    obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (idx := 3684) (target := lbl_bi_cmp_u) (rd := .x1) (by decide) hpc22 dec_3684
      (pc_jal_bwd (idx := 3684) (off := 2083244) (target := 207) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm23_17 : s23.mem = s17.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18))))
    have hrun23 : GuardedRunsLe regions s17 s23 6 6 :=
      ((((((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo
        (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).mono (by decide) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hreg24, hx10_24⟩ := run_bi_cmp_u hs0_ok.toRead elay.rem0_ok.toRead (by decide) (by decide)
      hpc23 hx1_23 ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans hx10_20)))
      ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans hx11_21)) ((hr23 .x12 (by decide)).trans hx12_22)
    have hU0_23 : getU s23 (elay.slot 0) FP_ENUM_L_W = outM * 2 ^ sh := by rw [ce_getU_of_mem_eq hm23_17, hs0_17]
    have hUr0_23 : getU s23 elay.rem0Addr FP_ENUM_L_W = rem0Val := by
      rw [ce_getU_of_mem_eq hm23_17, hmem17_s.getU_eq elay.rem0_ok.lt_pow64 (fun w hw h => by unfold InRange at h; omega), hrem0_val]
    rw [hU0_23, hUr0_23] at hx10_24
    have hkeep24 : ∀ r, r ≠ .x1 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x14 → r ≠ .x15 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s24.getReg r = s.getReg r :=
      fun r h1 h4 h5 h6 h7 h10 h11 h12 h14 h15 h28 h29 h30 h31 =>
        (hreg24 r ⟨h5, h6, h7, h28, h29, h30, h31⟩ h10).trans ((hr23 r h1).trans ((hr22 r h12).trans ((hr21 r h11).trans
          ((hr20 r h10).trans ((hr19 r h14).trans ((hr18 r h5).trans (hkeep17 r h1 h4 h5 h6 h7 h10 h11 h14 h15 h28 h29 h30 h31)))))))
    have hrun_pre24 : GuardedRunsLe regions s s24 (26 + (3 + 6 * FP_ENUM_L_W) + (4 + 10 * FP_ENUM_L_W)) (26 + (3 + 6 * FP_ENUM_L_W) + (4 + 10 * FP_ENUM_L_W)) :=
      (((((hrun11.thenDo r12).thenDo hrun16).thenDo r17).thenDo hrun23).thenDo r24).mono (by omega) (by omega)
    have hmem24_s : MemExcept s s24 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 8 * FP_ENUM_L_W)) :=
      hmem17_s.trans (MemExcept.of_mem_eq (hm24.trans hm23_17) _)
    -- 3685..3690 -> ret
    by_cases hlt : outM * 2 ^ sh < rem0Val
    · rw [if_pos hlt] at hx10_24
      obtain ⟨s25, r25, hpc25, hm25, hr25⟩ := step_bge_ex (idx := 3685) (target := 3686) (by decide) hpc24 dec_3685
        (Or.inr ⟨by rw [hx10_24, getReg_x0]; decide, rfl⟩)
      have hx14_24 : s24.getReg .x14 = BitVec.ofNat 64 elay.rem0Addr :=
        (hreg24 .x14 (by decide) (by decide)).trans ((hr23 .x14 (by decide)).trans ((hr22 .x14 (by decide)).trans ((hr21 .x14 (by decide)).trans ((hr20 .x14 (by decide)).trans hx14_19v))))
      obtain ⟨s26, r26, hpc26, hm26, hx10_26, hr26⟩ := step_addi_nat_ex (idx := 3686) (rd := .x10) (off := 0) (by decide) hpc25 dec_3686
        ((hr25 .x14).trans hx14_24) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at hx10_26
      obtain ⟨s27, r27, hpc27, hm27, hx11_27, hr27⟩ := step_addi_nat_ex (idx := 3687) (rd := .x11) (off := 0) (by decide) hpc26 dec_3687
        ((hr26 .x22 (by decide)).trans ((hr25 .x22).trans ((hkeep24 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22))) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at hx11_27
      obtain ⟨s28, r28, hpc28, hm28, hx12_28, hr28⟩ := step_addi_nat_ex (idx := 3688) (rd := .x12) (off := 0) (by decide) hpc27 dec_3688
        ((hr27 .x9 (by decide)).trans ((hr26 .x9 (by decide)).trans ((hr25 .x9).trans ((hkeep24 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9)))) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at hx12_28
      obtain ⟨s29, r29, hpc29, hm29, hx1_29, hr29⟩ := step_jal_ex (idx := 3689) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc28 dec_3689
        (pc_jal_bwd (idx := 3689) (off := 2082792) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
      have hm29_24 : s29.mem = s24.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))
      obtain ⟨s30, r30, hpc30, hreg30, hmem30, hcp30, _⟩ := run_bi_copy elay.rem0_ok hs0_ok.toRead
        (Or.inr (Or.inr hdisj_s0_r0)) (by decide) (by decide) hpc29 hx1_29
        ((hr29 .x10 (by decide)).trans ((hr28 .x10 (by decide)).trans ((hr27 .x10 (by decide)).trans hx10_26)))
        ((hr29 .x11 (by decide)).trans ((hr28 .x11 (by decide)).trans hx11_27)) ((hr29 .x12 (by decide)).trans hx12_28)
      obtain ⟨s31, r31, hpc31, hm31, hr31⟩ := step_jalr_reg_ex (idx := 3690) (target := ret) (by decide) hpc30 dec_3690
        ((hreg30 .x3 (by decide)).trans ((hr29 .x3 (by decide)).trans ((hr28 .x3 (by decide)).trans ((hr27 .x3 (by decide)).trans
          ((hr26 .x3 (by decide)).trans ((hr25 .x3).trans ((hkeep24 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx3))))))) hret
      have hrun_post : GuardedRunsLe regions s24 s31 (6 + (3 + 8 * FP_ENUM_L_W)) (6 + (3 + 8 * FP_ENUM_L_W)) :=
        (((((((GuardedRunsLe.of_exact r25).thenDo (GuardedRunsLe.of_exact r26)).thenDo
          (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
          (GuardedRunsLe.of_exact r29)).thenDo r30).thenDo (GuardedRunsLe.of_exact r31)).mono (by omega) (by omega)
      refine ⟨s31, (hrun_pre24.thenDo hrun_post).mono (by omega) (by omega), hpc31,
        hkeep_list fun r h1 h4 h5 h6 h7 h10 h11 h12 h14 h15 h28 h29 h30 h31 =>
          (hr31 r).trans ((hreg30 r ⟨h5, h6, h7, h28, h29, h30, h31⟩).trans ((hr29 r h1).trans ((hr28 r h12).trans
            ((hr27 r h11).trans ((hr26 r h10).trans ((hr25 r).trans (hkeep24 r h1 h4 h5 h6 h7 h10 h11 h12 h14 h15 h28 h29 h30 h31))))))),
        ((hmem24_s.mono fun _ => Or.inl).trans (MemExcept.of_mem_eq hm29_24 _)).trans
          (((MemExcept.of_memOnlyIn_range hmem30).mono fun _ => Or.inr).trans (MemExcept.of_mem_eq hm31 _)),
        ?_⟩
      rw [ce_getU_of_mem_eq hm31, hcp30, ce_getU_of_mem_eq (hm29_24.trans (hm24.trans hm23_17)), hs0_17, if_neg hM_ne, Nat.min_eq_right (le_of_lt hlt)]
    · rw [if_neg hlt] at hx10_24
      have hge0 : BitVec.slt (s24.getReg .x10) (s24.getReg .x0) ≠ true := by
        rw [hx10_24, getReg_x0]; split_ifs <;> decide
      obtain ⟨s25, r25, hpc25, hm25, hr25⟩ := step_bge_ex (idx := 3685) (target := 3690) (by decide) hpc24 dec_3685
        (Or.inl ⟨hge0, pc_branch_fwd (idx := 3685) (off := 20) (target := 3690) (by decide) (by decide)⟩)
      obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_jalr_reg_ex (idx := 3690) (target := ret) (by decide) hpc25 dec_3690
        ((hr25 .x3).trans ((hkeep24 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx3)) hret
      refine ⟨s26, ((hrun_pre24.thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).mono (by omega) (by omega), hpc26,
        hkeep_list fun r h1 h4 h5 h6 h7 h10 h11 h12 h14 h15 h28 h29 h30 h31 =>
          (hr26 r).trans ((hr25 r).trans (hkeep24 r h1 h4 h5 h6 h7 h10 h11 h12 h14 h15 h28 h29 h30 h31)),
        (hmem24_s.mono fun _ => Or.inl).trans (MemExcept.of_mem_eq (hm26.trans hm25) _), ?_⟩
      rw [ce_getU_of_mem_eq (hm26.trans (hm25.trans hm24)), hUr0_23, if_neg hM_ne, Nat.min_eq_left (Nat.le_of_not_lt hlt)]

/-- Verified end-to-end execution of `lbl_ce_clamp` (`PC 3543..3690 → ret`).
Computes `rem0Addr := fpRem0 (D a)` and clamps it by the minimum certified 6-bit fixed-point
multi-prefix Cohn–Elkies candidate over all prefixes `m ∈ [2, q]`. -/
theorem run_ce_clamp {regions : MemoryRegions} {k a q ret : Nat}
    {elay : EnumLocLayout regions k} {s : State} {D : Nat → Int}
    (hq_pos : 1 ≤ q) (hq_le : q ≤ FP_MAX_Q) (haq_le : a + q ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hD_bounds : ∀ j < q, (2 : Int) ^ 64 ≤ D (a + j) ∧ D (a + j) < (2 : Int) ^ (64 * (FP_ENUM_L_W - 1)))
    (hDa_mul : 1001 * D a < 2 ^ (64 * FP_ENUM_L_W - 1))
    (hs4_val : getS s (elay.slot 4) FP_ENUM_L_W = (1001 * D a) / 1000)
    (hs20_val : getS s (elay.slot 20) FP_ENUM_L_W = 1)
    (hD_mem : ∀ j < q, getS s (elay.dAddr (a + j)) FP_ENUM_L_W = D (a + j))
    (hs240_val : rdW s (elay.sb + 240) = BitVec.ofNat 64 elay.eb)
    (he1_val : rdW s (elay.eb + 8) = BitVec.ofNat 64 a)
    (he6_val : rdW s (elay.eb + 48) = BitVec.ofNat 64 q)
    (he14_val : rdW s (elay.eb + 112) = BitVec.ofNat 64 elay.rem0Addr)
    (hregs : FPRegsLoc elay s)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ce_clamp))
    (hx1 : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 elay.rem0Addr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (elay.slot 4))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (elay.slot 20))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 FP_ENUM_L_W) :
    ∃ sf : State, ∃ R0 : Int,
      GuardedRunsLe regions s sf (cyCeClamp q) (cyCeClamp q) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, r ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) →
        sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun addr =>
        InRange addr (elay.slot 0) (elay.slot 0 + 8 * FP_ENUM_L_W) ∨
        InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_ENUM_L_W)) ∧
      getS sf elay.rem0Addr FP_ENUM_L_W = R0 ∧
      0 < R0 ∧ R0 ≤ fpRem0 (D a) ∧
      (∀ m, 2 ≤ m → m ≤ q →
        (R0 : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
          (∏ j ∈ Finset.range m, (D (a + j) : ℝ)) ^ ((1 : ℝ) / (m : ℝ))) ∧
      (R0 = fpRem0 (D a) ∨
        ∃ m0, 2 ≤ m0 ∧ m0 ≤ q ∧
          (1012 / 1000 : ℝ) * (gammaBarRatCE160 m0 : ℝ) *
            (∏ j ∈ Finset.range m0, (D (a + j) : ℝ)) ^ ((1 : ℝ) / (m0 : ℝ)) ≤ (R0 : ℝ)) := by
  have hDa_mul_box : Unit → 1001 * D a < 2 ^ (64 * FP_ENUM_L_W - 1) := fun _ => hDa_mul
  clear hDa_mul
  have hLW : FP_ENUM_L_W = 8 := rfl
  have hFPQ : FP_MAX_Q = 160 := rfl
  have hs0_ok : BufOk regions (elay.slot 0) FP_ENUM_L_W true := by
    have h := elay.slot_ok (idx := 0) (w := 1) (by decide); rwa [Nat.one_mul] at h
  have hs4_ok : BufOk regions (elay.slot 4) FP_ENUM_L_W true := by
    have h := elay.slot_ok (idx := 4) (w := 1) (by decide); rwa [Nat.one_mul] at h
  have hs20_ok : BufOk regions (elay.slot 20) FP_ENUM_L_W true := by
    have h := elay.slot_ok (idx := 20) (w := 1) (by decide); rwa [Nat.one_mul] at h
  -- Non-overlap inequalities from EnumLocLayout
  have hslot_le_eb : ∀ idx, idx < 21 → elay.slot idx + 8 * FP_ENUM_L_W ≤ elay.eb := by
    intro idx hidx
    have hmul : idx * (8 * FP_ENUM_L_W) + 8 * FP_ENUM_L_W ≤ 21 * (8 * FP_ENUM_L_W) := by
      have h1 : idx * (8 * FP_ENUM_L_W) + 8 * FP_ENUM_L_W = (idx + 1) * (8 * FP_ENUM_L_W) := by ring
      rw [h1]; exact Nat.mul_le_mul_right _ (by omega)
    have h20 := elay.slot20_le_eb
    simp only [EnumLocLayout.slot] at h20 ⊢
    omega
  have heb_le_r0 : elay.eb + 128 ≤ elay.rem0Addr := by
    simp only [EnumLocLayout.rem0Addr, EnumLocLayout.bestRemAddr, EnumLocLayout.remBase, EnumLocLayout.nzBase,
      EnumLocLayout.hiBase, EnumLocLayout.bestXBase, EnumLocLayout.xBase]; omega
  have hdisj_s0_r0 : elay.slot 0 + 8 * FP_ENUM_L_W ≤ elay.rem0Addr := le_trans (hslot_le_eb 0 (by decide)) (by omega)
  have hdisj_s4_r0 : elay.slot 4 + 8 * FP_ENUM_L_W ≤ elay.rem0Addr := le_trans (hslot_le_eb 4 (by decide)) (by omega)
  have hdisj_s20_r0 : elay.slot 20 + 8 * FP_ENUM_L_W ≤ elay.rem0Addr := le_trans (hslot_le_eb 20 (by decide)) (by omega)
  have hs240_lt_s0 : elay.sb + 240 < elay.slot 0 := by
    have htb := elay.htb_eq; simp only [EnumLocLayout.slot]; omega
  have hd_le_eb : ∀ j < q, elay.dAddr (a + j) + 8 * FP_ENUM_L_W ≤ elay.eb := by
    intro j hj
    have hmu := elay.dBase_le_muBase
    have hqN := elay.hqN
    simp only [EnumLocLayout.eb, EnumLocLayout.dAddr]
    have hstep : (a + j) * (8 * FP_ENUM_L_W) + 8 * FP_ENUM_L_W = (a + j + 1) * (8 * FP_ENUM_L_W) := by ring
    have hmul : (a + j + 1) * (8 * FP_ENUM_L_W) ≤ FP_MAX_Q * (8 * FP_ENUM_L_W) := Nat.mul_le_mul_right _ (by omega)
    omega
  -- 3543..3544: save x1 in x3, call bi_add(rem0Addr, slot 4, slot 20, FP_ENUM_L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx3_1, hr1⟩ := step_addi_nat_ex (idx := 3543) (rd := .x3) (off := 0)
    (by decide) hpc dec_3543 hx1 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx3_1
  obtain ⟨s2, r2, hpc2, hm2, hx1_2, hr2⟩ := step_jal_ex (idx := 3544) (target := lbl_bi_add) (rd := .x1)
    (by decide) hpc1 dec_3544
    (pc_jal_bwd (idx := 3544) (off := 2083508) (target := 133) (by decide) (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨s3, r3, hpc3, hreg3, hmem3, hadd3⟩ := run_bi_add elay.rem0_ok hs4_ok.toRead hs20_ok.toRead
    (Or.inr (Or.inr hdisj_s4_r0)) (Or.inr (Or.inr hdisj_s20_r0)) (by decide) (by decide) hpc2 hx1_2
    ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))
    ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))
    ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))
    ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))
  have hm2s : s2.mem = s.mem := hm2.trans hm1
  have hmem3_s : MemExcept s s3 (fun addr => InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_ENUM_L_W)) :=
    (MemExcept.of_mem_eq hm2s _).trans (MemExcept.of_memOnlyIn_range hmem3)
  have hDa_pos : 0 < D a := lt_of_lt_of_le (pow_pos (by decide : (0 : Int) < 2) 64) (hD_bounds 0 hq_pos).1
  have hDa_ge2 : 2 ≤ D a := le_trans (by norm_num : (2 : Int) ≤ 2 ^ 64) (hD_bounds 0 hq_pos).1
  have h1001_nn : (0 : Int) ≤ 1001 * D a := mul_nonneg (by decide) (le_of_lt hDa_pos)
  have hq1001_nn : (0 : Int) ≤ (1001 * D a) / 1000 := Int.ediv_nonneg h1001_nn (by decide)
  have hrem0_pos : 0 < fpRem0 (D a) := add_pos_of_nonneg_of_pos hq1001_nn zero_lt_one
  have hrem0_lt_box : Unit → fpRem0 (D a) < 2 ^ (64 * FP_ENUM_L_W - 1) := fun _ => by
    unfold fpRem0
    have hle : (1001 * D a) / 1000 + 1 ≤ 1001 * D a := by
      have h1 : 1000 * ((1001 * D a) / 1000) ≤ 1001 * D a := by
        have hdm := Int.mul_ediv_add_emod (1001 * D a) 1000
        have hmod := Int.emod_nonneg (1001 * D a) (by decide : (1000 : Int) ≠ 0)
        linarith
      have h2 : 2002 ≤ 1001 * D a := by linarith
      linarith
    exact lt_of_le_of_lt hle (hDa_mul_box ())
  have hrem0_3S : getS s3 elay.rem0Addr FP_ENUM_L_W = fpRem0 (D a) := by
    have h4 : getS s2 (elay.slot 4) FP_ENUM_L_W = (1001 * D a) / 1000 := by rw [getS_of_mem_eq hm2s, hs4_val]
    have h20 : getS s2 (elay.slot 20) FP_ENUM_L_W = 1 := by rw [getS_of_mem_eq hm2s, hs20_val]
    have hlo : -((2 : Int) ^ (64 * FP_ENUM_L_W - 1)) ≤ getS s2 (elay.slot 4) FP_ENUM_L_W + getS s2 (elay.slot 20) FP_ENUM_L_W := by
      rw [h4, h20]
      exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide : (0 : Int) ≤ 2) _)) (le_of_lt hrem0_pos)
    have hhi : getS s2 (elay.slot 4) FP_ENUM_L_W + getS s2 (elay.slot 20) FP_ENUM_L_W < (2 : Int) ^ (64 * FP_ENUM_L_W - 1) := by
      rw [h4, h20]; exact hrem0_lt_box ()
    have hres := getS_add_of_bi_add (show 0 < FP_ENUM_L_W by decide) hadd3 hlo hhi
    rw [h4, h20] at hres; exact hres
  clear hadd3
  have hrem0_3U : (getU s3 elay.rem0Addr FP_ENUM_L_W : Int) = fpRem0 (D a) := by
    have hS := hrem0_3S; unfold getS at hS; dsimp only at hS
    split_ifs at hS with hlt
    · exact hS
    · exfalso
      have hUlt : (getU s3 elay.rem0Addr FP_ENUM_L_W : Int) < (2 : Int) ^ (64 * FP_ENUM_L_W) := by
        exact_mod_cast getU_lt_pow64 s3 elay.rem0Addr FP_ENUM_L_W
      have hneg : (getU s3 elay.rem0Addr FP_ENUM_L_W : Int) - (2 : Int) ^ (64 * FP_ENUM_L_W) < 0 := sub_neg.mpr hUlt
      push_cast at hS; rw [hS] at hneg; exact not_lt.mpr (le_of_lt hrem0_pos) hneg
  set rem0Nat : Nat := getU s3 elay.rem0Addr FP_ENUM_L_W
  have hrem0Nat_int : (rem0Nat : Int) = fpRem0 (D a) := hrem0_3U
  have hkeep3 : ∀ r, IsNotLeafTemp r → r ≠ .x1 → r ≠ .x3 → s3.getReg r = s.getReg r := fun r hl h1 h3 =>
    (hreg3 r hl).trans ((hr2 r h1).trans (hr1 r h3))
  have hx3_3 : s3.getReg .x3 = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hreg3 .x3 (by decide)).trans ((hr2 .x3 (by decide)).trans hx3_1)
  -- 3545..3554: load a, q, compute dAddr a, zero x16, x17, x2, x4
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he1 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he6 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have hs240_lt64 : elay.sb + 240 < 2 ^ 64 := lt_of_lt_of_le (by omega) hs0_ok.lt_pow64
  have he_lt64 : ∀ off < 128, elay.eb + off < 2 ^ 64 := fun off hoff => lt_of_lt_of_le (by omega) elay.rem0_ok.lt_pow64
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_ld_ex (idx := 3545) (addr := elay.sb + 240) (by decide) hpc3 dec_3545
    (by rw [hkeep3 .x21 (by decide) (by decide) (by decide), hregs.hx21,
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_4v : s4.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_4, hmem3_s _ hs240_lt64 (fun h => by unfold InRange at h; omega), hs240_val]
  obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ := step_ld_ex (idx := 3546) (addr := elay.eb + 8) (by decide) hpc4 dec_3546
    (by rw [hx5_4v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    he1.1 he1.2.1 he1.2.2 (by decide)
  have hx14_5v : s5.getReg .x14 = BitVec.ofNat 64 a := by
    rw [hx14_5, rdW_of_mem_eq hm4, hmem3_s _ (he_lt64 8 (by decide)) (fun h => by unfold InRange at h; omega), he1_val]
  obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ := step_ld_ex (idx := 3547) (addr := elay.eb + 48) (by decide) hpc5 dec_3547
    (by rw [hr5 .x5 (by decide), hx5_4v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    he6.1 he6.2.1 he6.2.2 (by decide)
  have hx15_6v : s6.getReg .x15 = BitVec.ofNat 64 q := by
    rw [hx15_6, rdW_of_mem_eq (hm5.trans hm4), hmem3_s _ (he_lt64 48 (by decide)) (fun h => by unfold InRange at h; omega), he6_val]
  obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_nop_ex (idx := 3548) (by decide) hpc6 dec_3548
  obtain ⟨s8, r8, hpc8, hm8, hx14_8, hr8⟩ := step_mul_nat_ex (idx := 3549) (by decide) hpc7 dec_3549
    ((hr7 .x14).trans ((hr6 .x14 (by decide)).trans hx14_5v))
    ((hr7 .x18).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans
      ((hkeep3 .x18 (by decide) (by decide) (by decide)).trans hregs.hx18))))) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx14_9, hr9⟩ := step_add_nat_ex (idx := 3550) (by decide) hpc8 dec_3550
    ((hr8 .x23 (by decide)).trans ((hr7 .x23).trans ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans
      ((hkeep3 .x23 (by decide) (by decide) (by decide)).trans hregs.hx23)))))) hx14_8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx16_10, hr10⟩ := step_li_nat_ex (idx := 3551) (rd := .x16) (rd_nat := 0) (by decide) hpc9 dec_3551 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx17_11, hr11⟩ := step_li_nat_ex (idx := 3552) (rd := .x17) (rd_nat := 0) (by decide) hpc10 dec_3552 (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx2_12, hr12⟩ := step_li_nat_ex (idx := 3553) (rd := .x2) (rd_nat := 0) (by decide) hpc11 dec_3553 (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx4_13, hr13⟩ := step_li_nat_ex (idx := 3554) (rd := .x4) (rd_nat := 0) (by decide) hpc12 dec_3554 (by decide) (by decide) (by decide)
  have hm13_3 : s13.mem = s3.mem :=
    hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4))))))))
  have hkeep13 : ∀ r, r ≠ .x2 → r ≠ .x4 → r ≠ .x5 → r ≠ .x14 → r ≠ .x15 → r ≠ .x16 → r ≠ .x17 → s13.getReg r = s3.getReg r :=
    fun r h2 h4 h5 h14 h15 h16 h17 =>
      (hr13 r h4).trans ((hr12 r h2).trans ((hr11 r h17).trans ((hr10 r h16).trans ((hr9 r h14).trans ((hr8 r h14).trans
        ((hr7 r).trans ((hr6 r h15).trans ((hr5 r h14).trans (hr4 r h5)))))))))
  have hrun_pre : GuardedRunsLe regions s s13 (14 + (4 + 15 * FP_ENUM_L_W)) (14 + (4 + 15 * FP_ENUM_L_W)) :=
    (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
      (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
      (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
      (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)
  -- Prepare dVal and run_ce_loop
  set dVal : Nat → Nat := fun j => (D (a + j)).toNat
  have hdVal_int : ∀ j < q, (dVal j : Int) = D (a + j) := fun j hj =>
    Int.toNat_of_nonneg (le_trans (pow_nonneg (by decide : (0 : Int) ≤ 2) 64) (hD_bounds j hj).1)
  have hdVal_bounds : ∀ j < q, 2 ^ 64 ≤ dVal j ∧ dVal j < 2 ^ (64 * (FP_ENUM_L_W - 1)) := fun j hj => by
    have ⟨h1, h2⟩ := hD_bounds j hj
    have heq := hdVal_int j hj
    rw [← heq] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hdBuf : ∀ j < q, BufOk regions (elay.dAddr a + j * (8 * FP_ENUM_L_W)) FP_ENUM_L_W false := fun j hj => by
    have haddr : elay.dAddr a + j * (8 * FP_ENUM_L_W) = elay.dAddr (a + j) := by
      simp only [EnumLocLayout.dAddr]; ring
    rw [haddr]; exact (elay.dAddr_ok (show a + j < k by omega)).toRead
  have hdMem13 : ∀ j < q, getU s13 (elay.dAddr a + j * (8 * FP_ENUM_L_W)) FP_ENUM_L_W = dVal j := fun j hj => by
    have haddr : elay.dAddr a + j * (8 * FP_ENUM_L_W) = elay.dAddr (a + j) := by
      simp only [EnumLocLayout.dAddr]; ring
    rw [haddr, ce_getU_of_mem_eq hm13_3]
    have hS : getS s3 (elay.dAddr (a + j)) FP_ENUM_L_W = D (a + j) := by
      have hok := elay.dAddr_ok (show a + j < k by omega)
      rw [hmem3_s.getS_eq hok.lt_pow64 (fun w hw h => by unfold InRange at h; have := hd_le_eb j hj; omega), hD_mem j hj]
    have hS' := hS; unfold getS at hS'; dsimp only at hS'
    have hDnn : 0 ≤ D (a + j) := le_trans (pow_nonneg (by decide : (0 : Int) ≤ 2) 64) (hD_bounds j hj).1
    split_ifs at hS' with hlt
    · have : (getU s3 (elay.dAddr (a + j)) FP_ENUM_L_W : Int) = (dVal j : Int) := by rw [hS', hdVal_int j hj]
      exact_mod_cast this
    · exfalso
      have hUlt : (getU s3 (elay.dAddr (a + j)) FP_ENUM_L_W : Int) < (2 : Int) ^ (64 * FP_ENUM_L_W) := by
        exact_mod_cast getU_lt_pow64 s3 (elay.dAddr (a + j)) FP_ENUM_L_W
      have hneg : (getU s3 (elay.dAddr (a + j)) FP_ENUM_L_W : Int) - (2 : Int) ^ (64 * FP_ENUM_L_W) < 0 := sub_neg.mpr hUlt
      push_cast at hS'; rw [hS'] at hneg; exact not_lt.mpr hDnn hneg
  have hx14_13 : s13.getReg .x14 = BitVec.ofNat 64 (elay.dAddr a + 0 * (8 * FP_ENUM_L_W)) := by
    rw [hr13 .x14 (by decide), hr12 .x14 (by decide), hr11 .x14 (by decide), hr10 .x14 (by decide), hx14_9]
    simp only [EnumLocLayout.dAddr, Nat.zero_mul, Nat.add_zero]
  obtain ⟨s14, outM, outSh, r14, hpc14, hm14, hinv14, hx2_14, hx4_14, hr14⟩ :=
    run_ce_loop hq_le hdBuf hdVal_bounds q 0 0 0 s13 (by omega) (by omega) hdMem13
      ⟨fun _ => rfl, fun h => by omega⟩ hpc13
      ((hkeep13 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep3 .x9 (by decide) (by decide) (by decide)).trans hregs.hx9))
      ((hkeep13 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep3 .x18 (by decide) (by decide) (by decide)).trans hregs.hx18))
      hx14_13
      ((hr13 .x15 (by decide)).trans ((hr12 .x15 (by decide)).trans ((hr11 .x15 (by decide)).trans ((hr10 .x15 (by decide)).trans
        ((hr9 .x15 (by decide)).trans ((hr8 .x15 (by decide)).trans ((hr7 .x15).trans hx15_6v)))))))
      ((hr13 .x16 (by decide)).trans ((hr12 .x16 (by decide)).trans ((hr11 .x16 (by decide)).trans hx16_10)))
      ((hr13 .x17 (by decide)).trans ((hr12 .x17 (by decide)).trans hx17_11))
      ((hr13 .x2 (by decide)).trans hx2_12) hx4_13
  have hm14_3 : s14.mem = s3.mem := hm14.trans hm13_3
  have hcase14 : outM = 0 ∨ (4956160 ≤ outM ∧ outM ≤ 171256220 ∧ 22 ≤ outSh ∧ outSh < 449) := by
    by_cases hq2 : q < 2
    · exact Or.inl (hinv14.1 hq2)
    · have h2 := hinv14.2 (by omega)
      exact Or.inr ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1⟩
  have hkeep14_s : ∀ r, r ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) →
      s14.getReg r = s.getReg r := fun r hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (hr14 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep13 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (hkeep3 _ (by decide) (by decide) (by decide)))
  -- 3659..3690 -> ret: epilogue
  obtain ⟨sf, r15, hpcf, hregf, hmemf, hUf⟩ :=
    run_ce_epilogue (elay := elay) (rem0Val := rem0Nat) hret hs0_ok hdisj_s0_r0 hs240_lt_s0
      ⟨le_trans (hslot_le_eb 0 (by decide)) (by omega), by omega⟩
      (by rw [ce_getU_of_mem_eq hm14_3])
      (by rw [rdW_of_mem_eq hm14_3, hmem3_s _ hs240_lt64 (fun h => by unfold InRange at h; omega), hs240_val])
      (by rw [rdW_of_mem_eq hm14_3, hmem3_s _ (he_lt64 112 (by decide)) (fun h => by unfold InRange at h; omega), he14_val])
      hcase14 hpc14 hx2_14
      ((hr14 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hkeep13 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx3_3))
      hx4_14
      ((hkeep14_s .x9 (by decide)).trans hregs.hx9)
      ((hkeep14_s .x21 (by decide)).trans hregs.hx21)
      ((hkeep14_s .x22 (by decide)).trans hregs.hx22)
  set R0Nat : Nat := if outM = 0 then rem0Nat else min rem0Nat (outM * 2 ^ (outSh - 22))
  set R0 : Int := (R0Nat : Int)
  have hR0_le_rem0 : R0Nat ≤ rem0Nat := by
    dsimp only [R0Nat]; split_ifs
    · exact le_rfl
    · exact Nat.min_le_left _ _
  have hR0_pos_nat : 0 < R0Nat := by
    have hrem0_pos_nat : 0 < rem0Nat := by
      have : (0 : Int) < (rem0Nat : Int) := hrem0Nat_int.symm ▸ hrem0_pos
      exact_mod_cast this
    dsimp only [R0Nat]; split_ifs with h0
    · exact hrem0_pos_nat
    · rcases hcase14 with hc | ⟨hM_lo, _, _, _⟩
      · exact absurd hc h0
      · exact lt_min hrem0_pos_nat (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
  have hR0_lt_pow : R0Nat < 2 ^ (64 * FP_ENUM_L_W - 1) := by
    have h1 : (rem0Nat : Int) < (2 : Int) ^ (64 * FP_ENUM_L_W - 1) := hrem0Nat_int.symm ▸ hrem0_lt_box ()
    have hrem0_lt_nat : rem0Nat < 2 ^ (64 * FP_ENUM_L_W - 1) := by exact_mod_cast h1
    exact lt_of_le_of_lt hR0_le_rem0 hrem0_lt_nat
  have hSf : getS sf elay.rem0Addr FP_ENUM_L_W = R0 := by
    unfold getS; dsimp only
    rw [hUf, if_pos hR0_lt_pow]
  -- Real-valued CE bounds from ceCandVal_spec
  set S : Nat → Nat := fun m => ∑ j ∈ Finset.range m, ceLog10 (dVal j)
  have hspec_m : ∀ m, 2 ≤ m → m ≤ q →
      (1012 / 1000 : ℝ) * (gammaBarRatCE160 m : ℝ) *
        (∏ j ∈ Finset.range m, (D (a + j) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤ (ceCandVal (S m) m : ℝ) ∧
      (ceCandVal (S m) m : ℝ) ≤ ((ceGammaNum144 m : ℝ) / 1024) * (10049 / 10000 : ℝ) *
        (∏ j ∈ Finset.range m, (D (a + j) : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
    intro m hm2 hmq
    have hprod_eq : (∏ j ∈ Finset.range m, (dVal j : ℝ)) = ∏ j ∈ Finset.range m, (D (a + j) : ℝ) :=
      Finset.prod_congr rfl fun j hj => by
        have := hdVal_int j (lt_of_lt_of_le (Finset.mem_range.mp hj) hmq)
        exact_mod_cast this
    have hsp := ceCandVal_spec (m := m) (d := dVal) hm2 (by omega)
      (fun j hj => (hdVal_bounds j (lt_of_lt_of_le hj hmq)).1)
      (fun j hj => (hdVal_bounds j (lt_of_lt_of_le hj hmq)).2)
    rw [hprod_eq] at hsp
    exact ⟨hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
  refine ⟨sf, R0, ((hrun_pre.thenDo r14).thenDo r15).mono (by unfold cyCeClamp; omega) (by unfold cyCeClamp; omega),
    hpcf, fun r hr => (hregf r hr).trans (hkeep14_s r hr),
    ((hmem3_s.mono fun _ => Or.inr).trans (MemExcept.of_mem_eq hm14_3 _)).trans hmemf,
    hSf, Nat.cast_pos.mpr hR0_pos_nat, hrem0Nat_int ▸ Int.ofNat_le.mpr hR0_le_rem0, ?_, ?_⟩
  · intro m hm2 hmq
    have h2 := hinv14.2 (by omega)
    have hM_ne : outM ≠ 0 := by omega
    have hle_nat : R0Nat ≤ ceCandVal (S m) m := by
      dsimp only [R0Nat]; rw [if_neg hM_ne]
      exact le_trans (Nat.min_le_right _ _) (h2.2.2.2.2.1 m hm2 hmq)
    have hle_R : (R0 : ℝ) ≤ (ceCandVal (S m) m : ℝ) := by
      dsimp only [R0]; push_cast; exact_mod_cast hle_nat
    exact le_trans hle_R (hspec_m m hm2 hmq).2
  · by_cases hq2 : q < 2
    · left; have h0 := hinv14.1 hq2; dsimp only [R0, R0Nat]; rw [if_pos h0]; exact hrem0Nat_int
    · have h2 := hinv14.2 (by omega)
      have hM_ne : outM ≠ 0 := by omega
      obtain ⟨m0, hm0_2, hm0_q, hm0_M, hm0_Sh⟩ := h2.2.2.2.2.2
      by_cases hmin : rem0Nat ≤ outM * 2 ^ (outSh - 22)
      · left; dsimp only [R0, R0Nat]; rw [if_neg hM_ne, Nat.min_eq_left hmin]; exact hrem0Nat_int
      · right; refine ⟨m0, hm0_2, hm0_q, ?_⟩
        have hR0_eq : R0Nat = ceCandVal (S m0) m0 := by
          dsimp only [R0Nat]; rw [if_neg hM_ne, Nat.min_eq_right (le_of_not_ge hmin), hm0_M, hm0_Sh]; rfl
        have hR0_R : (R0 : ℝ) = (ceCandVal (S m0) m0 : ℝ) := by
          dsimp only [R0]; push_cast; exact_mod_cast hR0_eq
        rw [hR0_R]; exact (hspec_m m0 hm0_2 hm0_q).1

end HermiteSVP.Gen
