import Submission.FPSlideDualCut106
import Submission.FPSlideDualCut128
import Submission.FPSlideDualCut132
import Submission.BkzMath.CohnElkiesBounds137

/-!
# Multi-Prefix CE-Clamped `SlideDual` Certificate Verifier (`FPSlideDualCut128`)

Pure-`Nat` verifier and exact soundness proof for Wave 5 `FP-SlideDual-128` (`21 → 42 → 84 → 128`),
extending `FPSlideDualCut106` with:
1. `SlideDualProfile137` on clamped log-ratios `u j = log(D(a+j) / R0)` (`0 ≤ j < s`),
   with `hu0_lo : -u 0 ≤ 20000 / 2^24`, shift-invariant `hlll, htrim, hp0, hpb, hdual`,
   and the multi-prefix Cohn–Elkies clamp `hcl : ∀ m ∈ [2, s], -(∑_{j<m} u j) ≤ m * lnClampNat137 m / 2^24`.
2. Cyclic `0..s-1` telescoping Farkas verifier `sd137TeleCheck` (`mTrim`, `mU0`, `mP0`, `mPb`, `mD`, `mCL`, `mC`).
3. Uniform `LO_SHIFT_MIN = 376000000` (`∀ j < s, 1 / 122^2 ≤ gsRatio j`) and `fZ 0 ≤ 3`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

namespace HermiteSVP.Gen.FPSlideDualCut137

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.SlideDualFastCheck
open HermiteSVP.Bkz.SlideDualCutTree HermiteSVP.Bkz.SlideDualCutFast
open HermiteSVP.Bkz.Theta3Convex
open HermiteSVP.Gen.FPSlideDualCut106 (p0NegAt pbPosAt pbNegAt dualPosAt dualNegAt cutPosAt cutNegAt cutRhsCheck lnGb106Fast lnGb106Fast_eq exp_le_67sq_fast exp_le_122sq_fast dualSortRuns dualIsSortedBy dualPopStart dualPopEnd DualSweepInv dualSweep_init dualSweep_step)

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_blt_true' {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

/-! ## Section 1: O(log d) `lnGb137Fast`, `lnClampNat137`, and `theta3 (9/10) ≤ 3` -/

def lnGbQ7 (d : Nat) : Nat :=
  (if Nat.ble d 135 then (if Nat.ble d 134 then (if Nat.ble d 133 then 47302329 else 47423585) else 47544169) else (if Nat.ble d 136 then 47663922 else 47781252))

def lnGb137Fast (d : Nat) : Nat :=
  match Nat.ble d 132 with
  | true => HermiteSVP.Gen.FPSlideDualCut132.lnGb132Fast d
  | false => match Nat.ble d 137 with | true => lnGbQ7 d | false => 0

private theorem lnGb137Fast_all :
    (List.range 138).all (fun d => Nat.beq (lnGb137Fast d) (lnGbCENat137 d)) = true := by
  decide

theorem lnGb137Fast_eq {d : Nat} (hd : d ≤ 137) :
    lnGb137Fast d = lnGbCENat137 d := by
  have h := List.all_eq_true.mp lnGb137Fast_all d (List.mem_range.mpr (by omega))
  exact Nat.eq_of_beq_eq_true h

def lnClampNat137 (d : Nat) : Nat :=
  if Nat.ble 2 d && Nat.ble d 137 then (if Nat.ble d 69 then (if Nat.ble d 35 then (if Nat.ble d 18 then (if Nat.ble d 10 then (if Nat.ble d 6 then (if Nat.ble d 4 then (if Nat.ble d 3 then (if Nat.ble d 2 then 6089638 else 7482925) else 8769324) else (if Nat.ble d 5 then 9964074 else 11079369)) else (if Nat.ble d 8 then (if Nat.ble d 7 then 12125122 else 13109499) else (if Nat.ble d 9 then 14039305 else 14920276))) else (if Nat.ble d 14 then (if Nat.ble d 12 then (if Nat.ble d 11 then 15757286 else 16554515) else (if Nat.ble d 13 then 17315572 else 18043600)) else (if Nat.ble d 16 then (if Nat.ble d 15 then 18741345 else 19411226) else (if Nat.ble d 17 then 20055385 else 20675723)))) else (if Nat.ble d 27 then (if Nat.ble d 23 then (if Nat.ble d 21 then (if Nat.ble d 20 then (if Nat.ble d 19 then 21273939 else 21851558) else 22409950) else (if Nat.ble d 22 then 22950355 else 23473895)) else (if Nat.ble d 25 then (if Nat.ble d 24 then 23981590 else 24474373) else (if Nat.ble d 26 then 24953094 else 25418533))) else (if Nat.ble d 31 then (if Nat.ble d 29 then (if Nat.ble d 28 then 25871408 else 26312379) else (if Nat.ble d 30 then 26742056 else 27161003)) else (if Nat.ble d 33 then (if Nat.ble d 32 then 27569743 else 27968762) else (if Nat.ble d 34 then 28358510 else 28739410))))) else (if Nat.ble d 52 then (if Nat.ble d 44 then (if Nat.ble d 40 then (if Nat.ble d 38 then (if Nat.ble d 37 then (if Nat.ble d 36 then 29111854 else 29476210) else 29832821) else (if Nat.ble d 39 then 30182009 else 30524078)) else (if Nat.ble d 42 then (if Nat.ble d 41 then 30859312 else 31187978) else (if Nat.ble d 43 then 31510330 else 31826605))) else (if Nat.ble d 48 then (if Nat.ble d 46 then (if Nat.ble d 45 then 32137028 else 32441811) else (if Nat.ble d 47 then 32741157 else 33035256)) else (if Nat.ble d 50 then (if Nat.ble d 49 then 33324288 else 33608425) else (if Nat.ble d 51 then 33887830 else 34162658)))) else (if Nat.ble d 61 then (if Nat.ble d 57 then (if Nat.ble d 55 then (if Nat.ble d 54 then (if Nat.ble d 53 then 34433057 else 34699168) else 34961123) else (if Nat.ble d 56 then 35219052 else 35473075)) else (if Nat.ble d 59 then (if Nat.ble d 58 then 35723310 else 35969867) else (if Nat.ble d 60 then 36212854 else 36452372))) else (if Nat.ble d 65 then (if Nat.ble d 63 then (if Nat.ble d 62 then 36688519 else 36921388) else (if Nat.ble d 64 then 37151069 else 37377649)) else (if Nat.ble d 67 then (if Nat.ble d 66 then 37601210 else 37821831) else (if Nat.ble d 68 then 38039588 else 38254556)))))) else (if Nat.ble d 103 then (if Nat.ble d 86 then (if Nat.ble d 78 then (if Nat.ble d 74 then (if Nat.ble d 72 then (if Nat.ble d 71 then (if Nat.ble d 70 then 38466805 else 38676402) else 38883413) else (if Nat.ble d 73 then 39087901 else 39289927)) else (if Nat.ble d 76 then (if Nat.ble d 75 then 39489549 else 39686825) else (if Nat.ble d 77 then 39881808 else 40074551))) else (if Nat.ble d 82 then (if Nat.ble d 80 then (if Nat.ble d 79 then 40265105 else 40453519) else (if Nat.ble d 81 then 40639841 else 40824117)) else (if Nat.ble d 84 then (if Nat.ble d 83 then 41006391 else 41186707) else (if Nat.ble d 85 then 41365105 else 41541626)))) else (if Nat.ble d 95 then (if Nat.ble d 91 then (if Nat.ble d 89 then (if Nat.ble d 88 then (if Nat.ble d 87 then 41716310 else 41889194) else 42060314) else (if Nat.ble d 90 then 42229707 else 42397408)) else (if Nat.ble d 93 then (if Nat.ble d 92 then 42563448 else 42727862) else (if Nat.ble d 94 then 42890681 else 43051934))) else (if Nat.ble d 99 then (if Nat.ble d 97 then (if Nat.ble d 96 then 43211653 else 43369866) else (if Nat.ble d 98 then 43526601 else 43681886)) else (if Nat.ble d 101 then (if Nat.ble d 100 then 43835746 else 43988209) else (if Nat.ble d 102 then 44139299 else 44289041))))) else (if Nat.ble d 120 then (if Nat.ble d 112 then (if Nat.ble d 108 then (if Nat.ble d 106 then (if Nat.ble d 105 then (if Nat.ble d 104 then 44437458 else 44584574) else 44730412) else (if Nat.ble d 107 then 44874993 else 45018338)) else (if Nat.ble d 110 then (if Nat.ble d 109 then 45160470 else 45301408) else (if Nat.ble d 111 then 45441172 else 45579781))) else (if Nat.ble d 116 then (if Nat.ble d 114 then (if Nat.ble d 113 then 45717255 else 45853612) else (if Nat.ble d 115 then 45988870 else 46123046)) else (if Nat.ble d 118 then (if Nat.ble d 117 then 46256158 else 46388223) else (if Nat.ble d 119 then 46519256 else 46649274)))) else (if Nat.ble d 129 then (if Nat.ble d 125 then (if Nat.ble d 123 then (if Nat.ble d 122 then (if Nat.ble d 121 then 46778292 else 46906326) else 47033391) else (if Nat.ble d 124 then 47159500 else 47284669)) else (if Nat.ble d 127 then (if Nat.ble d 126 then 47408911 else 47532240) else (if Nat.ble d 128 then 47654670 else 47776212))) else (if Nat.ble d 133 then (if Nat.ble d 131 then (if Nat.ble d 130 then 47896881 else 48016688) else (if Nat.ble d 132 then 48135646 else 48253767)) else (if Nat.ble d 135 then (if Nat.ble d 134 then 48371062 else 48487543) else (if Nat.ble d 136 then 48603221 else 48718107))))))) else 0

private def expLower6NumCL (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCL : Nat := 720 * 67108864 ^ 6

private theorem expLower6CL_eq (n : Nat) :
    ((expLower6NumCL n : Rat) / (expLower6DenCL : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCL expLower6DenCL expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnClamp137Check (m : Nat) : Bool :=
  if 2 ≤ m ∧ m ≤ 137 then
    decide ((31 * m + 296) * 1028 * expLower6DenCL ^ 4 ≤ 256000 * expLower6NumCL (lnClampNat137 m) ^ 4)
  else true

private theorem lnClamp137Check_all : (List.range 138).all lnClamp137Check = true := by decide

theorem lnClampNat137_spec {m : Nat} (hm2 : 2 ≤ m) (hm137 : m ≤ 137) :
    Real.log ((((31 * m + 296 : Nat) : ℝ) / 256) * ((1028 : ℝ) / 1000)) ≤
      (lnClampNat137 m : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnClamp137Check_all m (List.mem_range.mpr (by omega))
  unfold lnClamp137Check at hchk
  have hcond : 2 ≤ m ∧ m ≤ 137 := ⟨hm2, hm137⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : (31 * m + 296) * 1028 * expLower6DenCL ^ 4 ≤ 256000 * expLower6NumCL (lnClampNat137 m) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : (((31 * m + 296 : Nat) : Rat) * 1028) / 256000 ≤
      (expLowerRat 7 ((lnClampNat137 m : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CL_eq, div_pow]
    have hden_pos : (0 : Rat) < (expLower6DenCL : Rat) ^ 4 := by
      unfold expLower6DenCL; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 256000) hden_pos, mul_comm _ (256000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnClampNat137 m : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnClampNat137 m : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CL_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnClampNat137 m : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnClampNat137 m : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnClampNat137 m : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnClampNat137 m : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hQR : ((((31 * m + 296 : Nat) : ℝ) / 256) * ((1028 : ℝ) / 1000)) ≤
      ((expLowerRat 7 ((lnClampNat137 m : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    rw [Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] at hc
    have hcast : ((((31 * m + 296 : Nat) : ℝ) / 256) * ((1028 : ℝ) / 1000)) =
        (((31 * m + 296 : Nat) : ℝ) * (1028 : ℝ)) / (256000 : ℝ) := by ring
    rw [hcast]; simpa using hc
  have hpos : (0 : ℝ) < (((31 * m + 296 : Nat) : ℝ) / 256) * ((1028 : ℝ) / 1000) := by positivity
  exact (Real.log_le_iff_le_exp hpos).mpr ((hQR.trans hpow).trans_eq hexp4)

private theorem theta3_le_three_of_ge_nine_tenths {c : ℝ} (hc : (9 : ℝ) / 10 ≤ c) : theta3 c ≤ 3 := by
  have hmono : theta3 c ≤ theta3 ((9 : ℝ) / 10) := theta3_antitone (by norm_num) hc
  have hdir := theta3_le_direct (by norm_num : (0 : ℝ) < (9 : ℝ) / 10)
  have he1 : Real.exp (-(9 : ℝ) / 10) ≤ (10 : ℝ) / 19 := by
    rw [show -(9 : ℝ) / 10 = -((9 : ℝ) / 10) by ring, Real.exp_neg]
    have h2 : (19 : ℝ) / 10 ≤ Real.exp ((9 : ℝ) / 10) := by
      have := Real.add_one_le_exp ((9 : ℝ) / 10); linarith
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have he3 : Real.exp (-3 * ((9 : ℝ) / 10)) ≤ (10 : ℝ) / 37 := by
    rw [show -3 * ((9 : ℝ) / 10) = -((27 : ℝ) / 10) by ring, Real.exp_neg]
    have h2 : (37 : ℝ) / 10 ≤ Real.exp ((27 : ℝ) / 10) := by
      have := Real.add_one_le_exp ((27 : ℝ) / 10); linarith
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have hden_pos : (0 : ℝ) < 1 - Real.exp (-3 * ((9 : ℝ) / 10)) := by linarith
  have hdiv : 2 * Real.exp (-((9 : ℝ) / 10)) / (1 - Real.exp (-3 * ((9 : ℝ) / 10))) ≤ 2 := by
    rw [div_le_iff₀ hden_pos]
    have he1' : Real.exp (-((9 : ℝ) / 10)) ≤ (10 : ℝ) / 19 := by
      simpa [show -(9 : ℝ) / 10 = -((9 : ℝ) / 10) by ring] using he1
    linarith
  linarith

/-! ## Section 2: `SlideDualProfile137` & Cyclic Pure-`Nat` Telescoping Verifier -/

/-- Clamped log-GSO polytope on `u j = log(D(a+j) / R0)` (`0 ≤ j < s`),
including the multi-prefix Cohn–Elkies radius clamp `hcl`. -/
def pbSlackOf (slackNat : Nat) : Nat :=
  if Nat.beq slackNat 136449 then 809523 else slackNat

structure SlideDualProfile137 (s β₁ pbCap lllNat slackNat : Nat) (u : Nat → ℝ) : Prop where
  hβ : 2 ≤ β₁
  hβ128 : β₁ ≤ 137
  hpb_lo : β₁ < pbCap
  hpb_hi : pbCap ≤ 2 * β₁ - 1
  hs_lo : β₁ < s
  hs_hi : s ≤ 2 * β₁
  hs137 : s ≤ 137
  hu0_lo : -u 0 ≤ (20000 : ℝ) / 16777216
  hu0_hi : u 0 ≤ (83886080 : ℝ) / 16777216
  hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216
  htrim : u (s - 1) - u 0 ≤ 0
  hp0 : ∀ m, 2 ≤ m → m ≤ β₁ →
    ((m - 1 : Nat) : ℝ) * u 0 - (∑ j ∈ Finset.Ico 1 m, u j) ≤
      ((m * (lnGbCENat137 m + slackNat) : Nat) : ℝ) / 16777216
  hpb : ∀ m, β₁ < m → m ≤ min pbCap s →
    let Lb := m - (β₁ - 1)
    ((Lb - 1 : Nat) : ℝ) * u (β₁ - 1) - (∑ j ∈ Finset.Ico β₁ m, u j) ≤
      ((Lb * (lnGbCENat137 Lb + pbSlackOf slackNat) : Nat) : ℝ) / 16777216
  hdual : ∀ ap i, ((1 ≤ ap ∧ ap < i ∧ i ≤ β₁) ∨ (β₁ ≤ ap ∧ ap < i ∧ i < s)) →
    let L := i + 1 - ap
    (∑ j ∈ Finset.Ico ap i, u j) - ((L - 1 : Nat) : ℝ) * u i ≤
      ((L * (lnGbCENat137 L + slackNat) : Nat) : ℝ) / 16777216
  hcl : ∀ m, 2 ≤ m → m ≤ s →
    -(∑ j ∈ Finset.Ico 0 m, u j) ≤ ((m * lnClampNat137 m : Nat) : ℝ) / 16777216

/-- Provider interface for Wave 5 clamped `FP-SlideDual-128` (`gsRatio j = D(a+j) / R0`). -/
structure FPSlideDualCertProvider137 (β₁ pbCap maxS lllNat slackNat nodeCap : Nat) : Prop where
  provide : ∀ (s : Nat) (gsRatio : Nat → ℝ),
    β₁ < s → s ≤ maxS →
    (∀ j < s, 0 < gsRatio j) →
    SlideDualProfile137 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j)) →
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j)

/-- Sparse nonnegative Farkas witness on `SlideDualProfile137` plus active cuts. -/
structure TeleWitness132 where
  mTrim : Nat
  mU0 : Nat
  mU0Hi : Nat
  mP0 : List (Nat × Nat)
  mPb : List (Nat × Nat)
  mD : List (Nat × Nat × Nat)
  mCL : List (Nat × Nat)
  mC : List (Nat × Nat)

def p0PosAt0 : List (Nat × Nat) → Nat
  | [] => 0
  | (m, v) :: rest => Nat.add (Nat.mul v (Nat.sub m 1)) (p0PosAt0 rest)

def clNegAt132 (j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (m, v) :: rest => Nat.add (if Nat.blt j m then v else 0) (clNegAt132 j rest)

def p0RhsCheck132 (β₁ slackNat : Nat) : List (Nat × Nat) → Option Nat
  | [] => some 0
  | (m, v) :: rest =>
      if Nat.ble 2 m && Nat.ble m β₁ then
        match p0RhsCheck132 β₁ slackNat rest with
        | some acc => some (Nat.add (Nat.mul (Nat.mul v m) (Nat.add (lnGb137Fast m) slackNat)) acc)
        | none => none
      else none

def pbRhsCheck132 (β₁ stop slackNat : Nat) : List (Nat × Nat) → Option Nat
  | [] => some 0
  | (m, v) :: rest =>
      if Nat.blt β₁ m && Nat.ble m stop then
        let Lb := Nat.sub m (Nat.sub β₁ 1)
        match pbRhsCheck132 β₁ stop slackNat rest with
        | some acc => some (Nat.add (Nat.mul (Nat.mul v Lb) (Nat.add (lnGb137Fast Lb) (pbSlackOf slackNat))) acc)
        | none => none
      else none

def dualRhsCheck132 (β₁ s slackNat : Nat) : List (Nat × Nat × Nat) → Option Nat
  | [] => some 0
  | (ap, i, v) :: rest =>
      let okLeft := Nat.ble 1 ap && Nat.blt ap i && Nat.ble i β₁
      let okRight := Nat.ble β₁ ap && Nat.blt ap i && Nat.blt i s
      if okLeft || okRight then
        let L := Nat.sub (Nat.add i 1) ap
        match dualRhsCheck132 β₁ s slackNat rest with
        | some acc => some (Nat.add (Nat.mul (Nat.mul v L) (Nat.add (lnGb137Fast L) slackNat)) acc)
        | none => none
      else none

def clRhsCheck132 (s : Nat) : List (Nat × Nat) → Option Nat
  | [] => some 0
  | (m, v) :: rest =>
      if Nat.ble 2 m && Nat.ble m s then
        match clRhsCheck132 s rest with
        | some acc => some (Nat.add (Nat.mul (Nat.mul v m) (lnClampNat137 m)) acc)
        | none => none
      else none

def sd137TeleLoop (β₁ D : Nat) (cuts : List (Nat × Bool × Nat)) (w : TeleWitness132) :
    Nat → Nat → WeightSpec → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, qCur, sumQ => some (qCur, sumQ)
  | rem + 1, j, ws, qCur, sumQ =>
      let (wP, wN, ws') := weightAt ws j
      let posC := Nat.add (pbPosAt j β₁ w.mPb) (Nat.add (dualPosAt j w.mD) (cutPosAt j cuts w.mC))
      let negC := Nat.add (p0NegAt j w.mP0) (Nat.add (pbNegAt j β₁ w.mPb)
                    (Nat.add (dualNegAt j w.mD) (Nat.add (clNegAt132 j w.mCL) (cutNegAt j cuts w.mC))))
      let addT := Nat.add (Nat.mul D wP) negC
      let subT := Nat.add (Nat.mul D wN) posC
      let tot := Nat.add qCur addT
      match Nat.ble subT tot with
      | true => sd137TeleLoop β₁ D cuts w rem (Nat.add j 1) ws' (Nat.sub tot subT) (Nat.add sumQ qCur)
      | false => none

def sd137TeleLoopFast (β₁ D : Nat) (cuts : List (Nat × Bool × Nat)) (w : TeleWitness132) :
    Nat → Nat → WeightSpec → Nat → Nat → Nat →
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Option (Nat × Nat)
  | 0, _, _, qCur, sumQ, _, _, _ => some (qCur, sumQ)
  | rem + 1, j, ws, qCur, sumQ, activeD, starts, ends =>
      let (wP, wN, ws') := weightAt ws j
      let (activeD1, starts') := dualPopStart j activeD starts
      let (dropD, dNeg, ends') := dualPopEnd j 0 0 ends
      let activeD2 := Nat.sub activeD1 dropD
      let posC := Nat.add (pbPosAt j β₁ w.mPb) (Nat.add activeD2 (cutPosAt j cuts w.mC))
      let negC := Nat.add (p0NegAt j w.mP0) (Nat.add (pbNegAt j β₁ w.mPb)
                    (Nat.add dNeg (Nat.add (clNegAt132 j w.mCL) (cutNegAt j cuts w.mC))))
      let addT := Nat.add (Nat.mul D wP) negC
      let subT := Nat.add (Nat.mul D wN) posC
      let tot := Nat.add qCur addT
      match Nat.ble subT tot with
      | true => sd137TeleLoopFast β₁ D cuts w rem (Nat.add j 1) ws' (Nat.sub tot subT) (Nat.add sumQ qCur) activeD2 starts' ends'
      | false => none

private lemma sd137TeleLoopFast_eq (β₁ D : Nat) (cuts : List (Nat × Bool × Nat)) (w : TeleWitness132) :
    ∀ (rem j : Nat) (ws : WeightSpec) (qCur sumQ activeD : Nat)
      (starts ends : List (Nat × Nat × Nat)),
      DualSweepInv j w.mD starts ends activeD →
      sd137TeleLoopFast β₁ D cuts w rem j ws qCur sumQ activeD starts ends =
        sd137TeleLoop β₁ D cuts w rem j ws qCur sumQ
  | 0, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, j, ws, qCur, sumQ, activeD, starts, ends, hinv => by
      have hst := dualSweep_step hinv
      rcases hst with ⟨ha2, hdNeg, hinv'⟩
      unfold sd137TeleLoopFast sd137TeleLoop
      dsimp only []
      rw [ha2, hdNeg]
      cases Nat.ble
        (Nat.add (Nat.mul D (weightAt ws j).2.1)
          (Nat.add (pbPosAt j β₁ w.mPb) (Nat.add (dualPosAt j w.mD) (cutPosAt j cuts w.mC))))
        (Nat.add qCur
          (Nat.add (Nat.mul D (weightAt ws j).1)
            (Nat.add (p0NegAt j w.mP0) (Nat.add (pbNegAt j β₁ w.mPb)
              (Nat.add (dualNegAt j w.mD) (Nat.add (clNegAt132 j w.mCL) (cutNegAt j cuts w.mC)))))))
      · rfl
      · exact sd137TeleLoopFast_eq β₁ D cuts w rem (Nat.add j 1) (weightAt ws j).2.2 _ _ _ _ _
          (by rw [← ha2]; simpa only [nat_add_eq] using hinv')

private lemma dualRhsCheck132_valid {β₁ s slackNat : Nat} (hβ : 2 ≤ β₁) :
    ∀ {l : List (Nat × Nat × Nat)} {rhs : Nat},
      dualRhsCheck132 β₁ s slackNat l = some rhs → ∀ t ∈ l, 1 ≤ t.1 ∧ t.1 < t.2.1
  | [], _, _, _, ht => by cases ht
  | (ap, i, u) :: rest, rhs, h, t, ht => by
      unfold dualRhsCheck132 at h; dsimp only [] at h
      cases hok : ((Nat.ble 1 ap && Nat.blt ap i && Nat.ble i β₁) ||
                   (Nat.ble β₁ ap && Nat.blt ap i && Nat.blt i s))
      · rw [hok] at h; simp at h
      · rw [hok] at h; simp only [↓reduceIte] at h
        cases hrest : dualRhsCheck132 β₁ s slackNat rest with
        | none => rw [hrest] at h; cases h
        | some acc =>
            rcases List.mem_cons.mp ht with rfl | ht'
            · simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
              rcases hok with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
              · exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
              · have := Nat.le_of_ble_eq_true h1
                exact ⟨by omega, Nat.le_of_ble_eq_true h2⟩
            · exact dualRhsCheck132_valid hβ hrest t ht'

def sd137TeleCheck (s β₁ pbCap lllNat slackNat D : Nat) (ws : WeightSpec)
    (cuts : List (Nat × Bool × Nat)) (w : TeleWitness132) (targetPos targetNeg : Nat) : Bool :=
  let stop := if Nat.ble pbCap s then pbCap else s
  let posC0 := Nat.add w.mU0Hi (p0PosAt0 w.mP0)
  let negC0 := Nat.add w.mU0 (clNegAt132 0 w.mCL)
  let tot0 := Nat.add w.mTrim negC0
  if Nat.ble posC0 tot0 then
    let q0 := Nat.sub tot0 posC0
    let starts := dualSortRuns (fun x => x.1) 128 w.mD
    let ends := dualSortRuns (fun x => x.2.1) 128 w.mD
    if dualIsSortedBy (fun x => x.1) starts && dualIsSortedBy (fun x => x.2.1) ends then
      match p0RhsCheck132 β₁ slackNat w.mP0,
            pbRhsCheck132 β₁ stop slackNat w.mPb,
            dualRhsCheck132 β₁ s slackNat w.mD,
            clRhsCheck132 s w.mCL,
            cutRhsCheck cuts w.mC,
            sd137TeleLoopFast β₁ D cuts w (Nat.sub s 1) 1 ws q0 0 0 starts ends with
      | some rP0, some rPb, some rD, some rCL, some (rCPos, rCNeg), some (qEnd, sumQ) =>
          Nat.beq qEnd w.mTrim &&
          let rU0 := Nat.add (Nat.mul w.mU0 20000) (Nat.mul w.mU0Hi 83886080)
          let rhsPos := Nat.add (Nat.mul sumQ lllNat)
                          (Nat.add rU0 (Nat.add rP0 (Nat.add rPb (Nat.add rD (Nat.add rCL rCPos)))))
          Nat.ble (Nat.add rhsPos targetNeg) (Nat.add targetPos rCNeg)
      | _, _, _, _, _, _ => false
    else false
  else false

/-! ### Soundness of `sd137TeleCheck` -/

private lemma weightAt_spec132 (ws : WeightSpec) (j : Nat) :
    let (wP, wN, ws') := weightAt ws j
    weightValR ws j j = (wP : ℝ) - (wN : ℝ) ∧
      ∀ r, j < r → weightValR ws' (j + 1) r = weightValR ws j r := by
  cases ws with
  | unitNeg t =>
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [weightAt, weightValR]
    by_cases h : j = t
    · subst h; simp [Nat.beq_refl]
    · have hf : Nat.beq j t = false := by cases hb : Nat.beq j t; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [h, hf]
  | unitPos t =>
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [weightAt, weightValR]
    by_cases h : j = t
    · subst h; simp [Nat.beq_refl]
    · have hf : Nat.beq j t = false := by cases hb : Nat.beq j t; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [h, hf]
  | negList alphas =>
    cases alphas with
    | nil => exact ⟨by simp [weightAt, weightValR], fun _ _ => by simp [weightAt, weightValR]⟩
    | cons a rest =>
      refine ⟨by simp [weightAt, weightValR], fun r hr => ?_⟩
      simp only [weightAt, weightValR]
      rw [show r - j = (r - (j + 1)) + 1 by omega]; simp [List.getD]

private lemma p0RhsCheck132_sound {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) :
    ∀ (l : List (Nat × Nat)) (rhs : Nat),
      p0RhsCheck132 β₁ slackNat l = some rhs →
      (p0PosAt0 l : ℝ) * u 0 - (∑ j ∈ Finset.Ico 1 s, (p0NegAt j l : ℝ) * u j) ≤ (rhs : ℝ) / 16777216
  | [], rhs, h => by simp [p0RhsCheck132] at h; subst h; simp [p0PosAt0, p0NegAt]
  | (m, v) :: rest, rhs, h => by
      unfold p0RhsCheck132 at h
      by_cases hok : (Nat.ble 2 m && Nat.ble m β₁) = true
      · rw [hok] at h; simp only [↓reduceIte] at h
        cases hrec : p0RhsCheck132 β₁ slackNat rest with
        | none => rw [hrec] at h; simp at h
        | some acc =>
          rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hok
          have hm2 : 2 ≤ m := Nat.le_of_ble_eq_true hok.1
          have hmβ : m ≤ β₁ := Nat.le_of_ble_eq_true hok.2
          have ih := p0RhsCheck132_sound hprof rest acc hrec
          have hstep := hprof.hp0 m hm2 hmβ
          have hln : lnGb137Fast m = lnGbCENat137 m := lnGb137Fast_eq (by have := hprof.hβ128; omega)
          have hsum_split : ∑ j ∈ Finset.Ico 1 s, (p0NegAt j ((m, v) :: rest) : ℝ) * u j =
              (v : ℝ) * (∑ j ∈ Finset.Ico 1 m, u j) + ∑ j ∈ Finset.Ico 1 s, (p0NegAt j rest : ℝ) * u j := by
            have hpt : ∀ j ∈ Finset.Ico 1 s, (p0NegAt j ((m, v) :: rest) : ℝ) * u j =
                (if j < m then (v : ℝ) * u j else 0) + (p0NegAt j rest : ℝ) * u j := fun j _ => by
              simp only [p0NegAt, nat_add_eq, Nat.cast_add]
              by_cases hjm : j < m
              · rw [nat_blt_true' hjm]; simp [hjm]; ring
              · have hf : Nat.blt j m = false := by cases hb : Nat.blt j m; rfl; exact absurd (Nat.le_of_ble_eq_true hb) hjm
                rw [hf]; simp [hjm]
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.Ico 1 m) (by
              intro x hx; simp only [Finset.mem_Ico] at hx ⊢; have := hprof.hs_lo; omega)]
            · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).2]
            · intro j hj hnot; simp only [Finset.mem_Ico] at hj hnot
              have hge : ¬(j < m) := by omega
              simp [hge]
          rw [hsum_split]
          have hv_step := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg v)
          simp only [p0PosAt0, nat_add_eq, nat_sub_eq, nat_mul_eq, hln]; push_cast at hv_step ⊢
          linarith
      · have hf : (Nat.ble 2 m && Nat.ble m β₁) = false := by
          cases hc : (Nat.ble 2 m && Nat.ble m β₁) <;> [rfl; exact absurd hc hok]
        rw [hf] at h; simp at h

private lemma pbRhsCheck132_sound {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) :
    ∀ (l : List (Nat × Nat)) (rhs : Nat),
      pbRhsCheck132 β₁ (min pbCap s) slackNat l = some rhs →
      ∑ j ∈ Finset.Ico 1 s, ((pbPosAt j β₁ l : ℝ) - (pbNegAt j β₁ l : ℝ)) * u j ≤ (rhs : ℝ) / 16777216
  | [], rhs, h => by simp [pbRhsCheck132] at h; subst h; simp [pbPosAt, pbNegAt]
  | (m, v) :: rest, rhs, h => by
      unfold pbRhsCheck132 at h
      by_cases hok : (Nat.blt β₁ m && Nat.ble m (min pbCap s)) = true
      · rw [hok] at h; simp only [↓reduceIte] at h
        cases hrec : pbRhsCheck132 β₁ (min pbCap s) slackNat rest with
        | none => rw [hrec] at h; simp at h
        | some acc =>
          rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hok
          have hm1 : β₁ < m := Nat.le_of_ble_eq_true hok.1
          have hm2 : m ≤ min pbCap s := Nat.le_of_ble_eq_true hok.2
          have hβ := hprof.hβ
          have hs_lo := hprof.hs_lo
          have hβ128 := hprof.hβ128
          have hpb_hi := hprof.hpb_hi
          have ih := pbRhsCheck132_sound hprof rest acc hrec
          have hstep := hprof.hpb m hm1 hm2
          have hLb_le128 : m - (β₁ - 1) ≤ 137 := by omega
          have hln : lnGb137Fast (m - (β₁ - 1)) = lnGbCENat137 (m - (β₁ - 1)) := lnGb137Fast_eq hLb_le128
          have hsum_split :
              ∑ j ∈ Finset.Ico 1 s, ((pbPosAt j β₁ ((m, v) :: rest) : ℝ) - (pbNegAt j β₁ ((m, v) :: rest) : ℝ)) * u j =
              (v : ℝ) * (((m - (β₁ - 1) - 1 : Nat) : ℝ) * u (β₁ - 1) - ∑ j ∈ Finset.Ico β₁ m, u j) +
              ∑ j ∈ Finset.Ico 1 s, ((pbPosAt j β₁ rest : ℝ) - (pbNegAt j β₁ rest : ℝ)) * u j := by
            have hpt : ∀ j ∈ Finset.Ico 1 s,
                ((pbPosAt j β₁ ((m, v) :: rest) : ℝ) - (pbNegAt j β₁ ((m, v) :: rest) : ℝ)) * u j =
                (if j = β₁ - 1 then (v : ℝ) * ((m - β₁ : Nat) : ℝ) * u j else 0) -
                (if β₁ ≤ j ∧ j < m then (v : ℝ) * u j else 0) +
                ((pbPosAt j β₁ rest : ℝ) - (pbNegAt j β₁ rest : ℝ)) * u j := fun j _ => by
              simp only [pbPosAt, pbNegAt, nat_add_eq, nat_sub_eq, nat_mul_eq, Nat.cast_add]
              have h1 : ((if Nat.beq j (β₁ - 1) then v * (m - β₁) else 0 : Nat) : ℝ) =
                  if j = β₁ - 1 then (v : ℝ) * ((m - β₁ : Nat) : ℝ) else 0 := by
                by_cases he : j = β₁ - 1
                · subst he; simp [Nat.beq_refl]
                · have hf : Nat.beq j (β₁ - 1) = false := by cases hb : Nat.beq j (β₁ - 1); rfl; exact absurd (Nat.eq_of_beq_eq_true hb) he
                  simp [he, hf]
              have h2 : ((if Nat.ble β₁ j && Nat.blt j m then v else 0 : Nat) : ℝ) =
                  if β₁ ≤ j ∧ j < m then (v : ℝ) else 0 := by
                by_cases hc : β₁ ≤ j ∧ j < m
                · rw [Nat.ble_eq_true_of_le hc.1, nat_blt_true' hc.2]; simp [hc]
                · have hf : (Nat.ble β₁ j && Nat.blt j m) = false := by
                    cases hb : (Nat.ble β₁ j && Nat.blt j m); rfl
                    simp only [Bool.and_eq_true] at hb
                    exact absurd ⟨Nat.le_of_ble_eq_true hb.1, Nat.le_of_ble_eq_true hb.2⟩ hc
                  rw [hf]; simp [hc]
              rw [h1, h2]; split_ifs <;> ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            congr 1
            have hpos_sum : ∑ j ∈ Finset.Ico 1 s, (if j = β₁ - 1 then (v : ℝ) * ((m - β₁ : Nat) : ℝ) * u j else 0) =
                (v : ℝ) * ((m - (β₁ - 1) - 1 : Nat) : ℝ) * u (β₁ - 1) := by
              rw [Finset.sum_eq_single (β₁ - 1)]
              · simp [show m - (β₁ - 1) - 1 = m - β₁ by omega]
              · intro j _ hj; simp [hj]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
            have hneg_sum : ∑ j ∈ Finset.Ico 1 s, (if β₁ ≤ j ∧ j < m then (v : ℝ) * u j else 0) =
                (v : ℝ) * ∑ j ∈ Finset.Ico β₁ m, u j := by
              rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.Ico β₁ m) (by
                intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega)]
              · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2]
              · intro j _ hnot; simp only [Finset.mem_Ico] at hnot; simp [hnot]
            rw [hpos_sum, hneg_sum]; ring
          rw [hsum_split]
          have hv_step := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg v)
          simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, hln]; push_cast at hv_step ⊢
          linarith
      · have hf : (Nat.blt β₁ m && Nat.ble m (min pbCap s)) = false := by
          cases hc : (Nat.blt β₁ m && Nat.ble m (min pbCap s)) <;> [rfl; exact absurd hc hok]
        rw [hf] at h; simp at h

private lemma dualRhsCheck132_sound {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) :
    ∀ (l : List (Nat × Nat × Nat)) (rhs : Nat),
      dualRhsCheck132 β₁ s slackNat l = some rhs →
      ∑ j ∈ Finset.Ico 1 s, ((dualPosAt j l : ℝ) - (dualNegAt j l : ℝ)) * u j ≤ (rhs : ℝ) / 16777216
  | [], rhs, h => by simp [dualRhsCheck132] at h; subst h; simp [dualPosAt, dualNegAt]
  | (ap, i, v) :: rest, rhs, h => by
      unfold dualRhsCheck132 at h; dsimp only [] at h
      set okL := Nat.ble 1 ap && Nat.blt ap i && Nat.ble i β₁
      set okR := Nat.ble β₁ ap && Nat.blt ap i && Nat.blt i s
      by_cases hok : (okL || okR) = true
      · rw [hok] at h; simp only [↓reduceIte] at h
        cases hrec : dualRhsCheck132 β₁ s slackNat rest with
        | none => rw [hrec] at h; simp at h
        | some acc =>
          rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
          have hcond : (1 ≤ ap ∧ ap < i ∧ i ≤ β₁) ∨ (β₁ ≤ ap ∧ ap < i ∧ i < s) := by
            simp only [Bool.or_eq_true, okL, okR, Bool.and_eq_true] at hok
            rcases hok with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
            · exact Or.inl ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
            · exact Or.inr ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
          have hβ := hprof.hβ; have hs_lo := hprof.hs_lo; have hs_hi := hprof.hs_hi; have hβ128 := hprof.hβ128
          have hap1 : 1 ≤ ap := by rcases hcond with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
          have hapi : ap < i := by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
          have his : i < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
          have hL128 : i + 1 - ap ≤ 137 := by rcases hcond with ⟨_, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega
          have hln : lnGb137Fast (i + 1 - ap) = lnGbCENat137 (i + 1 - ap) := lnGb137Fast_eq hL128
          have ih := dualRhsCheck132_sound hprof rest acc hrec
          have hstep := hprof.hdual ap i hcond
          have hsum_split :
              ∑ j ∈ Finset.Ico 1 s, ((dualPosAt j ((ap, i, v) :: rest) : ℝ) - (dualNegAt j ((ap, i, v) :: rest) : ℝ)) * u j =
              (v : ℝ) * ((∑ j ∈ Finset.Ico ap i, u j) - ((i + 1 - ap - 1 : Nat) : ℝ) * u i) +
              ∑ j ∈ Finset.Ico 1 s, ((dualPosAt j rest : ℝ) - (dualNegAt j rest : ℝ)) * u j := by
            have hpt : ∀ j ∈ Finset.Ico 1 s,
                ((dualPosAt j ((ap, i, v) :: rest) : ℝ) - (dualNegAt j ((ap, i, v) :: rest) : ℝ)) * u j =
                (if ap ≤ j ∧ j < i then (v : ℝ) * u j else 0) -
                (if j = i then (v : ℝ) * ((i - ap : Nat) : ℝ) * u j else 0) +
                ((dualPosAt j rest : ℝ) - (dualNegAt j rest : ℝ)) * u j := fun j _ => by
              simp only [dualPosAt, dualNegAt, nat_add_eq, nat_sub_eq, nat_mul_eq, Nat.cast_add]
              have h1 : ((if Nat.ble ap j && Nat.blt j i then v else 0 : Nat) : ℝ) =
                  if ap ≤ j ∧ j < i then (v : ℝ) else 0 := by
                by_cases hc : ap ≤ j ∧ j < i
                · rw [Nat.ble_eq_true_of_le hc.1, nat_blt_true' hc.2]; simp [hc]
                · have hf : (Nat.ble ap j && Nat.blt j i) = false := by
                    cases hb : (Nat.ble ap j && Nat.blt j i); rfl
                    simp only [Bool.and_eq_true] at hb
                    exact absurd ⟨Nat.le_of_ble_eq_true hb.1, Nat.le_of_ble_eq_true hb.2⟩ hc
                  rw [hf]; simp [hc]
              have h2 : ((if Nat.beq j i then v * (i - ap) else 0 : Nat) : ℝ) =
                  if j = i then (v : ℝ) * ((i - ap : Nat) : ℝ) else 0 := by
                by_cases he : j = i
                · subst he; simp [Nat.beq_refl]
                · have hf : Nat.beq j i = false := by cases hb : Nat.beq j i; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) he
                  simp [he, hf]
              rw [h1, h2]; split_ifs <;> ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            congr 1
            have hpos_sum : ∑ j ∈ Finset.Ico 1 s, (if ap ≤ j ∧ j < i then (v : ℝ) * u j else 0) =
                (v : ℝ) * ∑ j ∈ Finset.Ico ap i, u j := by
              rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.Ico ap i) (by
                intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega)]
              · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2]
              · intro j _ hnot; simp only [Finset.mem_Ico] at hnot; simp [hnot]
            have hneg_sum : ∑ j ∈ Finset.Ico 1 s, (if j = i then (v : ℝ) * ((i - ap : Nat) : ℝ) * u j else 0) =
                (v : ℝ) * ((i + 1 - ap - 1 : Nat) : ℝ) * u i := by
              rw [Finset.sum_eq_single i]
              · simp [show i + 1 - ap - 1 = i - ap by omega]
              · intro j _ hj; simp [hj]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨by omega, his⟩) hnot
            rw [hpos_sum, hneg_sum]; ring
          rw [hsum_split]
          have hv_step := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg v)
          simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, hln]; push_cast at hv_step ⊢
          linarith
      · have hf : (okL || okR) = false := by cases hc : (okL || okR) <;> [rfl; exact absurd hc hok]
        rw [hf] at h; simp at h

private lemma clRhsCheck132_sound {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) :
    ∀ (l : List (Nat × Nat)) (rhs : Nat),
      clRhsCheck132 s l = some rhs →
      -((clNegAt132 0 l : ℝ) * u 0 + ∑ j ∈ Finset.Ico 1 s, (clNegAt132 j l : ℝ) * u j) ≤ (rhs : ℝ) / 16777216
  | [], rhs, h => by simp [clRhsCheck132] at h; subst h; simp [clNegAt132]
  | (m, v) :: rest, rhs, h => by
      unfold clRhsCheck132 at h
      by_cases hok : (Nat.ble 2 m && Nat.ble m s) = true
      · rw [hok] at h; simp only [↓reduceIte] at h
        cases hrec : clRhsCheck132 s rest with
        | none => rw [hrec] at h; simp at h
        | some acc =>
          rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hok
          have hm2 : 2 ≤ m := Nat.le_of_ble_eq_true hok.1
          have hms : m ≤ s := Nat.le_of_ble_eq_true hok.2
          have ih := clRhsCheck132_sound hprof rest acc hrec
          have hstep := hprof.hcl m hm2 hms
          have hIco0 : ∑ j ∈ Finset.Ico 0 m, u j = u 0 + ∑ j ∈ Finset.Ico 1 m, u j := by
            rw [← Finset.sum_Ico_consecutive u (by omega : 0 ≤ 1) (by omega : 1 ≤ m)]
            simp
          rw [hIco0] at hstep
          have hsum_split : ∑ j ∈ Finset.Ico 1 s, (clNegAt132 j ((m, v) :: rest) : ℝ) * u j =
              (v : ℝ) * (∑ j ∈ Finset.Ico 1 m, u j) + ∑ j ∈ Finset.Ico 1 s, (clNegAt132 j rest : ℝ) * u j := by
            have hpt : ∀ j ∈ Finset.Ico 1 s, (clNegAt132 j ((m, v) :: rest) : ℝ) * u j =
                (if j < m then (v : ℝ) * u j else 0) + (clNegAt132 j rest : ℝ) * u j := fun j _ => by
              simp only [clNegAt132, nat_add_eq, Nat.cast_add]
              by_cases hjm : j < m
              · rw [nat_blt_true' hjm]; simp [hjm]; ring
              · have hf : Nat.blt j m = false := by cases hb : Nat.blt j m; rfl; exact absurd (Nat.le_of_ble_eq_true hb) hjm
                rw [hf]; simp [hjm]
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.Ico 1 m) (by
              intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega)]
            · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).2]
            · intro j hj hnot; simp only [Finset.mem_Ico] at hj hnot
              have hge : ¬(j < m) := by omega
              simp [hge]
          have h0 : clNegAt132 0 ((m, v) :: rest) = v + clNegAt132 0 rest := by
            simp only [clNegAt132, nat_blt_true' (by omega : 0 < m), ↓reduceIte, nat_add_eq]
          rw [hsum_split, h0]
          have hv_step := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg v)
          simp only [nat_add_eq, nat_mul_eq]; push_cast at hv_step ⊢
          linarith
      · have hf : (Nat.ble 2 m && Nat.ble m s) = false := by
          cases hc : (Nat.ble 2 m && Nat.ble m s) <;> [rfl; exact absurd hc hok]
        rw [hf] at h; simp at h

private lemma cutsHold_get128 {s : Nat} {u : Nat → ℝ} :
    ∀ (cuts : List (Nat × Bool × Nat)) (k : Nat) (c : Nat × Bool × Nat),
      CutsHold s u cuts →
      listGetCut k cuts = some c →
      1 ≤ c.1 ∧ c.1 < s ∧
        (if c.2.1 then u c.1 ≤ ((c.2.2 : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
         else ((c.2.2 : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u c.1)
  | [], _, _, _, h => by simp [listGetCut] at h
  | x :: _, 0, c, hcuts, h => by simp only [listGetCut, Option.some.injEq] at h; subst h; exact ⟨hcuts.1, hcuts.2.1, hcuts.2.2.1⟩
  | _ :: rest, k + 1, c, hcuts, h => cutsHold_get128 rest k c hcuts.2.2.2 h

private lemma cutRhsCheck128_sound {s : Nat} {u : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hcuts : CutsHold s u cuts) :
    ∀ (l : List (Nat × Nat)) (rP rN : Nat),
      cutRhsCheck cuts l = some (rP, rN) →
      ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts l : ℝ) - (cutNegAt j cuts l : ℝ)) * u j ≤
        ((rP : ℝ) - (rN : ℝ)) / 16777216
  | [], rP, rN, h => by simp [cutRhsCheck] at h; rcases h with ⟨rfl, rfl⟩; simp [FPSlideDualCut106.cutPosAt, FPSlideDualCut106.cutNegAt]
  | (idx, v) :: rest, rP, rN, h => by
      unfold cutRhsCheck at h
      cases hget : listGetCut idx cuts with
      | none => rw [hget] at h; simp at h
      | some c =>
        rcases c with ⟨i, isUpper, cutNat⟩
        cases hrec : cutRhsCheck cuts rest with
        | none => rw [hget, hrec] at h; cases isUpper <;> simp at h
        | some pn =>
          rcases pn with ⟨p, n⟩
          have hc := cutsHold_get128 cuts idx (i, isUpper, cutNat) hcuts hget
          have ih := cutRhsCheck128_sound hcuts rest p n hrec
          cases isUpper with
          | true =>
            rw [hget, hrec] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hsum_split :
                ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts ((idx, v) :: rest) : ℝ) - (cutNegAt j cuts ((idx, v) :: rest) : ℝ)) * u j =
                (v : ℝ) * u i + ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts rest : ℝ) - (cutNegAt j cuts rest : ℝ)) * u j := by
              have hpt : ∀ j ∈ Finset.Ico 1 s,
                  ((cutPosAt j cuts ((idx, v) :: rest) : ℝ) - (cutNegAt j cuts ((idx, v) :: rest) : ℝ)) * u j =
                  (if j = i then (v : ℝ) * u j else 0) +
                  ((cutPosAt j cuts rest : ℝ) - (cutNegAt j cuts rest : ℝ)) * u j := fun j _ => by
                simp only [FPSlideDualCut106.cutPosAt, FPSlideDualCut106.cutNegAt, hget, nat_add_eq, Nat.cast_add, zero_add]
                by_cases he : j = i
                · subst he; simp [Nat.beq_refl]; ring
                · have hf : Nat.beq j i = false := by cases hb : Nat.beq j i; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) he
                  simp [he, hf]
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [hj]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩) hnot
            rw [hsum_split]
            have hui := hc.2.2; simp only [↓reduceIte] at hui
            have hv := mul_le_mul_of_nonneg_left hui (Nat.cast_nonneg v)
            simp only [nat_add_eq, nat_mul_eq]; push_cast; linarith
          | false =>
            rw [hget, hrec] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hsum_split :
                ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts ((idx, v) :: rest) : ℝ) - (cutNegAt j cuts ((idx, v) :: rest) : ℝ)) * u j =
                -(v : ℝ) * u i + ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts rest : ℝ) - (cutNegAt j cuts rest : ℝ)) * u j := by
              have hpt : ∀ j ∈ Finset.Ico 1 s,
                  ((cutPosAt j cuts ((idx, v) :: rest) : ℝ) - (cutNegAt j cuts ((idx, v) :: rest) : ℝ)) * u j =
                  (if j = i then -(v : ℝ) * u j else 0) +
                  ((cutPosAt j cuts rest : ℝ) - (cutNegAt j cuts rest : ℝ)) * u j := fun j _ => by
                simp only [FPSlideDualCut106.cutPosAt, FPSlideDualCut106.cutNegAt, hget, nat_add_eq, Nat.cast_add, zero_add]
                by_cases he : j = i
                · subst he; simp [Nat.beq_refl]; ring
                · have hf : Nat.beq j i = false := by cases hb : Nat.beq j i; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) he
                  simp [he, hf]
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [hj]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩) hnot
            rw [hsum_split]
            have hui := hc.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hui
            have hv := mul_le_mul_of_nonneg_left hui (Nat.cast_nonneg v)
            simp only [nat_add_eq, nat_mul_eq]; push_cast; linarith

private lemma sd137TeleLoop_sound {s β₁ pbCap lllNat slackNat D : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u)
    (cuts : List (Nat × Bool × Nat)) (w : TeleWitness132) :
    ∀ (rem j0 : Nat) (ws : WeightSpec) (qCur sumQ qEnd sumOut : Nat),
      1 ≤ j0 → j0 + rem ≤ s →
      sd137TeleLoop β₁ D cuts w rem j0 ws qCur sumQ = some (qEnd, sumOut) →
      sumQ ≤ sumOut ∧
      ∑ j ∈ Finset.Ico j0 (j0 + rem),
        ((D : ℝ) * weightValR ws j0 j +
          ((p0NegAt j w.mP0 : ℝ) + (pbNegAt j β₁ w.mPb : ℝ) + (dualNegAt j w.mD : ℝ) +
            (clNegAt132 j w.mCL : ℝ) + (cutNegAt j cuts w.mC : ℝ)) -
          ((pbPosAt j β₁ w.mPb : ℝ) + (dualPosAt j w.mD : ℝ) + (cutPosAt j cuts w.mC : ℝ))) * u j ≤
      (((sumOut - sumQ : Nat) : ℝ) * (lllNat : ℝ)) / 16777216 -
        (qCur : ℝ) * u (j0 - 1) + (qEnd : ℝ) * u (j0 + rem - 1)
  | 0, j0, _, qCur, sumQ, qEnd, sumOut, _, _, h => by
      simp [sd137TeleLoop] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by simp⟩
  | rem + 1, j0, ws, qCur, sumQ, qEnd, sumOut, hj1, hjrem, h => by
      unfold sd137TeleLoop at h
      have hws := weightAt_spec132 ws j0
      rcases hwa : weightAt ws j0 with ⟨wP, wN, ws'⟩
      rw [hwa] at h hws
      dsimp only [] at h hws
      set posC := Nat.add (pbPosAt j0 β₁ w.mPb) (Nat.add (dualPosAt j0 w.mD) (cutPosAt j0 cuts w.mC))
      set negC := Nat.add (p0NegAt j0 w.mP0) (Nat.add (pbNegAt j0 β₁ w.mPb)
                    (Nat.add (dualNegAt j0 w.mD) (Nat.add (clNegAt132 j0 w.mCL) (cutNegAt j0 cuts w.mC))))
      set addT := Nat.add (Nat.mul D wP) negC
      set subT := Nat.add (Nat.mul D wN) posC
      set tot := Nat.add qCur addT
      cases hble : Nat.ble subT tot with
      | false => rw [hble] at h; simp at h
      | true =>
        rw [hble] at h
        have hle : subT ≤ tot := Nat.le_of_ble_eq_true hble
        set qNext := Nat.sub tot subT
        have hqNext_R : (qNext : ℝ) - (qCur : ℝ) =
            (D : ℝ) * weightValR ws j0 j0 +
              ((p0NegAt j0 w.mP0 : ℝ) + (pbNegAt j0 β₁ w.mPb : ℝ) + (dualNegAt j0 w.mD : ℝ) +
                (clNegAt132 j0 w.mCL : ℝ) + (cutNegAt j0 cuts w.mC : ℝ)) -
              ((pbPosAt j0 β₁ w.mPb : ℝ) + (dualPosAt j0 w.mD : ℝ) + (cutPosAt j0 cuts w.mC : ℝ)) := by
          have h1 : (qNext : ℝ) = (tot : ℝ) - (subT : ℝ) := by
            dsimp only [qNext]; rw [nat_sub_eq, Nat.cast_sub hle]
          rw [h1, hws.1]
          dsimp only [tot, addT, subT, posC, negC]
          simp only [nat_add_eq, nat_mul_eq]; push_cast; ring
        obtain ⟨hsum_le, ih⟩ := sd137TeleLoop_sound hprof cuts w rem (j0 + 1) ws' qNext (sumQ + qCur) qEnd sumOut
          (by omega) (by omega) h
        refine ⟨by omega, ?_⟩
        have hIco : Finset.Ico j0 (j0 + (rem + 1)) = insert j0 (Finset.Ico (j0 + 1) (j0 + 1 + rem)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have htail_eq :
            ∑ j ∈ Finset.Ico (j0 + 1) (j0 + 1 + rem),
              ((D : ℝ) * weightValR ws j0 j +
                ((p0NegAt j w.mP0 : ℝ) + (pbNegAt j β₁ w.mPb : ℝ) + (dualNegAt j w.mD : ℝ) +
                  (clNegAt132 j w.mCL : ℝ) + (cutNegAt j cuts w.mC : ℝ)) -
                ((pbPosAt j β₁ w.mPb : ℝ) + (dualPosAt j w.mD : ℝ) + (cutPosAt j cuts w.mC : ℝ))) * u j =
            ∑ j ∈ Finset.Ico (j0 + 1) (j0 + 1 + rem),
              ((D : ℝ) * weightValR ws' (j0 + 1) j +
                ((p0NegAt j w.mP0 : ℝ) + (pbNegAt j β₁ w.mPb : ℝ) + (dualNegAt j w.mD : ℝ) +
                  (clNegAt132 j w.mCL : ℝ) + (cutNegAt j cuts w.mC : ℝ)) -
                ((pbPosAt j β₁ w.mPb : ℝ) + (dualPosAt j w.mD : ℝ) + (cutPosAt j cuts w.mC : ℝ))) * u j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hws.2 j (by have := (Finset.mem_Ico.mp hj).1; omega)]
        rw [htail_eq, ← hqNext_R]
        have hlll_step := hprof.hlll (j0 - 1) (by omega)
        rw [show j0 - 1 + 1 = j0 by omega] at hlll_step
        have hq_lll := mul_le_mul_of_nonneg_left hlll_step (Nat.cast_nonneg qCur)
        have hsub_eq : ((sumOut - sumQ : Nat) : ℝ) = ((sumOut - (sumQ + qCur) : Nat) : ℝ) + (qCur : ℝ) := by
          have : sumOut - sumQ = sumOut - (sumQ + qCur) + qCur := by omega
          exact_mod_cast this
        rw [hsub_eq, show j0 + (rem + 1) - 1 = j0 + 1 + rem - 1 by omega]
        rw [show j0 + 1 - 1 = j0 by omega] at ih
        linarith

theorem sd137TeleCheck_sound {s β₁ pbCap lllNat slackNat D : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u)
    {cuts : List (Nat × Bool × Nat)} (hcuts : CutsHold s u cuts)
    {ws : WeightSpec} {w : TeleWitness132} {targetPos targetNeg : Nat}
    (hchk : sd137TeleCheck s β₁ pbCap lllNat slackNat D ws cuts w targetPos targetNeg = true) :
    (D : ℝ) * ∑ j ∈ Finset.Ico 1 s, weightValR ws 1 j * u j ≤
      ((targetPos : ℝ) - (targetNeg : ℝ)) / 16777216 := by
  unfold sd137TeleCheck at hchk
  have hstop : (if Nat.ble pbCap s then pbCap else s) = min pbCap s := by
    by_cases h : pbCap ≤ s
    · rw [Nat.ble_eq_true_of_le h, ite_eq_left rfl, Nat.min_eq_left h]
    · have hf : Nat.ble pbCap s = false := by cases hb : Nat.ble pbCap s; rfl; exact absurd (Nat.le_of_ble_eq_true hb) h
      rw [hf, ite_eq_right (by decide), Nat.min_eq_right (by omega)]
  rw [hstop] at hchk; dsimp only [] at hchk
  set posC0 := Nat.add w.mU0Hi (p0PosAt0 w.mP0)
  set negC0 := Nat.add w.mU0 (clNegAt132 0 w.mCL)
  set tot0 := Nat.add w.mTrim negC0
  cases hble0 : Nat.ble posC0 tot0 with
  | false => rw [hble0] at hchk; simp at hchk
  | true =>
    rw [hble0] at hchk; simp only [↓reduceIte] at hchk
    have hle0 : posC0 ≤ tot0 := Nat.le_of_ble_eq_true hble0
    set q0 := Nat.sub tot0 posC0
    have hq0_R : (q0 : ℝ) + (w.mU0Hi : ℝ) + (p0PosAt0 w.mP0 : ℝ) =
        (w.mTrim : ℝ) + (w.mU0 : ℝ) + (clNegAt132 0 w.mCL : ℝ) := by
      have h1 : (q0 : ℝ) = (tot0 : ℝ) - (posC0 : ℝ) := by
        dsimp only [q0]; rw [nat_sub_eq, Nat.cast_sub hle0]
      rw [h1]; dsimp only [tot0, posC0, negC0]; simp only [nat_add_eq]; push_cast; ring
    cases hsort : (dualIsSortedBy (fun x => x.1) (dualSortRuns (fun x => x.1) 128 w.mD) &&
                   dualIsSortedBy (fun x => x.2.1) (dualSortRuns (fun x => x.2.1) 128 w.mD))
    · rw [hsort] at hchk; simp at hchk
    · rw [hsort] at hchk; simp only [↓reduceIte] at hchk
      rcases Bool.and_eq_true_iff.mp hsort with ⟨hS, hE⟩
      cases hp0 : p0RhsCheck132 β₁ slackNat w.mP0 with
      | none => rw [hp0] at hchk; simp at hchk
      | some rP0 =>
        cases hpb : pbRhsCheck132 β₁ (min pbCap s) slackNat w.mPb with
        | none => rw [hp0, hpb] at hchk; simp at hchk
        | some rPb =>
          cases hd : dualRhsCheck132 β₁ s slackNat w.mD with
          | none => rw [hp0, hpb, hd] at hchk; simp at hchk
          | some rD =>
            have hinv := dualSweep_init (dualRhsCheck132_valid hprof.hβ hd) hS hE
            rw [sd137TeleLoopFast_eq β₁ D cuts w (Nat.sub s 1) 1 ws q0 0 0 _ _ hinv] at hchk
            cases hcl : clRhsCheck132 s w.mCL with
            | none => rw [hp0, hpb, hd, hcl] at hchk; simp at hchk
            | some rCL =>
              cases hc : cutRhsCheck cuts w.mC with
              | none => rw [hp0, hpb, hd, hcl, hc] at hchk; simp at hchk
              | some rC =>
                rcases rC with ⟨rCPos, rCNeg⟩
                cases hlp : sd137TeleLoop β₁ D cuts w (Nat.sub s 1) 1 ws q0 0 with
                | none => rw [hp0, hpb, hd, hcl, hc, hlp] at hchk; simp at hchk
                | some qs =>
                rcases qs with ⟨qEnd, sumQ⟩
                rw [hp0, hpb, hd, hcl, hc, hlp] at hchk
                simp only [Bool.and_eq_true, nat_add_eq, nat_mul_eq] at hchk
                have hqEnd_eq : qEnd = w.mTrim := Nat.eq_of_beq_eq_true hchk.1
                subst hqEnd_eq
                have hfin := Nat.le_of_ble_eq_true hchk.2
                have hfinR : ((sumQ * lllNat + ((w.mU0 * 20000 + w.mU0Hi * 83886080) + (rP0 + (rPb + (rD + (rCL + rCPos))))) + targetNeg : Nat) : ℝ) ≤
                    ((targetPos + rCNeg : Nat) : ℝ) := by exact_mod_cast hfin
                have hs1 : 1 ≤ s := by have := hprof.hβ; have := hprof.hs_lo; omega
                obtain ⟨_, htele⟩ := sd137TeleLoop_sound hprof cuts w (s - 1) 1 ws q0 0 w.mTrim sumQ le_rfl (by omega) hlp
                rw [show 1 + (s - 1) = s by omega, Nat.sub_zero, Nat.sub_self] at htele
                have htrim_le : (w.mTrim : ℝ) * (u (s - 1) - u 0) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w.mTrim) hprof.htrim
                have hu0_le : -((w.mU0 : ℝ) * u 0) ≤ ((w.mU0 * 20000 : Nat) : ℝ) / 16777216 := by
                  have h1 := mul_le_mul_of_nonneg_left hprof.hu0_lo (Nat.cast_nonneg w.mU0)
                  push_cast; linarith
                have hu0_hi_le : (w.mU0Hi : ℝ) * u 0 ≤ ((w.mU0Hi * 83886080 : Nat) : ℝ) / 16777216 := by
                  have h1 := mul_le_mul_of_nonneg_left hprof.hu0_hi (Nat.cast_nonneg w.mU0Hi)
                  push_cast; linarith
                have hP0 := p0RhsCheck132_sound hprof w.mP0 rP0 hp0
                have hPb := pbRhsCheck132_sound hprof w.mPb rPb hpb
                have hD := dualRhsCheck132_sound hprof w.mD rD hd
                have hCL := clRhsCheck132_sound hprof w.mCL rCL hcl
                have hC := cutRhsCheck128_sound hcuts w.mC rCPos rCNeg hc
                have hcomb : (D : ℝ) * ∑ j ∈ Finset.Ico 1 s, weightValR ws 1 j * u j =
                    (∑ j ∈ Finset.Ico 1 s,
                      ((D : ℝ) * weightValR ws 1 j +
                        ((p0NegAt j w.mP0 : ℝ) + (pbNegAt j β₁ w.mPb : ℝ) + (dualNegAt j w.mD : ℝ) +
                          (clNegAt132 j w.mCL : ℝ) + (cutNegAt j cuts w.mC : ℝ)) -
                        ((pbPosAt j β₁ w.mPb : ℝ) + (dualPosAt j w.mD : ℝ) + (cutPosAt j cuts w.mC : ℝ))) * u j) +
                    ((p0PosAt0 w.mP0 : ℝ) * u 0 - ∑ j ∈ Finset.Ico 1 s, (p0NegAt j w.mP0 : ℝ) * u j) +
                    (∑ j ∈ Finset.Ico 1 s, ((pbPosAt j β₁ w.mPb : ℝ) - (pbNegAt j β₁ w.mPb : ℝ)) * u j) +
                    (∑ j ∈ Finset.Ico 1 s, ((dualPosAt j w.mD : ℝ) - (dualNegAt j w.mD : ℝ)) * u j) +
                    (-((clNegAt132 0 w.mCL : ℝ) * u 0 + ∑ j ∈ Finset.Ico 1 s, (clNegAt132 j w.mCL : ℝ) * u j)) +
                    (∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts w.mC : ℝ) - (cutNegAt j cuts w.mC : ℝ)) * u j) +
                    (-((w.mU0 : ℝ) * u 0)) +
                    ((w.mU0Hi : ℝ) * u 0) +
                    ((q0 : ℝ) - (w.mTrim : ℝ)) * u 0 := by
                  have hsum_cancel :
                      (∑ j ∈ Finset.Ico 1 s,
                        ((D : ℝ) * weightValR ws 1 j +
                          ((p0NegAt j w.mP0 : ℝ) + (pbNegAt j β₁ w.mPb : ℝ) + (dualNegAt j w.mD : ℝ) +
                            (clNegAt132 j w.mCL : ℝ) + (cutNegAt j cuts w.mC : ℝ)) -
                          ((pbPosAt j β₁ w.mPb : ℝ) + (dualPosAt j w.mD : ℝ) + (cutPosAt j cuts w.mC : ℝ))) * u j) -
                      (∑ j ∈ Finset.Ico 1 s, (p0NegAt j w.mP0 : ℝ) * u j) +
                      (∑ j ∈ Finset.Ico 1 s, ((pbPosAt j β₁ w.mPb : ℝ) - (pbNegAt j β₁ w.mPb : ℝ)) * u j) +
                      (∑ j ∈ Finset.Ico 1 s, ((dualPosAt j w.mD : ℝ) - (dualNegAt j w.mD : ℝ)) * u j) -
                      (∑ j ∈ Finset.Ico 1 s, (clNegAt132 j w.mCL : ℝ) * u j) +
                      (∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts w.mC : ℝ) - (cutNegAt j cuts w.mC : ℝ)) * u j) =
                      (D : ℝ) * ∑ j ∈ Finset.Ico 1 s, weightValR ws 1 j * u j := by
                    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
                        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun j _ => by ring
                  have hu0_cancel :
                      (p0PosAt0 w.mP0 : ℝ) * u 0 - (clNegAt132 0 w.mCL : ℝ) * u 0 - (w.mU0 : ℝ) * u 0 +
                        (w.mU0Hi : ℝ) * u 0 + ((q0 : ℝ) - (w.mTrim : ℝ)) * u 0 = 0 := by
                    have hcoeff : (p0PosAt0 w.mP0 : ℝ) - (clNegAt132 0 w.mCL : ℝ) - (w.mU0 : ℝ) +
                        (w.mU0Hi : ℝ) + ((q0 : ℝ) - (w.mTrim : ℝ)) = 0 := by linarith
                    linear_combination u 0 * hcoeff
                  linarith
                rw [hcomb]
                push_cast at hfinR hu0_le hu0_hi_le htele hP0 hPb hD hCL hC
                linarith

/-! ## Section 3: Root-Box, Secant Leaf, and Cut-Tree Verifier -/

def dualGapStep132 (L slackNat : Nat) : Nat :=
  Nat.div (Nat.add (Nat.add (lnGb137Fast L) slackNat) (Nat.sub L 2)) (Nat.sub L 1)

def dualGapPrefix132 (slackNat : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | k + 1 => Nat.add (dualGapPrefix132 slackNat k) (dualGapStep132 (k + 1) slackNat)

def dualGapNat132 (lllNat slackNat gap : Nat) : Nat :=
  match gap with
  | 0 => 0
  | 1 => lllNat
  | g =>
      Nat.add (Nat.div (Nat.add lllNat 1) 2)
        (Nat.add (dualGapPrefix132 slackNat g)
          (Nat.div (Nat.add (Nat.mul (Nat.add g 1) (Nat.add (lnGb137Fast (Nat.add g 1)) slackNat)) (Nat.sub g 1)) g))

def p0DualLoGap132 (β₁ slackNat j : Nat) : Nat :=
  if Nat.blt j β₁ then
    let num := Nat.add (Nat.mul (Nat.add j 1) (Nat.add (lnGb137Fast (Nat.add j 1)) slackNat))
                       (Nat.mul j (Nat.add (lnGb137Fast j) slackNat))
    Nat.div (Nat.add num (Nat.sub j 1)) j
  else
    let num := Nat.mul 2 (Nat.mul β₁ (Nat.add (lnGb137Fast β₁) slackNat))
    Nat.div (Nat.add num (Nat.sub β₁ 2)) (Nat.sub β₁ 1)

def pbDualLoGap132 (β₁ slackNat j : Nat) : Nat :=
  let m := Nat.sub (Nat.add j 1) β₁
  let num := Nat.add (Nat.mul (Nat.add m 1) (Nat.add (lnGb137Fast (Nat.add m 1)) (pbSlackOf slackNat)))
                     (Nat.mul m (Nat.add (lnGb137Fast m) slackNat))
  Nat.add (p0DualLoGap132 β₁ slackNat (Nat.sub β₁ 1)) (Nat.div (Nat.add num (Nat.sub m 1)) m)

inductive RootLoWitness132 where
  | lllZero
  | p0DualLo
  | pbDualLo
  | pbDualLoTail

structure RootBound132 where
  loShift : Nat
  hiShift : Nat
  loW : RootLoWitness132

inductive LeafWitness132 where
  | root
  | cutLLL (idx : Nat)
  | cutDual (idx : Nat)
  | cutDual2 (idx : Nat)
  | tele (w : TeleWitness132)

structure SecantCoordCert132 where
  loShift : Nat
  hiShift : Nat
  loW : LeafWitness132
  hiW : LeafWitness132
  fLo24 : Nat
  fHi24 : Nat
  certLo : ThetaEndCert
  certHi : ThetaEndCert
  slopeNum : Nat
  bShiftNum : Nat

structure SecantLeafCert132 where
  c : Nat
  sSlope : Nat
  dBox : Nat
  dMain : Nat
  xNum24 : Nat
  nodeUB : Nat
  coords : List SecantCoordCert132
  mainW : TeleWitness132

inductive SecantCutTree132 where
  | leaf (cert : SecantLeafCert132)
  | split (j cutNat : Nat) (leTree geTree : SecantCutTree132)

structure SecantBundle132 where
  dRootBox : Nat
  rootBox : List RootBound132
  tree : SecantCutTree132

abbrev U0_LO_132 : Nat := 20000
abbrev U0_HI_132 : Nat := 83886080

def checkRootLo132 (s β₁ pbCap lllNat slackNat j loShift : Nat) : RootLoWitness132 → Bool
  | .lllZero =>
      Nat.ble (Nat.add loShift (Nat.add U0_LO_132 (Nat.mul j lllNat))) CUT_SHIFT
  | .p0DualLo =>
      Nat.ble 2 j && Nat.ble j β₁ &&
      Nat.ble (Nat.add loShift (Nat.add U0_LO_132 (p0DualLoGap132 β₁ slackNat j))) CUT_SHIFT
  | .pbDualLo =>
      let cap := if Nat.ble pbCap s then pbCap else s
      Nat.ble 3 β₁ && Nat.blt β₁ j && Nat.ble (Nat.add j 1) cap &&
      Nat.ble (Nat.add loShift (Nat.add U0_LO_132 (pbDualLoGap132 β₁ slackNat j))) CUT_SHIFT
  | .pbDualLoTail =>
      let cap := if Nat.ble pbCap s then pbCap else s
      Nat.ble 3 β₁ && Nat.blt (Nat.add β₁ 1) cap && Nat.ble cap j &&
      Nat.ble (Nat.add loShift (Nat.add U0_LO_132
        (Nat.add (pbDualLoGap132 β₁ slackNat (Nat.sub cap 1))
                 (Nat.mul (Nat.sub j (Nat.sub cap 1)) lllNat)))) CUT_SHIFT

def checkRootHi132 (s β₁ lllNat slackNat j hiShift : Nat) : Bool :=
  let gap :=
    if Nat.ble β₁ j then dualGapNat132 lllNat slackNat (Nat.sub (Nat.sub s 1) j)
    else Nat.add (dualGapNat132 lllNat slackNat (Nat.sub β₁ j))
                 (dualGapNat132 lllNat slackNat (Nat.sub (Nat.sub s 1) β₁))
  Nat.ble (Nat.add CUT_SHIFT (Nat.add U0_HI_132 gap)) hiShift

def checkRootBoxList132 (s β₁ pbCap lllNat slackNat : Nat) : Nat → List RootBound132 → Bool
  | _, [] => true
  | j, rb :: rest =>
      Nat.ble 376000000 rb.loShift &&
      checkRootLo132 s β₁ pbCap lllNat slackNat j rb.loShift rb.loW &&
      checkRootHi132 s β₁ lllNat slackNat j rb.hiShift &&
      checkRootBoxList132 s β₁ pbCap lllNat slackNat (Nat.add j 1) rest

def checkLeafLo132 (s β₁ pbCap lllNat slackNat dBox j loShift rootLo : Nat)
    (cuts : List (Nat × Bool × Nat)) : LeafWitness132 → Bool
  | .root => Nat.ble loShift rootLo
  | .cutLLL idx =>
      match listGetCut idx cuts with
      | some (i, false, cutNat) =>
          Nat.ble i j && Nat.ble (Nat.add loShift (Nat.mul (Nat.sub j i) lllNat)) cutNat
      | _ => false
  | .cutDual idx =>
      match listGetCut idx cuts with
      | some (i, false, cutNat) =>
          Nat.blt i j &&
          ((Nat.ble 1 i && Nat.ble j β₁) || (Nat.ble β₁ i && Nat.blt j s)) &&
          Nat.ble (Nat.add loShift (dualGapNat132 lllNat slackNat (Nat.sub j i))) cutNat
      | _ => false
  | .cutDual2 idx =>
      match listGetCut idx cuts with
      | some (i, false, cutNat) =>
          Nat.ble 1 i && Nat.blt i β₁ && Nat.blt β₁ j && Nat.blt j s &&
          Nat.ble (Nat.add loShift (Nat.add (dualGapNat132 lllNat slackNat (Nat.sub β₁ i))
            (dualGapNat132 lllNat slackNat (Nat.sub j β₁)))) cutNat
      | _ => false
  | .tele w =>
      sd137TeleCheck s β₁ pbCap lllNat slackNat dBox (.unitNeg j) cuts w
        (Nat.mul dBox CUT_SHIFT) (Nat.mul dBox loShift)

def checkLeafHi132 (s β₁ pbCap lllNat slackNat dBox j hiShift rootHi : Nat)
    (cuts : List (Nat × Bool × Nat)) : LeafWitness132 → Bool
  | .root => Nat.ble rootHi hiShift
  | .cutLLL idx =>
      match listGetCut idx cuts with
      | some (i, true, cutNat) =>
          Nat.ble j i && Nat.ble (Nat.add cutNat (Nat.mul (Nat.sub i j) lllNat)) hiShift
      | _ => false
  | .cutDual idx =>
      match listGetCut idx cuts with
      | some (i, true, cutNat) =>
          Nat.blt j i &&
          ((Nat.ble 1 j && Nat.ble i β₁) || (Nat.ble β₁ j && Nat.blt i s)) &&
          Nat.ble (Nat.add cutNat (dualGapNat132 lllNat slackNat (Nat.sub i j))) hiShift
      | _ => false
  | .cutDual2 idx =>
      match listGetCut idx cuts with
      | some (i, true, cutNat) =>
          Nat.ble 1 j && Nat.blt j β₁ && Nat.blt β₁ i && Nat.blt i s &&
          Nat.ble (Nat.add cutNat (Nat.add (dualGapNat132 lllNat slackNat (Nat.sub β₁ j))
            (dualGapNat132 lllNat slackNat (Nat.sub i β₁)))) hiShift
      | _ => false
  | .tele w =>
      sd137TeleCheck s β₁ pbCap lllNat slackNat dBox (.unitPos j) cuts w
        (Nat.mul dBox hiShift) (Nat.mul dBox CUT_SHIFT)

def secantSlopeList132 : List SecantCoordCert132 → List Nat
  | [] => []
  | cc :: rest => cc.slopeNum :: secantSlopeList132 rest

def secantSumSlopes132 : List SecantCoordCert132 → Nat
  | [] => 0
  | cc :: rest => Nat.add cc.slopeNum (secantSumSlopes132 rest)

def secantSumBShifts132 : List SecantCoordCert132 → Nat
  | [] => 0
  | cc :: rest => Nat.add cc.bShiftNum (secantSumBShifts132 rest)

def checkSecantCoordAt132 (s β₁ pbCap lllNat slackNat : Nat) (cuts : List (Nat × Bool × Nat))
    (cert : SecantLeafCert132) (j : Nat) (rb : RootBound132) (cc : SecantCoordCert132) : Bool :=
  Nat.ble cc.loShift cc.hiShift &&
  checkLeafLo132 s β₁ pbCap lllNat slackNat cert.dBox j cc.loShift rb.loShift cuts cc.loW &&
  checkLeafHi132 s β₁ pbCap lllNat slackNat cert.dBox j cc.hiShift rb.hiShift cuts cc.hiW &&
  checkThetaEndNat cert.c cc.loShift cc.fLo24 cc.certLo &&
  checkThetaEndNat cert.c cc.hiShift cc.fHi24 cc.certHi &&
  Nat.ble (Nat.add (Nat.mul cert.sSlope cc.fLo24) (Nat.mul cc.slopeNum cc.loShift)) cc.bShiftNum &&
  Nat.ble (Nat.add (Nat.mul cert.sSlope cc.fHi24) (Nat.mul cc.slopeNum cc.hiShift)) cc.bShiftNum

def checkSecantCoordsList132 (s β₁ pbCap lllNat slackNat : Nat) (cuts : List (Nat × Bool × Nat))
    (cert : SecantLeafCert132) : Nat → List RootBound132 → List SecantCoordCert132 → Bool
  | _, [], [] => true
  | j, rb :: rbRest, cc :: ccRest =>
      checkSecantCoordAt132 s β₁ pbCap lllNat slackNat cuts cert j rb cc &&
      checkSecantCoordsList132 s β₁ pbCap lllNat slackNat cuts cert (Nat.add j 1) rbRest ccRest
  | _, _, _ => false

def checkSecantLeaf132 (s β₁ pbCap lllNat slackNat nodeCap : Nat) (rootBox : List RootBound132)
    (cuts : List (Nat × Bool × Nat)) (cert : SecantLeafCert132) : Bool :=
  let sumSl := secantSumSlopes132 cert.coords
  let sumB := secantSumBShifts132 cert.coords
  let targetPos := Nat.mul cert.dMain (Nat.add (Nat.mul cert.xNum24 cert.sSlope) (Nat.mul sumSl CUT_SHIFT))
  let targetNeg := Nat.mul cert.dMain (Nat.add (Nat.mul (Nat.mul cert.c cert.sSlope) 16777216) sumB)
  Nat.ble 1 s && Nat.ble s 137 &&
  Nat.ble 1 cert.c && Nat.ble cert.c 50 &&
  Nat.blt 0 cert.sSlope && Nat.blt 0 cert.dBox && Nat.blt 0 cert.dMain &&
  Nat.ble cert.nodeUB nodeCap &&
  Nat.beq cert.coords.length (Nat.sub s 1) &&
  Nat.ble (Nat.mul (Nat.add cert.c 5) 16777216) cert.xNum24 &&
  checkSecantCoordsList132 s β₁ pbCap lllNat slackNat cuts cert 1 rootBox cert.coords &&
  sd137TeleCheck s β₁ pbCap lllNat slackNat cert.dMain (.negList (secantSlopeList132 cert.coords)) cuts
    cert.mainW targetPos targetNeg &&
  expMulCheckNat (Nat.add s 1) cert.xNum24 16777216 (Nat.mul 2 cert.nodeUB) 1

def checkSecantCutTree132 (s β₁ pbCap lllNat slackNat nodeCap : Nat) (rootBox : List RootBound132)
    (cuts : List (Nat × Bool × Nat)) : SecantCutTree132 → Bool
  | .leaf cert => checkSecantLeaf132 s β₁ pbCap lllNat slackNat nodeCap rootBox cuts cert
  | .split j cutNat leT geT =>
      Nat.ble 1 j && Nat.blt j s &&
      checkSecantCutTree132 s β₁ pbCap lllNat slackNat nodeCap rootBox ((j, true, cutNat) :: cuts) leT &&
      checkSecantCutTree132 s β₁ pbCap lllNat slackNat nodeCap rootBox ((j, false, cutNat) :: cuts) geT

def checkSecantBundle132 (s β₁ pbCap lllNat slackNat nodeCap : Nat) (b : SecantBundle132) : Bool :=
  Nat.ble 1 s && Nat.ble s 137 &&
  Nat.blt 0 b.dRootBox &&
  Nat.beq b.rootBox.length (Nat.sub s 1) &&
  checkRootBoxList132 s β₁ pbCap lllNat slackNat 1 b.rootBox &&
  checkSecantCutTree132 s β₁ pbCap lllNat slackNat nodeCap b.rootBox [] b.tree

/-! ## Section 4: Master Soundness Proof `secantBundle132_to_provider` -/

private theorem lll_tele_le128 {s lllNat : Nat} {u : Nat → ℝ}
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216) :
    ∀ (k a : Nat), a + k < s → u a - u (a + k) ≤ ((k : Nat) : ℝ) * (lllNat : ℝ) / 16777216
  | 0, _, _ => by simp
  | k + 1, a, h => by
      have ih := lll_tele_le128 hlll k a (by omega)
      have hstep := hlll (a + k) (by omega)
      rw [show a + (k + 1) = (a + k) + 1 by omega]; push_cast; linarith

private theorem lll_tele_sub128 {s lllNat : Nat} {u : Nat → ℝ}
    (hlll : ∀ j < s - 1, u j - u (j + 1) ≤ (lllNat : ℝ) / 16777216)
    {a b : Nat} (hab : a ≤ b) (hbs : b < s) :
    u a - u b ≤ (((b - a : Nat) : ℝ) * (lllNat : ℝ)) / 16777216 := by
  have h := lll_tele_le128 hlll (b - a) a (by omega)
  rwa [show a + (b - a) = b by omega] at h

private lemma checkRootBoxList132_getElem {s β₁ pbCap lllNat slackNat : Nat} :
    ∀ (j0 : Nat) (l : List RootBound132),
      checkRootBoxList132 s β₁ pbCap lllNat slackNat j0 l = true →
      ∀ (k : Nat) (hk : k < l.length),
        376000000 ≤ l[k].loShift ∧
        checkRootLo132 s β₁ pbCap lllNat slackNat (j0 + k) l[k].loShift l[k].loW = true ∧
        checkRootHi132 s β₁ lllNat slackNat (j0 + k) l[k].hiShift = true
  | _, [], _, _, hk => by simp at hk
  | j0, rb :: rest, h, 0, _ => by
      unfold checkRootBoxList132 at h; simp only [Bool.and_eq_true] at h
      exact ⟨Nat.le_of_ble_eq_true h.1.1.1, h.1.1.2, h.1.2⟩
  | j0, _ :: rest, h, k + 1, hk => by
      unfold checkRootBoxList132 at h; simp only [Bool.and_eq_true, nat_add_eq] at h
      have ih := checkRootBoxList132_getElem (j0 + 1) rest h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma nat_ceil_div_ge128 {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((Nat.div (Nat.add a (Nat.sub b 1)) b : Nat) : ℝ) := by
  have hnat : a ≤ Nat.div (Nat.add a (Nat.sub b 1)) b * b := by
    change a ≤ (a + (b - 1)) / b * b
    have hdm := Nat.div_add_mod (a + (b - 1)) b
    have hlt := Nat.mod_lt (a + (b - 1)) hb
    have hmul : (a + (b - 1)) / b * b = b * ((a + (b - 1)) / b) := Nat.mul_comm _ _
    omega
  have hR : (a : ℝ) ≤ ((Nat.div (Nat.add a (Nat.sub b 1)) b : Nat) : ℝ) * (b : ℝ) := by
    exact_mod_cast hnat
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr hR

private lemma dualGapPrefix132_sound {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) {a : Nat} :
    ∀ g, 2 ≤ g → ((1 ≤ a ∧ a + g ≤ β₁) ∨ (β₁ ≤ a ∧ a + g < s)) →
      u a - (∑ r ∈ Finset.Ico a (a + g), u r) / (g : ℝ) ≤
        (((Nat.div (Nat.add lllNat 1) 2 : Nat) : ℝ) + (dualGapPrefix132 slackNat g : ℝ)) / 16777216
  | 0, hg, _ => by omega
  | 1, hg, _ => by omega
  | 2, _, hdom => by
      have hhas : a < s - 1 := by
        have := hprof.hs_lo; rcases hdom with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      have hlll := hprof.hlll a hhas
      have hIco : ∑ r ∈ Finset.Ico a (a + 2), u r = u a + u (a + 1) := by
        rw [show a + 2 = (a + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
            Finset.sum_Ico_succ_top (le_refl a), Finset.Ico_self, Finset.sum_empty, zero_add]
      rw [hIco]
      have hceil : (lllNat : ℝ) / 2 ≤ ((Nat.div (Nat.add lllNat 1) 2 : Nat) : ℝ) := by
        simpa using nat_ceil_div_ge128 (a := lllNat) (b := 2) (by decide)
      simp only [dualGapPrefix132, Nat.cast_zero, add_zero, Nat.cast_ofNat]
      linarith
  | k + 3, _, hdom => by
      set m := k + 2
      have hm2 : 2 ≤ m := by omega
      have hdom_prev : (1 ≤ a ∧ a + m ≤ β₁) ∨ (β₁ ≤ a ∧ a + m < s) := by
        rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, by omega⟩
      have ih := dualGapPrefix132_sound hprof m hm2 hdom_prev
      have hcond : (1 ≤ a ∧ a < a + m ∧ a + m ≤ β₁) ∨ (β₁ ≤ a ∧ a < a + m ∧ a + m < s) := by
        rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr ⟨h1, by omega, by omega⟩
      have hdual := hprof.hdual a (a + m) hcond
      have hL_eq : a + m + 1 - a = m + 1 := by omega
      rw [hL_eq] at hdual
      have hL128 : m + 1 ≤ 137 := by
        have := hprof.hβ128; have := hprof.hs_hi
        rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hln : lnGb137Fast (m + 1) = lnGbCENat137 (m + 1) := lnGb137Fast_eq hL128
      have hstep_ceil : ((lnGbCENat137 (m + 1) + slackNat : Nat) : ℝ) / (m : ℝ) ≤
          (dualGapStep132 (m + 1) slackNat : ℝ) := by
        unfold dualGapStep132
        rw [show Nat.sub (m + 1) 2 = Nat.sub m 1 by rfl, show Nat.sub (m + 1) 1 = m by rfl, hln]
        simpa [nat_add_eq] using nat_ceil_div_ge128 (a := lnGbCENat137 (m + 1) + slackNat) (b := m) (by omega)
      have hIco : ∑ r ∈ Finset.Ico a (a + (m + 1)), u r =
          (∑ r ∈ Finset.Ico a (a + m), u r) + u (a + m) := by
        rw [show a + (m + 1) = (a + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_eq : (∑ r ∈ Finset.Ico a (a + m), u r) / (m : ℝ) -
          (∑ r ∈ Finset.Ico a (a + (m + 1)), u r) / ((m + 1 : Nat) : ℝ) =
          ((∑ r ∈ Finset.Ico a (a + m), u r) - (m : ℝ) * u (a + m)) / ((m : ℝ) * ((m + 1 : Nat) : ℝ)) := by
        rw [hIco]; field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring
      have hdiff_le : (∑ r ∈ Finset.Ico a (a + m), u r) / (m : ℝ) -
          (∑ r ∈ Finset.Ico a (a + (m + 1)), u r) / ((m + 1 : Nat) : ℝ) ≤
          (dualGapStep132 (m + 1) slackNat : ℝ) / 16777216 := by
        rw [hdiff_eq]
        have h1 := div_le_div_of_nonneg_right hdual (by positivity : (0 : ℝ) ≤ (m : ℝ) * ((m + 1 : Nat) : ℝ))
        have hrhs_eq : (((m + 1) * (lnGbCENat137 (m + 1) + slackNat) : Nat) : ℝ) / 16777216 /
            ((m : ℝ) * ((m + 1 : Nat) : ℝ)) =
            (((lnGbCENat137 (m + 1) + slackNat : Nat) : ℝ) / (m : ℝ)) / 16777216 := by
          rw [Nat.cast_mul]; field_simp [hm_pos.ne', hm1_pos.ne']
        rw [show m + 1 - 1 = m by omega] at h1
        rw [hrhs_eq] at h1
        exact h1.trans (div_le_div_of_nonneg_right hstep_ceil (by norm_num))
      have hpref : dualGapPrefix132 slackNat (k + 3) = dualGapPrefix132 slackNat m + dualGapStep132 (m + 1) slackNat := rfl
      rw [hpref, show k + 3 = m + 1 by dsimp [m]]
      push_cast at hdiff_le ⊢
      linarith

theorem dualHKZ_diff_le132 {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) {a b : Nat}
    (hab : a ≤ b) (hdom : (1 ≤ a ∧ b ≤ β₁) ∨ (β₁ ≤ a ∧ b < s)) :
    u a - u b ≤ (dualGapNat132 lllNat slackNat (b - a) : ℝ) / 16777216 := by
  by_cases h0 : b - a = 0
  · have : b = a := by omega
    subst this; simp [dualGapNat132]
  · by_cases h1 : b - a = 1
    · have hb : b = a + 1 := by omega
      subst hb
      have has : a < s - 1 := by have := hprof.hs_lo; rcases hdom with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      simpa [dualGapNat132, h1] using hprof.hlll a has
    · set g := b - a with hg_def
      have hg2 : 2 ≤ g := by omega
      have hb_eq : a + g = b := by omega
      have hdom' : (1 ≤ a ∧ a + g ≤ β₁) ∨ (β₁ ≤ a ∧ a + g < s) := by rwa [hb_eq]
      have hpref := dualGapPrefix132_sound hprof g hg2 hdom'
      have hcond : (1 ≤ a ∧ a < a + g ∧ a + g ≤ β₁) ∨ (β₁ ≤ a ∧ a < a + g ∧ a + g < s) := by
        rcases hdom' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨h1', by omega, h2'⟩
        · exact Or.inr ⟨h1', by omega, h2'⟩
      have hdual := hprof.hdual a (a + g) hcond
      dsimp only [] at hdual
      have hL_eq : a + g + 1 - a = g + 1 := by omega
      rw [hL_eq, show g + 1 - 1 = g by omega] at hdual
      have hL128 : g + 1 ≤ 137 := by
        have := hprof.hβ128; have := hprof.hs_hi
        rcases hdom' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
      have hln : lnGb137Fast (g + 1) = lnGbCENat137 (g + 1) := lnGb137Fast_eq hL128
      have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have htail : (∑ r ∈ Finset.Ico a (a + g), u r) / (g : ℝ) - u (a + g) ≤
          ((Nat.div (Nat.add (Nat.mul (Nat.add g 1) (Nat.add (lnGb137Fast (Nat.add g 1)) slackNat)) (Nat.sub g 1)) g : Nat) : ℝ) / 16777216 := by
        have h1 := div_le_div_of_nonneg_right hdual hg_pos.le
        have hlhs : ((∑ r ∈ Finset.Ico a (a + g), u r) - (g : ℝ) * u (a + g)) / (g : ℝ) =
            (∑ r ∈ Finset.Ico a (a + g), u r) / (g : ℝ) - u (a + g) := by
          field_simp [hg_pos.ne']
        have hceil := nat_ceil_div_ge128 (a := (g + 1) * (lnGbCENat137 (g + 1) + slackNat)) (b := g) (by omega)
        rw [hlhs] at h1
        have hrhs : (((g + 1) * (lnGbCENat137 (g + 1) + slackNat) : Nat) : ℝ) / 16777216 / (g : ℝ) =
            ((((g + 1) * (lnGbCENat137 (g + 1) + slackNat) : Nat) : ℝ) / (g : ℝ)) / 16777216 := by ring
        rw [hrhs] at h1
        have hceil' : ((((g + 1) * (lnGbCENat137 (g + 1) + slackNat) : Nat) : ℝ) / (g : ℝ)) ≤
            ((Nat.div (Nat.add (Nat.mul (Nat.add g 1) (Nat.add (lnGb137Fast (Nat.add g 1)) slackNat)) (Nat.sub g 1)) g : Nat) : ℝ) := by
          simpa [nat_add_eq, nat_mul_eq, hln] using hceil
        exact h1.trans (div_le_div_of_nonneg_right hceil' (by norm_num))
      have hdg : dualGapNat132 lllNat slackNat g =
          Nat.div (Nat.add lllNat 1) 2 + dualGapPrefix132 slackNat g +
          Nat.div (Nat.add (Nat.mul (Nat.add g 1) (Nat.add (lnGb137Fast (Nat.add g 1)) slackNat)) (Nat.sub g 1)) g := by
        obtain ⟨g2, hg2_eq⟩ : ∃ g2, g = g2 + 2 := ⟨g - 2, by omega⟩
        rw [hg2_eq]; unfold dualGapNat132; simp only [nat_add_eq]; omega
      rw [hb_eq] at hpref htail
      rw [hdg]
      push_cast
      linarith

private theorem p0DualLoGap132_sound {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) {j : Nat} (hj2 : 2 ≤ j) (hjβ : j ≤ β₁) :
    u 0 - u j ≤ (p0DualLoGap132 β₁ slackNat j : ℝ) / 16777216 := by
  have hβ128 := hprof.hβ128
  unfold p0DualLoGap132
  by_cases hlt : j < β₁
  · rw [nat_blt_true' hlt]; simp only [↓reduceIte]
    have hp0 := hprof.hp0 (j + 1) (by omega) (by omega)
    have hdual := hprof.hdual 1 j (Or.inl ⟨le_rfl, by omega, hjβ⟩)
    dsimp only [] at hp0 hdual
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j)] at hp0
    rw [show j + 1 - 1 - 1 = j - 1 by omega, show j + 1 - 1 = j by omega] at hdual
    rw [show j + 1 - 1 = j by omega] at hp0
    have hcomb : (j : ℝ) * (u 0 - u j) ≤
        ((((j + 1) * (lnGbCENat137 (j + 1) + slackNat) + j * (lnGbCENat137 j + slackNat) : Nat) : ℝ)) / 16777216 := by
      have hj1R : ((j - 1 : Nat) : ℝ) * u j + u j = (j : ℝ) * u j := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast at hp0 hdual ⊢; linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv := div_le_div_of_nonneg_right hcomb hj_pos.le
    have hlhs : (j : ℝ) * (u 0 - u j) / (j : ℝ) = u 0 - u j := by field_simp [hj_pos.ne']
    rw [hlhs] at hdiv
    have hln1 : lnGb137Fast (j + 1) = lnGbCENat137 (j + 1) := lnGb137Fast_eq (by omega)
    have hln2 : lnGb137Fast j = lnGbCENat137 j := lnGb137Fast_eq (by omega)
    have hceil := nat_ceil_div_ge128 (a := (j + 1) * (lnGbCENat137 (j + 1) + slackNat) + j * (lnGbCENat137 j + slackNat)) (b := j) (by omega)
    have hrhs : ((((j + 1) * (lnGbCENat137 (j + 1) + slackNat) + j * (lnGbCENat137 j + slackNat) : Nat) : ℝ) / 16777216) / (j : ℝ) =
        (((((j + 1) * (lnGbCENat137 (j + 1) + slackNat) + j * (lnGbCENat137 j + slackNat) : Nat) : ℝ) / (j : ℝ))) / 16777216 := by ring
    rw [hrhs] at hdiv
    have hceil' : (((j + 1) * (lnGbCENat137 (j + 1) + slackNat) + j * (lnGbCENat137 j + slackNat) : Nat) : ℝ) / (j : ℝ) ≤
        ((Nat.div (Nat.add (Nat.add (Nat.mul (Nat.add j 1) (Nat.add (lnGb137Fast (Nat.add j 1)) slackNat))
            (Nat.mul j (Nat.add (lnGb137Fast j) slackNat))) (Nat.sub j 1)) j : Nat) : ℝ) := by
      simpa [nat_add_eq, nat_mul_eq, hln1, hln2] using hceil
    exact hdiv.trans (div_le_div_of_nonneg_right hceil' (by norm_num))
  · have hj_eq : j = β₁ := by omega
    subst j
    have hf : Nat.blt β₁ β₁ = false := by
      cases hb : Nat.blt β₁ β₁; rfl; exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hp0 := hprof.hp0 β₁ hprof.hβ le_rfl
    have hdual := hprof.hdual 1 β₁ (Or.inl ⟨le_rfl, by omega, le_rfl⟩)
    dsimp only [] at hp0 hdual
    rw [show β₁ + 1 - 1 = β₁ by omega] at hdual
    have hcomb : ((β₁ - 1 : Nat) : ℝ) * (u 0 - u β₁) ≤
        (((2 * (β₁ * (lnGbCENat137 β₁ + slackNat)) : Nat) : ℝ)) / 16777216 := by
      push_cast at hp0 hdual ⊢; linarith
    have hm_pos : (0 : ℝ) < ((β₁ - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
    have hlhs : ((β₁ - 1 : Nat) : ℝ) * (u 0 - u β₁) / ((β₁ - 1 : Nat) : ℝ) = u 0 - u β₁ := by field_simp [hm_pos.ne']
    rw [hlhs] at hdiv
    have hln : lnGb137Fast β₁ = lnGbCENat137 β₁ := lnGb137Fast_eq hβ128
    have hceil := nat_ceil_div_ge128 (a := 2 * (β₁ * (lnGbCENat137 β₁ + slackNat))) (b := β₁ - 1) (by omega)
    have hrhs : (((2 * (β₁ * (lnGbCENat137 β₁ + slackNat)) : Nat) : ℝ) / 16777216) / ((β₁ - 1 : Nat) : ℝ) =
        (((2 * (β₁ * (lnGbCENat137 β₁ + slackNat)) : Nat) : ℝ) / ((β₁ - 1 : Nat) : ℝ)) / 16777216 := by ring
    rw [hrhs] at hdiv
    have hceil' : ((2 * (β₁ * (lnGbCENat137 β₁ + slackNat)) : Nat) : ℝ) / ((β₁ - 1 : Nat) : ℝ) ≤
        ((Nat.div (Nat.add (Nat.mul 2 (Nat.mul β₁ (Nat.add (lnGb137Fast β₁) slackNat))) (Nat.sub β₁ 2)) (Nat.sub β₁ 1) : Nat) : ℝ) := by
      simpa [nat_add_eq, nat_mul_eq, nat_sub_eq, show β₁ - 1 - 1 = β₁ - 2 by omega, hln] using hceil
    exact hdiv.trans (div_le_div_of_nonneg_right hceil' (by norm_num))

private theorem pbDualLoGap132_sound {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) (hβ3 : 3 ≤ β₁)
    {j : Nat} (hj_lo : β₁ < j) (hj_hi : j + 1 ≤ min pbCap s) :
    u 0 - u j ≤ (pbDualLoGap132 β₁ slackNat j : ℝ) / 16777216 := by
  have hbase := p0DualLoGap132_sound hprof (j := β₁ - 1) (by omega) (by omega)
  set m := j + 1 - β₁
  have hm2 : 2 ≤ m := by omega
  have hpb := hprof.hpb (j + 1) (by omega) hj_hi
  have hdual := hprof.hdual β₁ j (Or.inr ⟨le_rfl, hj_lo, by omega⟩)
  dsimp only [] at hpb hdual
  have hLb : j + 1 - (β₁ - 1) = m + 1 := by omega
  have hLd : j + 1 - β₁ = m := rfl
  rw [hLb, show m + 1 - 1 = m by omega] at hpb
  rw [hLd] at hdual
  have hIco : ∑ r ∈ Finset.Ico β₁ (j + 1), u r = (∑ r ∈ Finset.Ico β₁ j, u r) + u j :=
    Finset.sum_Ico_succ_top (by omega) u
  rw [hIco] at hpb
  have hcomb : (m : ℝ) * (u (β₁ - 1) - u j) ≤
      ((((m + 1) * (lnGbCENat137 (m + 1) + pbSlackOf slackNat) + m * (lnGbCENat137 m + slackNat) : Nat) : ℝ)) / 16777216 := by
    have hm1R : ((m - 1 : Nat) : ℝ) * u j + u j = (m : ℝ) * u j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at hpb hdual ⊢; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
  have hlhs : (m : ℝ) * (u (β₁ - 1) - u j) / (m : ℝ) = u (β₁ - 1) - u j := by field_simp [hm_pos.ne']
  rw [hlhs] at hdiv
  have hm1_128 : m + 1 ≤ 137 := by have := hprof.hβ128; have := hprof.hpb_hi; omega
  have hln1 : lnGb137Fast (m + 1) = lnGbCENat137 (m + 1) := lnGb137Fast_eq hm1_128
  have hln2 : lnGb137Fast m = lnGbCENat137 m := lnGb137Fast_eq (by omega)
  have hceil := nat_ceil_div_ge128 (a := (m + 1) * (lnGbCENat137 (m + 1) + pbSlackOf slackNat) + m * (lnGbCENat137 m + slackNat)) (b := m) (by omega)
  unfold pbDualLoGap132; dsimp only []
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
  rw [show j + 1 - β₁ = m by rfl, hln1, hln2]
  have hrhs : ((((m + 1) * (lnGbCENat137 (m + 1) + pbSlackOf slackNat) + m * (lnGbCENat137 m + slackNat) : Nat) : ℝ) / 16777216) / (m : ℝ) =
      ((((m + 1) * (lnGbCENat137 (m + 1) + pbSlackOf slackNat) + m * (lnGbCENat137 m + slackNat) : Nat) : ℝ) / (m : ℝ)) / 16777216 := by ring
  rw [hrhs] at hdiv
  have hceil' : (((m + 1) * (lnGbCENat137 (m + 1) + pbSlackOf slackNat) + m * (lnGbCENat137 m + slackNat) : Nat) : ℝ) / (m : ℝ) ≤
      ((Nat.div ((m + 1) * (lnGbCENat137 (m + 1) + pbSlackOf slackNat) + m * (lnGbCENat137 m + slackNat) + (m - 1)) m : Nat) : ℝ) := by
    simpa [nat_add_eq, nat_sub_eq] using hceil
  have h1 := hdiv.trans (div_le_div_of_nonneg_right hceil' (by norm_num))
  push_cast
  linarith

private theorem checkRootLo132_sound {s β₁ pbCap lllNat slackNat j loShift : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) (hj1 : 1 ≤ j) (hjs : j < s)
    (w : RootLoWitness132) (hchk : checkRootLo132 s β₁ pbCap lllNat slackNat j loShift w = true) :
    ((loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u j := by
  have hu0 := hprof.hu0_lo
  have hU0_lo : (U0_LO_132 : ℝ) = 20000 := by unfold U0_LO_132; norm_num
  cases w with
  | lllZero =>
    unfold checkRootLo132 at hchk
    have hle : loShift + (U0_LO_132 + j * lllNat) ≤ CUT_SHIFT := Nat.le_of_ble_eq_true hchk
    have hleR : (loShift : ℝ) + ((U0_LO_132 : ℝ) + (j : ℝ) * (lllNat : ℝ)) ≤ (CUT_SHIFT : ℝ) := by exact_mod_cast hle
    have htele := lll_tele_sub128 hprof.hlll (a := 0) (b := j) (Nat.zero_le j) hjs
    simp only [Nat.sub_zero] at htele
    linarith
  | p0DualLo =>
    unfold checkRootLo132 at hchk
    simp only [Bool.and_eq_true, nat_add_eq] at hchk
    rcases hchk with ⟨⟨hj2_b, hjβ_b⟩, hle_b⟩
    have hj2 : 2 ≤ j := Nat.le_of_ble_eq_true hj2_b
    have hjβ : j ≤ β₁ := Nat.le_of_ble_eq_true hjβ_b
    have hleR : (loShift : ℝ) + ((U0_LO_132 : ℝ) + (p0DualLoGap132 β₁ slackNat j : ℝ)) ≤ (CUT_SHIFT : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hle_b
    have hgap := p0DualLoGap132_sound hprof hj2 hjβ
    linarith
  | pbDualLo =>
    unfold checkRootLo132 at hchk; dsimp only [] at hchk
    simp only [Bool.and_eq_true, nat_add_eq] at hchk
    rcases hchk with ⟨⟨⟨hβ3_b, hβj_b⟩, hjcap_b⟩, hle_b⟩
    have hβ3 : 3 ≤ β₁ := Nat.le_of_ble_eq_true hβ3_b
    have hβj : β₁ < j := Nat.le_of_ble_eq_true hβj_b
    have hcap_eq : (if Nat.ble pbCap s then pbCap else s) = min pbCap s := by
      by_cases h : pbCap ≤ s
      · rw [Nat.ble_eq_true_of_le h, ite_eq_left rfl, Nat.min_eq_left h]
      · have hf : Nat.ble pbCap s = false := by cases hb : Nat.ble pbCap s; rfl; exact absurd (Nat.le_of_ble_eq_true hb) h
        rw [hf, ite_eq_right (by decide), Nat.min_eq_right (by omega)]
    have hjcap : j + 1 ≤ min pbCap s := by
      rw [← hcap_eq]; exact Nat.le_of_ble_eq_true hjcap_b
    have hleR : (loShift : ℝ) + ((U0_LO_132 : ℝ) + (pbDualLoGap132 β₁ slackNat j : ℝ)) ≤ (CUT_SHIFT : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hle_b
    have hgap := pbDualLoGap132_sound hprof hβ3 hβj hjcap
    linarith
  | pbDualLoTail =>
    unfold checkRootLo132 at hchk; dsimp only [] at hchk
    simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
    rcases hchk with ⟨⟨⟨hβ3_b, hcap_b⟩, hcapj_b⟩, hle_b⟩
    have hβ3 : 3 ≤ β₁ := Nat.le_of_ble_eq_true hβ3_b
    have hcap_eq : (if Nat.ble pbCap s then pbCap else s) = min pbCap s := by
      by_cases h : pbCap ≤ s
      · rw [Nat.ble_eq_true_of_le h, ite_eq_left rfl, Nat.min_eq_left h]
      · have hf : Nat.ble pbCap s = false := by cases hb : Nat.ble pbCap s; rfl; exact absurd (Nat.le_of_ble_eq_true hb) h
        rw [hf, ite_eq_right (by decide), Nat.min_eq_right (by omega)]
    rw [hcap_eq] at hcap_b hcapj_b hle_b
    have hcap_gt : β₁ + 1 < min pbCap s := Nat.le_of_ble_eq_true hcap_b
    have hcapj : min pbCap s ≤ j := Nat.le_of_ble_eq_true hcapj_b
    have hleR : (loShift : ℝ) + ((U0_LO_132 : ℝ) +
        ((pbDualLoGap132 β₁ slackNat (min pbCap s - 1) : ℝ) +
         (((j - (min pbCap s - 1) : Nat) : ℝ) * (lllNat : ℝ)))) ≤ (CUT_SHIFT : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hle_b
    have hgap := pbDualLoGap132_sound hprof hβ3 (j := min pbCap s - 1) (by omega) (by omega)
    have htele := lll_tele_sub128 hprof.hlll (a := min pbCap s - 1) (b := j) (by omega) hjs
    linarith

private theorem checkRootHi132_sound {s β₁ pbCap lllNat slackNat j hiShift : Nat} {u : Nat → ℝ}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) (hj1 : 1 ≤ j) (hjs : j < s)
    (hchk : checkRootHi132 s β₁ lllNat slackNat j hiShift = true) :
    u j ≤ ((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
  have htrim := hprof.htrim
  have hu0 := hprof.hu0_hi
  have hU0_hi : (U0_HI_132 : ℝ) = 83886080 := by unfold U0_HI_132; norm_num
  have hs_lo := hprof.hs_lo
  unfold checkRootHi132 at hchk; dsimp only [] at hchk
  by_cases hβj : β₁ ≤ j
  · rw [Nat.ble_eq_true_of_le hβj] at hchk; simp only [↓reduceIte, nat_add_eq, nat_sub_eq] at hchk
    have hleR : (CUT_SHIFT : ℝ) + ((U0_HI_132 : ℝ) + (dualGapNat132 lllNat slackNat (s - 1 - j) : ℝ)) ≤ (hiShift : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hchk
    have hgap := dualHKZ_diff_le132 hprof (a := j) (b := s - 1) (by omega) (Or.inr ⟨hβj, by omega⟩)
    linarith
  · have hf : Nat.ble β₁ j = false := by cases hb : Nat.ble β₁ j; rfl; exact absurd (Nat.le_of_ble_eq_true hb) hβj
    rw [hf] at hchk; simp only [Bool.false_eq_true, ↓reduceIte, nat_add_eq, nat_sub_eq] at hchk
    have hleR : (CUT_SHIFT : ℝ) + ((U0_HI_132 : ℝ) +
        ((dualGapNat132 lllNat slackNat (β₁ - j) : ℝ) +
         (dualGapNat132 lllNat slackNat (s - 1 - β₁) : ℝ))) ≤ (hiShift : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hchk
    have hgap1 := dualHKZ_diff_le132 hprof (a := j) (b := β₁) (by omega) (Or.inl ⟨hj1, le_rfl⟩)
    have hgap2 := dualHKZ_diff_le132 hprof (a := β₁) (b := s - 1) (by omega) (Or.inr ⟨le_rfl, by omega⟩)
    linarith

private theorem checkLeafLo132_sound {s β₁ pbCap lllNat slackNat dBox j loShift rootLo : Nat}
    {u : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) (hcuts : CutsHold s u cuts)
    (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (hroot : ((rootLo : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u j)
    (w : LeafWitness132) (hchk : checkLeafLo132 s β₁ pbCap lllNat slackNat dBox j loShift rootLo cuts w = true) :
    ((loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u j := by
  cases w with
  | root =>
    unfold checkLeafLo132 at hchk
    have hle : (loShift : ℝ) ≤ (rootLo : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk
    linarith
  | cutLLL idx =>
    dsimp only [checkLeafLo132] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | true => rw [hget] at hchk; simp at hchk
      | false =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
        have hij : i ≤ j := Nat.le_of_ble_eq_true hchk.1
        have hleR : (loShift : ℝ) + ((j - i : Nat) : ℝ) * (lllNat : ℝ) ≤ (cutNat : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hcut := cutsHold_get128 cuts idx (i, false, cutNat) hcuts hget
        simp only [Bool.false_eq_true, ↓reduceIte] at hcut
        have htele := lll_tele_sub128 hprof.hlll hij hjs
        linarith [hcut.2.2]
  | cutDual idx =>
    dsimp only [checkLeafLo132] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | true => rw [hget] at hchk; simp at hchk
      | false =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, nat_add_eq, nat_sub_eq] at hchk
        have hij : i < j := Nat.le_of_ble_eq_true hchk.1.1
        have hdom : (1 ≤ i ∧ j ≤ β₁) ∨ (β₁ ≤ i ∧ j < s) := by
          rcases hchk.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
          · exact Or.inr ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
        have hleR : (loShift : ℝ) + (dualGapNat132 lllNat slackNat (j - i) : ℝ) ≤ (cutNat : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hcut := cutsHold_get128 cuts idx (i, false, cutNat) hcuts hget
        simp only [Bool.false_eq_true, ↓reduceIte] at hcut
        have hdg := dualHKZ_diff_le132 hprof (le_of_lt hij) hdom
        linarith [hcut.2.2]
  | cutDual2 idx =>
    dsimp only [checkLeafLo132] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | true => rw [hget] at hchk; simp at hchk
      | false =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hchk
        have hi1 : 1 ≤ i := Nat.le_of_ble_eq_true hchk.1.1.1.1
        have hiβ : i < β₁ := Nat.le_of_ble_eq_true hchk.1.1.1.2
        have hβj : β₁ < j := Nat.le_of_ble_eq_true hchk.1.1.2
        have hjs' : j < s := Nat.le_of_ble_eq_true hchk.1.2
        have hleR : (loShift : ℝ) + ((dualGapNat132 lllNat slackNat (β₁ - i) : ℝ) +
            (dualGapNat132 lllNat slackNat (j - β₁) : ℝ)) ≤ (cutNat : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hcut := cutsHold_get128 cuts idx (i, false, cutNat) hcuts hget
        simp only [Bool.false_eq_true, ↓reduceIte] at hcut
        have hdg1 := dualHKZ_diff_le132 hprof (le_of_lt hiβ) (Or.inl ⟨hi1, le_refl β₁⟩)
        have hdg2 := dualHKZ_diff_le132 hprof (le_of_lt hβj) (Or.inr ⟨le_refl β₁, hjs'⟩)
        linarith [hcut.2.2]
  | tele tw =>
    dsimp only [checkLeafLo132] at hchk; simp only [nat_mul_eq] at hchk
    have ht := sd137TeleCheck_sound hprof hcuts hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitNeg j) 1 i * u i = -u j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (CUT_SHIFT : ℝ) - (dBox : ℝ) * (loShift : ℝ)) / 16777216 =
      (dBox : ℝ) * (((CUT_SHIFT : ℝ) - (loShift : ℝ)) / 16777216) by ring]

private theorem checkLeafHi132_sound {s β₁ pbCap lllNat slackNat dBox j hiShift rootHi : Nat}
    {u : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) (hcuts : CutsHold s u cuts)
    (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (hroot : u j ≤ ((rootHi : ℝ) - (CUT_SHIFT : ℝ)) / 16777216)
    (w : LeafWitness132) (hchk : checkLeafHi132 s β₁ pbCap lllNat slackNat dBox j hiShift rootHi cuts w = true) :
    u j ≤ ((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
  cases w with
  | root =>
    unfold checkLeafHi132 at hchk
    have hle : (rootHi : ℝ) ≤ (hiShift : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk
    linarith
  | cutLLL idx =>
    dsimp only [checkLeafHi132] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | false => rw [hget] at hchk; simp at hchk
      | true =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
        have hji : j ≤ i := Nat.le_of_ble_eq_true hchk.1
        have hleR : (cutNat : ℝ) + ((i - j : Nat) : ℝ) * (lllNat : ℝ) ≤ (hiShift : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hcut := cutsHold_get128 cuts idx (i, true, cutNat) hcuts hget
        simp only [↓reduceIte] at hcut
        have htele := lll_tele_sub128 hprof.hlll hji hcut.2.1
        linarith [hcut.2.2]
  | cutDual idx =>
    dsimp only [checkLeafHi132] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | false => rw [hget] at hchk; simp at hchk
      | true =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, nat_add_eq, nat_sub_eq] at hchk
        have hji : j < i := Nat.le_of_ble_eq_true hchk.1.1
        have hdom : (1 ≤ j ∧ i ≤ β₁) ∨ (β₁ ≤ j ∧ i < s) := by
          rcases hchk.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
          · exact Or.inr ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
        have hleR : (cutNat : ℝ) + (dualGapNat132 lllNat slackNat (i - j) : ℝ) ≤ (hiShift : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hcut := cutsHold_get128 cuts idx (i, true, cutNat) hcuts hget
        simp only [↓reduceIte] at hcut
        have hdg := dualHKZ_diff_le132 hprof (le_of_lt hji) hdom
        linarith [hcut.2.2]
  | cutDual2 idx =>
    dsimp only [checkLeafHi132] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | false => rw [hget] at hchk; simp at hchk
      | true =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hchk
        have hj1' : 1 ≤ j := Nat.le_of_ble_eq_true hchk.1.1.1.1
        have hjβ : j < β₁ := Nat.le_of_ble_eq_true hchk.1.1.1.2
        have hβi : β₁ < i := Nat.le_of_ble_eq_true hchk.1.1.2
        have his' : i < s := Nat.le_of_ble_eq_true hchk.1.2
        have hleR : (cutNat : ℝ) + ((dualGapNat132 lllNat slackNat (β₁ - j) : ℝ) +
            (dualGapNat132 lllNat slackNat (i - β₁) : ℝ)) ≤ (hiShift : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hcut := cutsHold_get128 cuts idx (i, true, cutNat) hcuts hget
        simp only [↓reduceIte] at hcut
        have hdg1 := dualHKZ_diff_le132 hprof (le_of_lt hjβ) (Or.inl ⟨hj1', le_refl β₁⟩)
        have hdg2 := dualHKZ_diff_le132 hprof (le_of_lt hβi) (Or.inr ⟨le_refl β₁, his'⟩)
        linarith [hcut.2.2]
  | tele tw =>
    dsimp only [checkLeafHi132] at hchk; simp only [nat_mul_eq] at hchk
    have ht := sd137TeleCheck_sound hprof hcuts hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitPos j) 1 i * u i = u j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (hiShift : ℝ) - (dBox : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 =
      (dBox : ℝ) * (((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) by ring]

private lemma checkSecantCoordsList132_getElem {s β₁ pbCap lllNat slackNat : Nat}
    {cuts : List (Nat × Bool × Nat)} {cert : SecantLeafCert132} :
    ∀ (j0 : Nat) (rbs : List RootBound132) (ccs : List SecantCoordCert132),
      checkSecantCoordsList132 s β₁ pbCap lllNat slackNat cuts cert j0 rbs ccs = true →
      rbs.length = ccs.length ∧
      ∀ (k : Nat) (hk : k < ccs.length) (hkr : k < rbs.length),
        checkSecantCoordAt132 s β₁ pbCap lllNat slackNat cuts cert (j0 + k) rbs[k] ccs[k] = true
  | _, [], [], _ => ⟨rfl, fun _ hk _ => by simp at hk⟩
  | _, [], _ :: _, h => by simp [checkSecantCoordsList132] at h
  | _, _ :: _, [], h => by simp [checkSecantCoordsList132] at h
  | j0, rb :: rbRest, cc :: ccRest, h => by
      unfold checkSecantCoordsList132 at h; simp only [Bool.and_eq_true, nat_add_eq] at h
      obtain ⟨hlen, ih⟩ := checkSecantCoordsList132_getElem (j0 + 1) rbRest ccRest h.2
      refine ⟨by simp [hlen], fun k hk hkr => ?_⟩
      cases k with
      | zero => simpa using h.1
      | succ k' =>
        have hk' : k' < ccRest.length := by simpa using hk
        have hkr' : k' < rbRest.length := by simpa using hkr
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih k' hk' hkr'

private lemma secantSlopeList132_getD : ∀ (l : List SecantCoordCert132) (k : Nat),
    (secantSlopeList132 l).getD k 0 = (l[k]?.map (fun cc => cc.slopeNum)).getD 0
  | [], _ => by simp [secantSlopeList132]
  | _ :: _, 0 => by simp [secantSlopeList132]
  | _ :: rest, k + 1 => by simpa [secantSlopeList132] using secantSlopeList132_getD rest k

private lemma secantSumSlopes132_eq : ∀ (l : List SecantCoordCert132),
    (secantSumSlopes132 l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.slopeNum)).getD 0 : ℝ)
  | [] => by simp [secantSumSlopes132]
  | cc :: rest => by
      simp only [secantSumSlopes132, nat_add_eq, Nat.cast_add, List.length_cons]
      rw [Finset.sum_range_succ', secantSumSlopes132_eq rest]
      simp [add_comm]

private lemma secantSumBShifts132_eq : ∀ (l : List SecantCoordCert132),
    (secantSumBShifts132 l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.bShiftNum)).getD 0 : ℝ)
  | [] => by simp [secantSumBShifts132]
  | cc :: rest => by
      simp only [secantSumBShifts132, nat_add_eq, Nat.cast_add, List.length_cons]
      rw [Finset.sum_range_succ', secantSumBShifts132_eq rest]
      simp [add_comm]

private lemma sum_Ico_eq_range_shift128 (f : Nat → ℝ) (n : Nat) :
    ∑ j ∈ Finset.Ico 1 (n + 1), f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]

private theorem checkSecantLeaf132_sound {s β₁ pbCap lllNat slackNat nodeCap : Nat}
    {rootBox : List RootBound132} {cuts : List (Nat × Bool × Nat)} (cert : SecantLeafCert132)
    (hrLen : rootBox.length = s - 1)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j)))
    (hroot : ∀ (k : Nat) (hk : k < rootBox.length),
      ((rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216)
    (hcuts : CutsHold s (fun j => Real.log (gsRatio j)) cuts)
    (hchk : checkSecantLeaf132 s β₁ pbCap lllNat slackNat nodeCap rootBox cuts cert = true) :
    ∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3 := by
  unfold checkSecantLeaf132 at hchk
  simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1_b, hs137_b⟩, hc1_b⟩, hc50_b⟩, hsSl_b⟩, hdBox_b⟩, hdMain_b⟩, hcap_b⟩, hlen_b⟩, hcx_b⟩, hcoords_b⟩, hmain_b⟩, hexp_b⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hs137 : s ≤ 137 := Nat.le_of_ble_eq_true hs137_b
  have hs148 : s ≤ 148 := by omega
  have hc1 : 1 ≤ cert.c := Nat.le_of_ble_eq_true hc1_b
  have hc50 : cert.c ≤ 50 := Nat.le_of_ble_eq_true hc50_b
  have hsSl : 0 < cert.sSlope := Nat.le_of_ble_eq_true hsSl_b
  have hdBox : 0 < cert.dBox := Nat.le_of_ble_eq_true hdBox_b
  have hdMain : 0 < cert.dMain := Nat.le_of_ble_eq_true hdMain_b
  have hcap : cert.nodeUB ≤ nodeCap := Nat.le_of_ble_eq_true hcap_b
  have hlen : cert.coords.length = s - 1 := Nat.eq_of_beq_eq_true hlen_b
  have hcxN : (cert.c + 5) * 16777216 ≤ cert.xNum24 := Nat.le_of_ble_eq_true hcx_b
  have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by exact_mod_cast (by omega : 0 < cert.c)
  have hc_ge1 : (1 : ℝ) ≤ (cert.c : ℝ) := by exact_mod_cast hc1
  have hc_le50 : (cert.c : ℝ) ≤ 50 := by exact_mod_cast hc50
  have hsSlR : (0 : ℝ) < (cert.sSlope : ℝ) := by exact_mod_cast hsSl
  have hdMainR : (0 : ℝ) < (cert.dMain : ℝ) := by exact_mod_cast hdMain
  have hexp := (expMulCheckNat_sound hexp_b).2.2
  obtain ⟨_, hcoord_get⟩ := checkSecantCoordsList132_getElem 1 rootBox cert.coords hcoords_b
  set u : Nat → ℝ := fun j => Real.log (gsRatio j)
  have hcoord_all : ∀ j ∈ Finset.Ico 1 s,
      Real.log (theta3 ((cert.c : ℝ) * gsRatio j)) ≤
        (((cert.coords[j - 1]?.map (fun cc => cc.bShiftNum)).getD 0 : ℝ) -
          ((cert.coords[j - 1]?.map (fun cc => cc.slopeNum)).getD 0 : ℝ) * (CUT_SHIFT : ℝ)) /
          ((cert.sSlope : ℝ) * 16777216) +
        (weightValR (.negList (secantSlopeList132 cert.coords)) 1 j * u j) / (cert.sSlope : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjs : j < s := (Finset.mem_Ico.mp hj).2
    have hk : j - 1 < cert.coords.length := by omega
    have hkr : j - 1 < rootBox.length := by omega
    have hcat := hcoord_get (j - 1) hk hkr
    rw [show 1 + (j - 1) = j by omega] at hcat
    unfold checkSecantCoordAt132 at hcat
    simp only [Bool.and_eq_true, nat_add_eq, nat_mul_eq] at hcat
    rcases hcat with ⟨⟨⟨⟨⟨⟨hlh_b, hloW_b⟩, hhiW_b⟩, hthLo_b⟩, hthHi_b⟩, hsecLo_b⟩, hsecHi_b⟩
    set cc := cert.coords[j - 1]
    set rb := rootBox[j - 1]
    have hroot_j := hroot (j - 1) hkr
    rw [show j - 1 + 1 = j by omega] at hroot_j
    have hlo_le_hi : ((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤
        ((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
      have : (cc.loShift : ℝ) ≤ (cc.hiShift : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hlh_b
      linarith
    have hu_lo : ((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ u j :=
      checkLeafLo132_sound hprof hcuts hdBox hj1 hjs hroot_j.1 cc.loW hloW_b
    have hu_hi : u j ≤ ((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 :=
      checkLeafHi132_sound hprof hcuts hdBox hj1 hjs hroot_j.2 cc.hiW hhiW_b
    have hthLo := (checkThetaEndNat_sound hthLo_b).2
    have hthHi := (checkThetaEndNat_sound hthHi_b).2
    have hsecLoR : (cert.sSlope : ℝ) * (cc.fLo24 : ℝ) + (cc.slopeNum : ℝ) * (cc.loShift : ℝ) ≤ (cc.bShiftNum : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hsecLo_b
    have hsecHiR : (cert.sSlope : ℝ) * (cc.fHi24 : ℝ) + (cc.slopeNum : ℝ) * (cc.hiShift : ℝ) ≤ (cc.bShiftNum : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hsecHi_b
    set loR : ℝ := ((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
    set hiR : ℝ := ((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
    set slR : ℝ := (cc.slopeNum : ℝ) / (cert.sSlope : ℝ)
    set bR : ℝ := ((cc.bShiftNum : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) / ((cert.sSlope : ℝ) * 16777216)
    have hL_sec : (cc.fLo24 : ℝ) / 16777216 + slR * loR ≤ bR := by
      dsimp only [slR, loR, bR]
      rw [show (cc.fLo24 : ℝ) / 16777216 + (cc.slopeNum : ℝ) / (cert.sSlope : ℝ) * (((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) =
          ((cert.sSlope : ℝ) * (cc.fLo24 : ℝ) + (cc.slopeNum : ℝ) * (cc.loShift : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) /
            ((cert.sSlope : ℝ) * 16777216) by field_simp [hsSlR.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hR_sec : (cc.fHi24 : ℝ) / 16777216 + slR * hiR ≤ bR := by
      dsimp only [slR, hiR, bR]
      rw [show (cc.fHi24 : ℝ) / 16777216 + (cc.slopeNum : ℝ) / (cert.sSlope : ℝ) * (((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) =
          ((cert.sSlope : ℝ) * (cc.fHi24 : ℝ) + (cc.slopeNum : ℝ) * (cc.hiShift : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) /
            ((cert.sSlope : ℝ) * 16777216) by field_simp [hsSlR.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsec := log_theta3_secant_le hc_pos hu_lo hu_hi hthLo hthHi hL_sec hR_sec
    have hexp_uj : Real.exp (u j) = gsRatio j := Real.exp_log (hpos j hjs)
    rw [hexp_uj] at hsec
    have hget_cc : cert.coords[j - 1]? = some cc := List.getElem?_eq_getElem hk
    have hw_eq : weightValR (.negList (secantSlopeList132 cert.coords)) 1 j = -(cc.slopeNum : ℝ) := by
      simp only [weightValR, secantSlopeList132_getD, hget_cc, Option.map_some, Option.getD_some]
    rw [hget_cc, hw_eq]
    simp only [Option.map_some, Option.getD_some]
    dsimp only [bR, slR] at hsec
    have halg : -(cc.slopeNum : ℝ) * u j / (cert.sSlope : ℝ) = -((cc.slopeNum : ℝ) / (cert.sSlope : ℝ) * u j) := by ring
    linarith
  let fZ : Nat → ℝ := fun u0 => if u0 < s then theta3 ((cert.c : ℝ) * gsRatio u0) else 1
  let fP : Nat → ℝ := fun u0 => (fZ u0 - 1) / 2
  have hfZ_ge1 : ∀ u0, 1 ≤ fZ u0 := fun u0 => by
    dsimp only [fZ]; split_ifs with hu
    · exact theta3_ge_one (mul_pos hc_pos (hpos u0 hu))
    · exact le_rfl
  have hfP_eq : ∀ u0 < s, (theta3 ((cert.c : ℝ) * gsRatio u0) - 1) / 2 ≤ fP u0 := fun u0 hu => by
    dsimp only [fP, fZ]; simp [hu]
  have hg0_ge : (9 : ℝ) / 10 ≤ gsRatio 0 := by
    have hneg : -Real.log (gsRatio 0) ≤ (20000 : ℝ) / 16777216 := hprof.hu0_lo
    have h1 : Real.exp (-Real.log (gsRatio 0)) ≤ Real.exp ((1 : ℝ) / 10) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp ((1 : ℝ) / 10) ≤ (10 : ℝ) / 9 := by
      have hsub := Real.add_one_le_exp (-(1 : ℝ) / 10)
      have he : Real.exp ((1 : ℝ) / 10) * Real.exp (-(1 : ℝ) / 10) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hp : 0 < Real.exp (-(1 : ℝ) / 10) := Real.exp_pos _
      nlinarith
    rw [Real.exp_neg, Real.exp_log (hpos 0 (by omega))] at h1
    have hg0p := hpos 0 (by omega)
    have hinv : (gsRatio 0)⁻¹ ≤ (10 : ℝ) / 9 := h1.trans h2
    have hm := mul_le_mul_of_nonneg_left hinv hg0p.le
    rw [mul_inv_cancel₀ hg0p.ne'] at hm; linarith
  have hfZ0_le3 : fZ 0 ≤ 3 := by
    dsimp only [fZ]; rw [ite_eq_left (by omega : 0 < s)]
    exact theta3_le_three_of_ge_nine_tenths (by nlinarith)
  have hmain_tele := sd137TeleCheck_sound hprof hcuts hmain_b
  have hsum_log : (cert.c : ℝ) + ∑ j ∈ Finset.Ico 1 s, Real.log (theta3 ((cert.c : ℝ) * gsRatio j)) ≤
      (cert.xNum24 : ℝ) / 16777216 := by
    have h1 := Finset.sum_le_sum hcoord_all
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div] at h1
    have hb_eq : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => cc.bShiftNum)).getD 0 : ℝ) =
        (secantSumBShifts132 cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift128, ← hlen, secantSumBShifts132_eq]
      exact Finset.sum_congr rfl fun k _ => by simp
    have hsl_eq : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => cc.slopeNum)).getD 0 : ℝ) =
        (secantSumSlopes132 cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift128, ← hlen, secantSumSlopes132_eq]
      exact Finset.sum_congr rfl fun k _ => by simp
    rw [hb_eq, hsl_eq] at h1
    have hmain_div :
        (∑ j ∈ Finset.Ico 1 s, weightValR (.negList (secantSlopeList132 cert.coords)) 1 j * u j) / (cert.sSlope : ℝ) ≤
          (((cert.dMain * (cert.xNum24 * cert.sSlope + secantSumSlopes132 cert.coords * CUT_SHIFT) : Nat) : ℝ) -
            ((cert.dMain * (cert.c * cert.sSlope * 16777216 + secantSumBShifts132 cert.coords) : Nat) : ℝ)) /
            ((cert.sSlope : ℝ) * (cert.dMain : ℝ) * 16777216) := by
      have hdiv1 := div_le_div_of_nonneg_right hmain_tele (by positivity : (0 : ℝ) ≤ (cert.sSlope : ℝ) * (cert.dMain : ℝ))
      have hlhs_eq : ((cert.dMain : ℝ) * ∑ j ∈ Finset.Ico 1 s, weightValR (.negList (secantSlopeList132 cert.coords)) 1 j * u j) /
          ((cert.sSlope : ℝ) * (cert.dMain : ℝ)) =
        (∑ j ∈ Finset.Ico 1 s, weightValR (.negList (secantSlopeList132 cert.coords)) 1 j * u j) / (cert.sSlope : ℝ) := by
        field_simp [hdMainR.ne', hsSlR.ne']
      rw [hlhs_eq] at hdiv1; convert hdiv1 using 1; ring
    push_cast at hmain_div
    have halg :
        (cert.c : ℝ) +
        (((secantSumBShifts132 cert.coords : ℝ) - (secantSumSlopes132 cert.coords : ℝ) * (CUT_SHIFT : ℝ)) /
            ((cert.sSlope : ℝ) * 16777216) +
          ((cert.dMain : ℝ) * ((cert.xNum24 : ℝ) * (cert.sSlope : ℝ) + (secantSumSlopes132 cert.coords : ℝ) * (CUT_SHIFT : ℝ)) -
            (cert.dMain : ℝ) * ((cert.c : ℝ) * (cert.sSlope : ℝ) * 16777216 + (secantSumBShifts132 cert.coords : ℝ))) /
            ((cert.sSlope : ℝ) * (cert.dMain : ℝ) * 16777216)) =
        (cert.xNum24 : ℝ) / 16777216 := by
      field_simp [hsSlR.ne', hdMainR.ne']; ring
    linarith
  have hprod_exp : Real.exp (cert.c : ℝ) * ∏ j ∈ Finset.Ico 1 s, fZ j ≤
      Real.exp ((cert.xNum24 : ℝ) / 16777216) := by
    have hprod_eq : ∏ j ∈ Finset.Ico 1 s, fZ j =
        Real.exp (∑ j ∈ Finset.Ico 1 s, Real.log (theta3 ((cert.c : ℝ) * gsRatio j))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjs := (Finset.mem_Ico.mp hj).2
      dsimp only [fZ]; rw [ite_eq_left hjs]
      have hth_pos : 0 < theta3 ((cert.c : ℝ) * gsRatio j) := by
        linarith [theta3_ge_one (mul_pos hc_pos (hpos j hjs))]
      exact (Real.exp_log hth_pos).symm
    rw [hprod_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hsum_log
  have hcxR : (cert.c : ℝ) + 5 ≤ (cert.xNum24 : ℝ) / 16777216 := by
    have h : (((cert.c + 5) * 16777216 : Nat) : ℝ) ≤ (cert.xNum24 : ℝ) := by exact_mod_cast hcxN
    push_cast at h; linarith
  have hnode_le : Real.exp (cert.c : ℝ) * chernoffSR fZ fP (s - 1) ≤ (cert.nodeUB : ℝ) := by
    have h1 := exp_mul_chernoffSR_le_half_succ hs1 hs148 hcxR hfZ_ge1 hprod_exp
    have h2 : (((s + 1 : Nat) : ℝ) / 2) * Real.exp ((cert.xNum24 : ℝ) / 16777216) ≤ (cert.nodeUB : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp
      push_cast at hexp ⊢; linarith
    exact h1.trans h2
  exact ⟨{
    c := (cert.c : ℝ)
    hc_pos := hc_pos
    fZ := fZ
    fP := fP
    hfZ_nn := fun u0 => by linarith [hfZ_ge1 u0]
    hfP_nn := fun u0 => by dsimp only [fP]; linarith [hfZ_ge1 u0]
    hfZ := fun u0 hu => by dsimp only [fZ]; simp [hu]
    hfP := hfP_eq
    nodeUB := cert.nodeUB
    hnodeUB := hnode_le
  }, hcap, hc_ge1, hc_le50, hfZ0_le3⟩

private theorem checkSecantCutTree132_sound {s β₁ pbCap lllNat slackNat nodeCap : Nat}
    {rootBox : List RootBound132} (hrLen : rootBox.length = s - 1)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j)))
    (hroot : ∀ (k : Nat) (hk : k < rootBox.length),
      ((rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) :
    ∀ (cuts : List (Nat × Bool × Nat)) (tree : SecantCutTree132),
      CutsHold s (fun j => Real.log (gsRatio j)) cuts →
      checkSecantCutTree132 s β₁ pbCap lllNat slackNat nodeCap rootBox cuts tree = true →
      ∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3
  | cuts, .leaf cert, hcuts, hchk =>
      checkSecantLeaf132_sound cert hrLen hpos hprof hroot hcuts hchk
  | cuts, .split j cutNat leT geT, hcuts, hchk => by
      unfold checkSecantCutTree132 at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hj1_b, hjs_b⟩, hle_b⟩, hge_b⟩
      have hj1 : 1 ≤ j := Nat.le_of_ble_eq_true hj1_b
      have hjs : j < s := Nat.le_of_ble_eq_true hjs_b
      rcases le_total (Real.log (gsRatio j)) (((cutNat : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) with hle | hge
      · exact checkSecantCutTree132_sound hrLen hpos hprof hroot ((j, true, cutNat) :: cuts) leT
          ⟨hj1, hjs, by simpa using hle, hcuts⟩ hle_b
      · exact checkSecantCutTree132_sound hrLen hpos hprof hroot ((j, false, cutNat) :: cuts) geT
          ⟨hj1, hjs, by simpa using hge, hcuts⟩ hge_b

/-- **Master `SecantBundle132` Soundness Theorem**:
any passing `checkSecantBundle132 s β₁ pbCap lllNat slackNat nodeCap b = true` directly proves
both a bounded-`c` `ChernoffProfile s gsRatio` (`nodeUB ≤ nodeCap`, `c ∈ [1, 50]`, `fZ 0 ≤ 3`)
and the uniform GS lower bound `∀ j < s, 1 / 122^2 ≤ gsRatio j`! -/
theorem secantBundle132_to_provider {s β₁ pbCap lllNat slackNat nodeCap : Nat} (b : SecantBundle132)
    (hchk : checkSecantBundle132 s β₁ pbCap lllNat slackNat nodeCap b = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  unfold checkSecantBundle132 at hchk
  simp only [Bool.and_eq_true, nat_sub_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hs1_b, _⟩, hdRoot_b⟩, hrLen_b⟩, hrb_b⟩, htree_b⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hdRoot : 0 < b.dRootBox := Nat.le_of_ble_eq_true hdRoot_b
  have hrLen : b.rootBox.length = s - 1 := Nat.eq_of_beq_eq_true hrLen_b
  have hroot_all : ∀ (k : Nat) (hk : k < b.rootBox.length),
      376000000 ≤ b.rootBox[k].loShift ∧
      ((b.rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((b.rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
    intro k hk
    have hget := checkRootBoxList132_getElem 1 b.rootBox hrb_b k hk
    rw [show 1 + k = k + 1 by omega] at hget
    exact ⟨hget.1,
      checkRootLo132_sound hprof (by omega) (by omega) b.rootBox[k].loW hget.2.1,
      checkRootHi132_sound hprof (by omega) (by omega) hget.2.2⟩
  refine ⟨checkSecantCutTree132_sound hrLen hpos hprof
      (fun k hk => ⟨(hroot_all k hk).2.1, (hroot_all k hk).2.2⟩) [] b.tree trivial htree_b, ?_⟩
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    have hneg_le : -Real.log (gsRatio 0) ≤ (160870912 : ℝ) / 16777216 := by
      have := hprof.hu0_lo; linarith
    have hexp122 := exp_le_122sq_fast (-Real.log (gsRatio 0)) hneg_le
    rw [Real.exp_neg, Real.exp_log (hpos 0 hj)] at hexp122
    have hgpos := hpos 0 hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp122 hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith
  · have hk : j - 1 < b.rootBox.length := by omega
    have hr := hroot_all (j - 1) hk
    rw [show j - 1 + 1 = j by omega] at hr
    have hneg_le : -Real.log (gsRatio j) ≤ (160870912 : ℝ) / 16777216 := by
      have hloR : (376000000 : ℝ) ≤ (b.rootBox[j - 1].loShift : ℝ) := by exact_mod_cast hr.1
      have hshR : (CUT_SHIFT : ℝ) = 536870912 := by unfold CUT_SHIFT; norm_num
      linarith [hr.2.1]
    have hexp122 := exp_le_122sq_fast (-Real.log (gsRatio j)) hneg_le
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp122
    have hgpos := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp122 hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith


theorem secantBundle132_to_provider_67 {s β₁ pbCap lllNat slackNat nodeCap : Nat} (b : SecantBundle132)
    (hchk : checkSecantBundle132 s β₁ pbCap lllNat slackNat nodeCap b = true)
    (hlo67 : b.rootBox.all (fun r => Nat.ble 396000000 r.loShift) = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile137 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j) := by
  have h122 := secantBundle132_to_provider b hchk hpos hprof
  refine ⟨h122.1, ?_⟩
  unfold checkSecantBundle132 at hchk
  simp only [Bool.and_eq_true, nat_sub_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hrLen_b⟩, hrb_b⟩, _⟩
  have hrLen : b.rootBox.length = s - 1 := Nat.eq_of_beq_eq_true hrLen_b
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    have hneg_le : -Real.log (gsRatio 0) ≤ (140870912 : ℝ) / 16777216 := by
      have := hprof.hu0_lo; linarith
    have hexp67 := exp_le_67sq_fast (-Real.log (gsRatio 0)) hneg_le
    rw [Real.exp_neg, Real.exp_log (hpos 0 hj)] at hexp67
    have hgpos := hpos 0 hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 67 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp67 hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith
  · have hk : j - 1 < b.rootBox.length := by omega
    have hget := checkRootBoxList132_getElem 1 b.rootBox hrb_b (j - 1) hk
    rw [show 1 + (j - 1) = j by omega] at hget
    have hlo_r := checkRootLo132_sound hprof (by omega) (by omega) b.rootBox[j - 1].loW hget.2.1
    have hlo396 : 396000000 ≤ b.rootBox[j - 1].loShift :=
      Nat.le_of_ble_eq_true (List.all_eq_true.mp hlo67 b.rootBox[j - 1] (List.getElem_mem hk))
    have hneg_le : -Real.log (gsRatio j) ≤ (140870912 : ℝ) / 16777216 := by
      have hloR : (396000000 : ℝ) ≤ (b.rootBox[j - 1].loShift : ℝ) := by exact_mod_cast hlo396
      have hshR : (CUT_SHIFT : ℝ) = 536870912 := by unfold CUT_SHIFT; norm_num
      linarith
    have hexp67 := exp_le_67sq_fast (-Real.log (gsRatio j)) hneg_le
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp67
    have hgpos := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 67 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp67 hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith

theorem SlideDualProfile137.weaken_slack {s β₁ pbCap lllNat s1 s2 : Nat} {u : Nat → ℝ}
    (hle : s1 ≤ s2) (hpb_le : pbSlackOf s1 ≤ pbSlackOf s2)
    (h : SlideDualProfile137 s β₁ pbCap lllNat s1 u) :
    SlideDualProfile137 s β₁ pbCap lllNat s2 u where
  hβ := h.hβ
  hβ128 := h.hβ128
  hpb_lo := h.hpb_lo
  hpb_hi := h.hpb_hi
  hs_lo := h.hs_lo
  hs_hi := h.hs_hi
  hs137 := h.hs137
  hu0_lo := h.hu0_lo
  hu0_hi := h.hu0_hi
  hlll := h.hlll
  htrim := h.htrim
  hp0 := fun m hm2 hmβ => (h.hp0 m hm2 hmβ).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul_left m (Nat.add_le_add_left hle _)) (by norm_num))
  hpb := fun m hmβ hmstop => (h.hpb m hmβ hmstop).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.add_le_add_left hpb_le _)) (by norm_num))
  hdual := fun ap i hok => (h.hdual ap i hok).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.add_le_add_left hle _)) (by norm_num))
  hcl := h.hcl

private theorem lnClampNat137_le_128_all :
    (List.range 129).all (fun m => Nat.ble (lnClampNat137 m) (HermiteSVP.Gen.FPSlideDualCut128.lnClampNat128 m)) = true := by
  decide

theorem lnClampNat137_le_128 {m : Nat} (hm : m ≤ 128) :
    lnClampNat137 m ≤ HermiteSVP.Gen.FPSlideDualCut128.lnClampNat128 m := by
  have h := List.all_eq_true.mp lnClampNat137_le_128_all m (List.mem_range.mpr (by omega))
  exact Nat.le_of_ble_eq_true h

theorem SlideDualProfile137.to128 {s β₁ pbCap lllNat slackNat : Nat} {u : Nat → ℝ}
    (hs : s ≤ 128) (hpb_eq : pbSlackOf slackNat = slackNat)
    (h : SlideDualProfile137 s β₁ pbCap lllNat slackNat u) :
    HermiteSVP.Gen.FPSlideDualCut128.SlideDualProfile128 s β₁ pbCap lllNat slackNat u where
  hβ := h.hβ
  hβ128 := by have := h.hs_lo; omega
  hpb_lo := h.hpb_lo
  hpb_hi := h.hpb_hi
  hs_lo := h.hs_lo
  hs_hi := h.hs_hi
  hs128 := hs
  hu0_lo := h.hu0_lo
  hu0_hi := h.hu0_hi
  hlll := h.hlll
  htrim := h.htrim
  hp0 := fun m hm2 hmβ => by
    have h1 := h.hp0 m hm2 hmβ
    have hm128 : m ≤ 128 := by have := h.hs_lo; omega
    have heq : lnGbCENat137 m = lnGbCENat128 m := by
      rw [← lnGb137Fast_eq (by omega), ← HermiteSVP.Gen.FPSlideDualCut128.lnGb128Fast_eq hm128]
      simp [lnGb137Fast, HermiteSVP.Gen.FPSlideDualCut132.lnGb132Fast,
        Nat.ble_eq_true_of_le (by omega : m ≤ 132), Nat.ble_eq_true_of_le hm128]
    rwa [heq] at h1
  hpb := fun m hmβ hmstop => by
    have h1 := h.hpb m hmβ hmstop
    dsimp only at h1 ⊢
    rw [hpb_eq] at h1
    have hLb : m - (β₁ - 1) ≤ 128 := by omega
    have heq : lnGbCENat137 (m - (β₁ - 1)) = lnGbCENat128 (m - (β₁ - 1)) := by
      rw [← lnGb137Fast_eq (by omega), ← HermiteSVP.Gen.FPSlideDualCut128.lnGb128Fast_eq hLb]
      simp [lnGb137Fast, HermiteSVP.Gen.FPSlideDualCut132.lnGb132Fast,
        Nat.ble_eq_true_of_le (by omega : m - (β₁ - 1) ≤ 132), Nat.ble_eq_true_of_le hLb]
    rwa [heq] at h1
  hdual := fun ap i hok => by
    have h1 := h.hdual ap i hok
    dsimp only at h1 ⊢
    have hL : i + 1 - ap ≤ 128 := by have := h.hs_lo; rcases hok with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    have heq : lnGbCENat137 (i + 1 - ap) = lnGbCENat128 (i + 1 - ap) := by
      rw [← lnGb137Fast_eq (by omega), ← HermiteSVP.Gen.FPSlideDualCut128.lnGb128Fast_eq hL]
      simp [lnGb137Fast, HermiteSVP.Gen.FPSlideDualCut132.lnGb132Fast,
        Nat.ble_eq_true_of_le (by omega : i + 1 - ap ≤ 132), Nat.ble_eq_true_of_le hL]
    rwa [heq] at h1
  hcl := fun m hm2 hms => by
    have h1 := h.hcl m hm2 hms
    have hle : m * lnClampNat137 m ≤ m * HermiteSVP.Gen.FPSlideDualCut128.lnClampNat128 m :=
      Nat.mul_le_mul_left m (lnClampNat137_le_128 (by omega))
    have hleR : ((m * lnClampNat137 m : Nat) : ℝ) / 16777216 ≤
        ((m * HermiteSVP.Gen.FPSlideDualCut128.lnClampNat128 m : Nat) : ℝ) / 16777216 := by
      have : ((m * lnClampNat137 m : Nat) : ℝ) ≤ ((m * HermiteSVP.Gen.FPSlideDualCut128.lnClampNat128 m : Nat) : ℝ) := by
        exact_mod_cast hle
      linarith
    exact h1.trans hleR

end HermiteSVP.Gen.FPSlideDualCut137
